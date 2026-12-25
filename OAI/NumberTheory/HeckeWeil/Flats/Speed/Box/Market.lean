-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.BoxSpec
public import OAI.NumberTheory.HeckeWeil.Flats.StampSpec

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Box
open Stamp
open scoped Classical

variable {k M : ℕ}

scoped instance (F : Euc.Frame k) : Fintype F.Site := Fintype.ofFinite _

def margin (M : ℕ) : ℝ := 1 / (4 * radixD M)

lemma margin_pos : 0 < margin M := by
  have : 0 < radixD M := by (set_option backward.isDefEq.respectTransparency false in
                             have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                             have q3 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.L 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q4 := Oom.fuse_both _ _ _ _ _ _ q3 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                             have q8 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                             have q9 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.L (radixD M)) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q10 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q11 := Oom.fuse_both _ _ _ _ _ _ q10 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q12 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.L (radixD M)) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q13 := Oom.fuse_both _ _ _ _ _ _ q12 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             let q15 := Oom.L (2 ^ (shield 10000 * M - 1))
                             have q17 := fun (q14 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (radixD M)) (Oom.dot (Int.negSucc 0) q15 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)
                               (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q15 _ _ _ rfl) q14)
                             have q18 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.V (shield 10000 * M - 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q19 := Oom.fuse_cancel _ _ _ _ _ _ q18 q15 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q20 := Oom.fuse_both _ _ _ _ _ _ q19 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q21 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.V (shield 10000 * M - 1)) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q22 := Oom.fuse_both _ _ _ _ _ _ q21 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q23 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor (shield 10000 * M - 1))
                             have q24 := Oom.fuse_pos _ _ _ _ _ _ q22 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q23
                             have q25 := Oom.fuse_neg _ _ _ _ _ _ q20 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q24
                             have q26 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q15 (Oom.dot (Int.negSucc 0) (Oom.V (shield 10000 * M - 1)) Oom.dotZ)))) _
                               (@Oom.Laws.L_powTwo_lo _ _ rfl) q25
                             have q27 := Oom.fuse_cancel _ _ _ _ _ _ q2 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q28 := Oom.fuse_both _ _ _ _ _ _ q27 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q29 := Oom.fuse_pos _ _ _ _ _ _ q28 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q26)
                             have q30 := Oom.fuse_left _ _ _ _ _ _ q8 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 (Oom.L (radixD M)) (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q33 := Oom.fuse_neg _ _ _ _ _ _ q32 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q29
                             have q34 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q17 q33)
                             have q35 := Oom.fuse_pos _ _ _ _ _ _ q13 rfl rfl rfl true _ Oom.miss_zero q34
                             have q36 := Oom.fuse_neg _ _ _ _ _ _ q11 rfl rfl rfl false false q35
                             have q39 := fun (q1 : Nat.le (radixD M) 0) => have q7 := (fun (q5 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) (Oom.dot (Int.negSucc 0) (Oom.L (radixD M)) Oom.dotZ)))) =>
                               Oom.Laws.L_leRow _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q5) :); have q37 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q7 q36) :);
                               have q38 := (Oom.fuse_pos _ _ _ _ _ _ q4 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q37 :); (Oom.Laws.L_zeroRow _ rfl q38 :)
                             exact Nat.lt_of_not_ge q39)
  unfold margin
  positivity

/-- Fixed after k, M (= Scale.M; catalyst radius is F.M).
h is a padded catalyst multiplier so that after taking all the
catalysts from both phases, total capacity per axis is convenient.
P is a crude size bound. -/
structure Base (k M : ℕ) where
  F : Euc.Frame k
  valid : F.Valid (margin M)
  h : ℕ
  d : ℕ
  h_le : F.h ≤ h
  binary : h + F.m * F.h = 2 ^ d
  P : ℕ
  P_min : P ≥ 1024
  P_radix : radixD M ≤ P
  P_k : k ≤ P
  P_h : h ≤ P
  P_m : F.m ≤ P
  P_M : F.M ≤ P
  P_site : Nat.card F.Site ≤ P



lemma has_base [Euc.FrameAPI] (hk : 1 ≤ k) (fail : ¬ Euc.Flat (k + 1)) :
    Nonempty (Base k M) := by
  obtain ⟨F, v⟩ := Euc.FrameAPI.orientation k hk fail _ (margin_pos (M := M))
  let d := F.h + F.m * F.h
  have md : d < 2 ^ d := Nat.lt_two_pow_self
  let h := 2 ^ d - F.m * F.h
  let P := 1024 + radixD M + k + h + F.m + F.M + Nat.card F.Site
  refine ⟨⟨F, v, h, d, ?_, ?_, P, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> omega

lemma m_pos (F : Euc.Frame k) : F.m ≥ 1 := F.m_pos
lemma h_pos (F : Euc.Frame k) : F.h ≥ 1 := F.h_pos

abbrev Dir (k : ℕ) := Bool × Fin k

namespace Base

variable (g : Base k M)

-- Index also on the other side.
lemma h_min : g.h ≥ g.F.h := g.h_le

abbrev Row := Fin (g.F.m + 1)
abbrev Rung := Fin g.F.m
abbrev Vertex := g.Row × g.F.Site

abbrev Move := g.Row × g.F.Site × g.F.Site
abbrev Track := g.Rung × g.F.Site
/-- Nonbridge edges: within a row (Move), or link/closing. -/
abbrev Path := g.Move ⊕ Bool × g.Track
abbrev Edge := g.Path ⊕ Dir k

abbrev move (a : g.Move) : g.Edge := .inl (.inl a)
abbrev link (closing : Bool) (a : g.Track) : g.Edge := .inl (.inr (closing, a))
abbrev bridge (a : Dir k) : g.Edge := .inr a

def first : g.Rung := ⟨0, g.F.m_pos⟩

def level (j : g.Rung) (t : Bool) : g.Row :=
  bif t then j.succ else j.castSucc

/-- Rungs link successive rows. Closing links go from initial to final
row (for regularity, multiple copies). -/
def shift (closing : Bool) (j : g.Rung) (t : Bool) : g.Row :=
  bif closing then (bif t then Fin.last _ else 0) else g.level j t

/-- Center to diode. -/
def diag (j : g.Rung) (a : Dir k) (t : Bool) : g.Vertex :=
  (g.level j t, bif t then g.F.diode a else g.F.center)

def ends (a : g.Edge) (t : Bool) : g.Vertex :=
  Sum.elim
    (Sum.elim
      (fun m => (m.1, bif t then m.2.2 else m.2.1))
      (fun p => (g.shift p.1 p.2.1 t, p.2.2)))
    (fun b => g.diag g.first b t)
    a

/-- The frame cap. Loops: also enforce splice cost so Chain applies
without appealing here to zero wire-cost to self. -/
def fare (x y : g.F.Site) : ℚ :=
  if x = y then min (g.F.cap x y) g.F.splice else g.F.cap x y

lemma fare_pos (x y : g.F.Site) : 0 < g.fare x y := by
  unfold fare; split <;> simp [g.F.cap_pos, g.F.splice_pos]

lemma fare_le (x y : g.F.Site) : g.fare x y ≤ g.F.cap x y := by
  unfold fare; split <;> simp

lemma fare_mark (x y : g.F.Site) : dist (g.F.mark x) (g.F.mark y) ≤ g.fare x y := by
  unfold fare
  split
  · rw [Rat.cast_min]
    refine le_min (g.F.cap_mark ..) ?_
    subst y
    rw [dist_self]
    exact_mod_cast g.F.splice_pos.le
  · exact g.F.cap_mark ..

def cost : g.Edge → ℚ :=
  Sum.elim
    (Sum.elim (fun m => g.fare m.2.1 m.2.2) (fun _ => 1))
    (fun _ => 0)

lemma cost_pos (a : g.Path) : 0 < g.cost (.inl a) := by
  cases a
  · exact g.fare_pos ..
  · exact zero_lt_one

lemma cost_nn (a : g.Edge) : 0 ≤ g.cost a := by
  cases a
  · exact (g.cost_pos _).le
  · exact le_refl _

lemma size : 2 ≤ Fintype.card g.Vertex := by
  have : Nonempty g.F.Site := ⟨g.F.center⟩
  simp only [Vertex, Row, Fintype.card_prod, Fintype.card_fin]
  exact Nat.le_trans (by have := g.F.m_pos; omega)
    (Nat.le_mul_of_pos_right _ Fintype.card_pos)

lemma connected (P : g.Vertex → Prop)
    (h : ∀ a, 0 < g.cost a → (P (g.ends a false) ↔ P (g.ends a true))) :
    ∀ x y, P x → P y := by
  have flat (x : g.F.Site) (j : g.Row) : P (0, x) ↔ P (j, x) := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih => exact ih.trans (h (g.link false (j, x)) (g.cost_pos _))
  rintro ⟨i, x⟩ ⟨j, y⟩
  rw [← flat, ← flat y j]
  exact (h (g.move (0, x, y)) (g.cost_pos _)).mp

def cap := g.P ^ ⌜1000⌝

def eps : ℚ := (g.cap : ℚ)⁻¹

lemma eps_pos : 0 < g.eps := by
  have : 0 < g.cap := by (set_option backward.isDefEq.respectTransparency false in
                          have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 10001)
                          have q3 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.L 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                          have q4 := Oom.fuse_both _ _ _ _ _ _ q3 Oom.dotU (Int.negSucc 0) (Int.negSucc 9999) (Int.negSucc 0) rfl
                          have q8 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                          have q9 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.L (cap g)) (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q10 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q11 := Oom.fuse_both _ _ _ _ _ _ q10 Oom.dotU (Int.ofNat 0) (Int.negSucc 9999) (Int.ofNat 10000) rfl
                          have q12 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                          have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L (cap g)) (Int.negSucc 0) (Int.ofNat 1) rfl
                          have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.ofNat 10000) (Int.negSucc 9999) (Int.ofNat 0) rfl
                          let q16 := Oom.L (g.P ^ shield 1000)
                          have q17 := Oom.eq_le _ (cap g) (@Eq.refl ℕ (g.P ^ shield 1000))
                          have q19 := fun (q15 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (cap g)) (Oom.dot (Int.negSucc 0) q16 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q17 (@Oom.Order.restore _ _ _ _
                            (@Oom.Order.step _ _ q16 _ _ _ rfl) q15)
                          have q20 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (g.P ^ shield 1000)) _ (shield_eq 1000) (@Eq.refl Bool true)
                          have q21 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000)
                          have q22 := Oom.fuse_left _ _ _ _ _ _ q21 (Oom.L g.P) (Int.negSucc 999) (Int.negSucc 0) rfl
                          have q23 := Oom.fuse_cancel _ _ _ _ _ _ q22 q16 (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q24 := Oom.fuse_both _ _ _ _ _ _ q23 Oom.dotU (Int.ofNat 0) (Int.negSucc 9999) (Int.ofNat 10) rfl
                          have q25 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L g.P) (Int.negSucc 0) (Int.ofNat 1) rfl
                          have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.ofNat 10) (Int.negSucc 9) (Int.ofNat 0) rfl
                          have q29 := fun (q27 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L g.P) (Oom.dot (Int.negSucc 0) (Oom.L 1024) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@P_min k M g)
                            (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q27)
                          have q30 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.L 1024) (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 (Oom.L g.P) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 0) (Int.negSucc 9) (Int.ofNat 10) rfl
                          have q33 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L 1024) (Int.negSucc 0) (Int.ofNat 1) rfl
                          have q34 := Oom.fuse_both _ _ _ _ _ _ q33 Oom.dotU (Int.ofNat 10) (Int.negSucc 9) (Int.ofNat 0) rfl
                          have q35 := Oom.fuse_pos _ _ _ _ _ _ q34 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1024 rfl 10 (@Eq.refl Bool true)))
                          have q36 := Oom.fuse_neg _ _ _ _ _ _ q32 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q35
                          have q37 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q29 q36)
                          have q38 := Oom.fuse_pos _ _ _ _ _ _ q26 rfl rfl rfl true _ Oom.miss_zero q37
                          have q39 := Oom.fuse_neg _ _ _ _ _ _ q24 rfl rfl rfl false false q38
                          have q40 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q16 (Oom.dot (Int.negSucc 999) (Oom.L g.P) Oom.dotZ)))) _ q20 q39
                          have q41 := Oom.fuse_cancel _ _ _ _ _ _ q12 q16 (Int.negSucc 0) (Int.ofNat 1) rfl
                          have q42 := Oom.fuse_both _ _ _ _ _ _ q41 Oom.dotU (Int.ofNat 10000) (Int.negSucc 9999) (Int.ofNat 0) rfl
                          have q43 := Oom.fuse_pos _ _ _ _ _ _ q42 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q40)
                          have q44 := Oom.fuse_left _ _ _ _ _ _ q8 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q45 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.L (cap g)) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 0) (Int.negSucc 9999) (Int.ofNat 10000) (@Eq.refl ℤ (Int.ofNat 10000))
                          have q47 := Oom.fuse_neg _ _ _ _ _ _ q46 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q43
                          have q48 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q19 q47)
                          have q49 := Oom.fuse_pos _ _ _ _ _ _ q14 rfl rfl rfl true _ Oom.miss_zero q48
                          have q50 := Oom.fuse_neg _ _ _ _ _ _ q11 rfl rfl rfl false false q49
                          have q53 := fun (q1 : Nat.le (cap g) 0) => have q7 := (fun (q5 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) (Oom.dot (Int.negSucc 0) (Oom.L (cap g)) Oom.dotZ)))) =>
                            Oom.Laws.L_leRow _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q5) :); have q51 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q7 q50) :);
                            have q52 := (Oom.fuse_pos _ _ _ _ _ _ q4 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q51 :); (Oom.Laws.L_zeroRow _ rfl q52 :)
                          exact Nat.lt_of_not_ge q53)
  unfold eps
  positivity

abbrev market : Market where
  S := g.Vertex
  A := g.Edge
  edge := g.ends
  cost := g.cost
  nn := g.cost_nn
  size := g.size
  connected := g.connected
  ε := g.eps
  pos := g.eps_pos

def tints := g.P ^ ⌜200⌝

abbrev Color := Dir k → Fin (g.tints + 1)

end Base

/-- Payload + catalysts (frame index × axis, represented using Dir). -/
abbrev Demand₁ (k : ℕ) := Unit ⊕ Dir k
/-- Demand for diagonals + catalysts. -/
abbrev Base.Demand₂ (g : Base k M) :=
  (Dir k × g.Rung) ⊕ (g.Rung × Dir k)

variable {c : Scale}

/-- Assignments, with the correct scale dependencies. -/
structure Data (c : Scale) extends Base c.k c.M where
  N : ℕ
  B₁ : ℕ
  B₂ : ℕ
  P_small : P ^ ⌜100⌝ ≤ c.r0
  colors : Nat.card toBase.Color ≤ c.r0
  N_small : N ≤ c.r0
  B₁_small : B₁ ≤ c.r
  B₂_small : B₂ ≤ c.S
  off₁ : Offers toBase.market (Demand₁ c.k) N (L1 c) (H1 c) B₁
  off₂ : Offers toBase.market toBase.Demand₂ N (L2 c) (H2 c) B₂


open Filter in
theorem data_large [Euc.FrameAPI] [Stamp.API]
    (hk : 1 ≤ k) (fail : ¬ Euc.Flat (k + 1)) :
    Scale.Large k fun c => Nonempty (Data c) := by
  unfold Scale.Large
  apply Eventually.of_forall
  intro M
  obtain ⟨g⟩ := has_base (M := M) hk fail
  obtain ⟨N, _, st⟩ := Stamp.API.stamps g.market
  filter_upwards [eventually_ge_atTop (g.P ^ ⌜100⌝), eventually_ge_atTop N,
    eventually_ge_atTop (Nat.card g.Color)] with R0 hP hN hC
  obtain ⟨B₁, _, off₁⟩ := st (Demand₁ k) ((2 ^ R0) ^ ⌜1000000000⌝)
    ((2 ^ R0) ^ ⌜3000000000⌝) (by (set_option backward.isDefEq.respectTransparency false in
                                   rename_i qi1
                                   let q2 := 2 ^ R0
                                   let q3 := q2 ^ shield 1000000000
                                   have q4 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000001)
                                   have q5 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.L 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                   have q6 := Oom.fuse_both _ _ _ _ _ _ q5 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999) (Int.negSucc 0) rfl
                                   let q8 := Oom.L q3
                                   have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                   have q12 := Oom.fuse_left _ _ _ _ _ _ q11 q8 (Int.negSucc 0) (Int.negSucc 0) rfl
                                   have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                   have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999) (Int.ofNat 1000000000) (@Eq.refl ℤ (Int.ofNat 1000000000))
                                   have q15 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q3) _ (shield_eq 1000000000) (@Eq.refl Bool true)
                                   have q16 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000)
                                   let q17 := Oom.L q2
                                   have q18 := Oom.fuse_left _ _ _ _ _ _ q16 q17 (Int.negSucc 999999999) (Int.negSucc 0) rfl
                                   have q19 := Oom.fuse_cancel _ _ _ _ _ _ q18 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
                                   have q20 := Oom.fuse_both _ _ _ _ _ _ q19 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1000000000))
                                   have q21 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                   have q22 := Oom.fuse_cancel _ _ _ _ _ _ q21 (Oom.V R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                   have q23 := Oom.fuse_both _ _ _ _ _ _ q22 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                   have q26 := fun (q24 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V R0) (Oom.dot (Int.negSucc 0) (Oom.V N) Oom.dotZ)))) => Oom.Laws.V_le _ _ hN (@Oom.Order.restore _ _ _ _
                                     (@Oom.Order.step _ _ _ _ _ _ rfl) q24)
                                   have q27 := Oom.fuse_cancel _ _ _ _ _ _ q21 (Oom.V N) (Int.negSucc 0) (Int.ofNat 1) rfl
                                   have q28 := Oom.fuse_both _ _ _ _ _ _ q27 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                   have q31 := fun (q29 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V N) (Oom.dot (Int.negSucc 0) (Oom.V 0) Oom.dotZ)))) => Oom.Laws.V_lt _ _ qi1 (@Oom.Order.restore _ _ _ _
                                     (@Oom.Order.step _ _ _ _ _ _ rfl) q29)
                                   have q32 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.V 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                   have q33 := Oom.fuse_cancel _ _ _ _ _ _ q32 (Oom.V N) (Int.ofNat 1) (Int.ofNat 1) rfl
                                   have q34 := Oom.fuse_both _ _ _ _ _ _ q33 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) rfl
                                   have q35 := Oom.fuse_cancel _ _ _ _ _ _ q21 (Oom.V 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                   have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                   have q37 := Oom.fuse_pos _ _ _ _ _ _ q36 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.V_floor _))
                                   have q38 := Oom.fuse_neg _ _ _ _ _ _ q34 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q37
                                   have q39 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q31 q38)
                                   have q40 := Oom.fuse_pos _ _ _ _ _ _ q28 rfl rfl rfl true _ Oom.miss_zero q39
                                   have q41 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.V N) (Int.negSucc 0) (Int.negSucc 0) rfl
                                   have q42 := Oom.fuse_cancel _ _ _ _ _ _ q41 (Oom.V R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                   have q43 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                   have q44 := Oom.fuse_neg _ _ _ _ _ _ q43 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q40
                                   have q45 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q26 q44)
                                   have q46 := Oom.fuse_pos _ _ _ _ _ _ q23 rfl rfl rfl true _ Oom.miss_zero q45
                                   have q47 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.V R0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                   have q48 := Oom.fuse_cancel _ _ _ _ _ _ q47 q17 (Int.ofNat 1) (Int.ofNat 1) rfl
                                   have q49 := Oom.fuse_both _ _ _ _ _ _ q48 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                   have q50 := Oom.fuse_neg _ _ _ _ _ _ q49 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q46
                                   have q51 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q17 (Oom.dot (Int.negSucc 0) (Oom.V R0) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q2)) q50
                                   have q52 := Oom.fuse_cancel _ _ _ _ _ _ q21 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
                                   have q53 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                   have q54 := Oom.fuse_pos _ _ _ _ _ _ q53 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q51)
                                   have q55 := Oom.fuse_neg _ _ _ _ _ _ q20 rfl rfl rfl false false q54
                                   have q56 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 (Oom.dot (Int.negSucc 999999999) q17 Oom.dotZ)))) _ q15 q55
                                   have q57 := Oom.fuse_cancel _ _ _ _ _ _ q21 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                                   have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.ofNat 1000000000) (Int.negSucc 999999999) (Int.ofNat 0) rfl
                                   have q59 := Oom.fuse_pos _ _ _ _ _ _ q58 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q56)
                                   have q60 := Oom.fuse_neg _ _ _ _ _ _ q14 rfl rfl rfl false false q59
                                   have q63 := fun (q1 : Nat.le q3 0) => have q10 := (fun (q7 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) (Oom.dot (Int.negSucc 0) q8 Oom.dotZ)))) =>
                                     Oom.Laws.L_leRow _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q8 _ _ _ rfl) q7) :); have q61 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q10 q60) :);
                                     have q62 := (Oom.fuse_pos _ _ _ _ _ _ q6 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q61 :); (Oom.Laws.L_zeroRow _ rfl q62 :)
                                   exact Nat.lt_of_not_ge q63)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                     rename_i qi1
                                                                     let q2 := 2 ^ R0
                                                                     let q3 := q2 ^ shield 3000000000
                                                                     have q4 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3000000001)
                                                                     have q5 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.L 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q6 := Oom.fuse_both _ _ _ _ _ _ q5 Oom.dotU (Int.negSucc 0) (Int.negSucc 2999999999) (Int.negSucc 0) rfl
                                                                     let q8 := Oom.L q3
                                                                     have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                     have q12 := Oom.fuse_left _ _ _ _ _ _ q11 q8 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                     have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.ofNat 0) (Int.negSucc 2999999999) (Int.ofNat 3000000000) (@Eq.refl ℤ (Int.ofNat 3000000000))
                                                                     have q15 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q3) _ (shield_eq 3000000000) (@Eq.refl Bool true)
                                                                     have q16 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 3000000000)
                                                                     let q17 := Oom.L q2
                                                                     have q18 := Oom.fuse_left _ _ _ _ _ _ q16 q17 (Int.negSucc 2999999999) (Int.negSucc 0) rfl
                                                                     have q19 := Oom.fuse_cancel _ _ _ _ _ _ q18 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                     have q20 := Oom.fuse_both _ _ _ _ _ _ q19 Oom.dotU (Int.ofNat 0) (Int.negSucc 2999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 3000000000))
                                                                     have q21 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                     have q22 := Oom.fuse_cancel _ _ _ _ _ _ q21 (Oom.V R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q23 := Oom.fuse_both _ _ _ _ _ _ q22 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                                     have q26 := fun (q24 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V R0) (Oom.dot (Int.negSucc 0) (Oom.V N) Oom.dotZ)))) =>
                                                                       Oom.Laws.V_le _ _ hN (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q24)
                                                                     have q27 := Oom.fuse_cancel _ _ _ _ _ _ q21 (Oom.V N) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q28 := Oom.fuse_both _ _ _ _ _ _ q27 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                                     have q31 := fun (q29 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V N) (Oom.dot (Int.negSucc 0) (Oom.V 0) Oom.dotZ)))) =>
                                                                       Oom.Laws.V_lt _ _ qi1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q29)
                                                                     have q32 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.V 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q33 := Oom.fuse_cancel _ _ _ _ _ _ q32 (Oom.V N) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                     have q34 := Oom.fuse_both _ _ _ _ _ _ q33 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                                     have q35 := Oom.fuse_cancel _ _ _ _ _ _ q21 (Oom.V 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     have q37 := Oom.fuse_pos _ _ _ _ _ _ q36 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.V_floor _))
                                                                     have q38 := Oom.fuse_neg _ _ _ _ _ _ q34 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q37
                                                                     have q39 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q31 q38)
                                                                     have q40 := Oom.fuse_pos _ _ _ _ _ _ q28 rfl rfl rfl true _ Oom.miss_zero q39
                                                                     have q41 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.V N) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q42 := Oom.fuse_cancel _ _ _ _ _ _ q41 (Oom.V R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                     have q43 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q44 := Oom.fuse_neg _ _ _ _ _ _ q43 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q40
                                                                     have q45 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q26 q44)
                                                                     have q46 := Oom.fuse_pos _ _ _ _ _ _ q23 rfl rfl rfl true _ Oom.miss_zero q45
                                                                     have q47 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.V R0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q48 := Oom.fuse_cancel _ _ _ _ _ _ q47 q17 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                     have q49 := Oom.fuse_both _ _ _ _ _ _ q48 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q50 := Oom.fuse_neg _ _ _ _ _ _ q49 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q46
                                                                     have q51 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q17 (Oom.dot (Int.negSucc 0) (Oom.V R0) Oom.dotZ)))) _
                                                                       (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q2)) q50
                                                                     have q52 := Oom.fuse_cancel _ _ _ _ _ _ q21 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q53 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                                     have q54 := Oom.fuse_pos _ _ _ _ _ _ q53 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q51)
                                                                     have q55 := Oom.fuse_neg _ _ _ _ _ _ q20 rfl rfl rfl false false q54
                                                                     have q56 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 (Oom.dot (Int.negSucc 2999999999) q17 Oom.dotZ)))) _ q15 q55
                                                                     have q57 := Oom.fuse_cancel _ _ _ _ _ _ q21 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.ofNat 3000000000) (Int.negSucc 2999999999) (Int.ofNat 0) rfl
                                                                     have q59 := Oom.fuse_pos _ _ _ _ _ _ q58 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q56)
                                                                     have q60 := Oom.fuse_neg _ _ _ _ _ _ q14 rfl rfl rfl false false q59
                                                                     have q63 := fun (q1 : Nat.le q3 0) => have q10 := (fun (q7 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) (Oom.dot
                                                                       (Int.negSucc 0) q8 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q8 _ _ _ rfl) q7) :); have q61 := (Oom.FM.Forward.toHolds _ _
                                                                       (Oom.FM.Forward.lift1 _ _ q10 q60) :); have q62 := (Oom.fuse_pos _ _ _ _ _ _ q6 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q61 :);
                                                                       (Oom.Laws.L_zeroRow _ rfl q62 :)
                                                                     exact Nat.lt_of_not_ge q63))
  filter_upwards [eventually_ge_atTop B₁] with R h₁
  obtain ⟨B₂, _, off₂⟩ := st g.Demand₂ ((2 ^ R) ^ ⌜1000000000⌝)
    ((2 ^ R) ^ ⌜3000000000⌝) (by (set_option backward.isDefEq.respectTransparency false in
                                  rename_i qi1
                                  let q2 := 2 ^ R
                                  let q3 := q2 ^ shield 1000000000
                                  have q4 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000001)
                                  have q5 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.L 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                  have q6 := Oom.fuse_both _ _ _ _ _ _ q5 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999) (Int.negSucc 0) rfl
                                  let q8 := Oom.L q3
                                  have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                  have q12 := Oom.fuse_left _ _ _ _ _ _ q11 q8 (Int.negSucc 0) (Int.negSucc 0) rfl
                                  have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                  have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999) (Int.ofNat 1000000000) (@Eq.refl ℤ (Int.ofNat 1000000000))
                                  have q15 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q3) _ (shield_eq 1000000000) (@Eq.refl Bool true)
                                  have q16 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000)
                                  let q17 := Oom.L q2
                                  have q18 := Oom.fuse_left _ _ _ _ _ _ q16 q17 (Int.negSucc 999999999) (Int.negSucc 0) rfl
                                  have q19 := Oom.fuse_cancel _ _ _ _ _ _ q18 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
                                  have q20 := Oom.fuse_both _ _ _ _ _ _ q19 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1000000000))
                                  have q21 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                  have q22 := Oom.fuse_cancel _ _ _ _ _ _ q21 (Oom.V R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                  have q23 := Oom.fuse_both _ _ _ _ _ _ q22 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                  have q26 := fun (q24 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V R) (Oom.dot (Int.negSucc 0) (Oom.V B₁) Oom.dotZ)))) => Oom.Laws.V_le _ _ h₁ (@Oom.Order.restore _ _ _ _
                                    (@Oom.Order.step _ _ _ _ _ _ rfl) q24)
                                  have q27 := Oom.fuse_cancel _ _ _ _ _ _ q21 (Oom.V B₁) (Int.negSucc 0) (Int.ofNat 1) rfl
                                  have q28 := Oom.fuse_both _ _ _ _ _ _ q27 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                  have q31 := fun (q29 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V B₁) (Oom.dot (Int.negSucc 0) (Oom.V 0) Oom.dotZ)))) => Oom.Laws.V_lt _ _ qi1 (@Oom.Order.restore _ _ _ _
                                    (@Oom.Order.step _ _ _ _ _ _ rfl) q29)
                                  have q32 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.V 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                  have q33 := Oom.fuse_cancel _ _ _ _ _ _ q32 (Oom.V B₁) (Int.ofNat 1) (Int.ofNat 1) rfl
                                  have q34 := Oom.fuse_both _ _ _ _ _ _ q33 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) rfl
                                  have q35 := Oom.fuse_cancel _ _ _ _ _ _ q21 (Oom.V 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                  have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                  have q37 := Oom.fuse_pos _ _ _ _ _ _ q36 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.V_floor _))
                                  have q38 := Oom.fuse_neg _ _ _ _ _ _ q34 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q37
                                  have q39 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q31 q38)
                                  have q40 := Oom.fuse_pos _ _ _ _ _ _ q28 rfl rfl rfl true _ Oom.miss_zero q39
                                  have q41 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.V B₁) (Int.negSucc 0) (Int.negSucc 0) rfl
                                  have q42 := Oom.fuse_cancel _ _ _ _ _ _ q41 (Oom.V R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                  have q43 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                  have q44 := Oom.fuse_neg _ _ _ _ _ _ q43 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q40
                                  have q45 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q26 q44)
                                  have q46 := Oom.fuse_pos _ _ _ _ _ _ q23 rfl rfl rfl true _ Oom.miss_zero q45
                                  have q47 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.V R) (Int.negSucc 0) (Int.negSucc 0) rfl
                                  have q48 := Oom.fuse_cancel _ _ _ _ _ _ q47 q17 (Int.ofNat 1) (Int.ofNat 1) rfl
                                  have q49 := Oom.fuse_both _ _ _ _ _ _ q48 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                  have q50 := Oom.fuse_neg _ _ _ _ _ _ q49 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q46
                                  have q51 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q17 (Oom.dot (Int.negSucc 0) (Oom.V R) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q2)) q50
                                  have q52 := Oom.fuse_cancel _ _ _ _ _ _ q21 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
                                  have q53 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                  have q54 := Oom.fuse_pos _ _ _ _ _ _ q53 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q51)
                                  have q55 := Oom.fuse_neg _ _ _ _ _ _ q20 rfl rfl rfl false false q54
                                  have q56 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 (Oom.dot (Int.negSucc 999999999) q17 Oom.dotZ)))) _ q15 q55
                                  have q57 := Oom.fuse_cancel _ _ _ _ _ _ q21 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                                  have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.ofNat 1000000000) (Int.negSucc 999999999) (Int.ofNat 0) rfl
                                  have q59 := Oom.fuse_pos _ _ _ _ _ _ q58 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q56)
                                  have q60 := Oom.fuse_neg _ _ _ _ _ _ q14 rfl rfl rfl false false q59
                                  have q63 := fun (q1 : Nat.le q3 0) => have q10 := (fun (q7 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) (Oom.dot (Int.negSucc 0) q8 Oom.dotZ)))) =>
                                    Oom.Laws.L_leRow _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q8 _ _ _ rfl) q7) :); have q61 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q10 q60) :);
                                    have q62 := (Oom.fuse_pos _ _ _ _ _ _ q6 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q61 :); (Oom.Laws.L_zeroRow _ rfl q62 :)
                                  exact Nat.lt_of_not_ge q63)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                    rename_i qi1
                                                                    let q2 := 2 ^ R
                                                                    let q3 := q2 ^ shield 3000000000
                                                                    have q4 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3000000001)
                                                                    have q5 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.L 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q6 := Oom.fuse_both _ _ _ _ _ _ q5 Oom.dotU (Int.negSucc 0) (Int.negSucc 2999999999) (Int.negSucc 0) rfl
                                                                    let q8 := Oom.L q3
                                                                    have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                    have q12 := Oom.fuse_left _ _ _ _ _ _ q11 q8 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.ofNat 0) (Int.negSucc 2999999999) (Int.ofNat 3000000000) (@Eq.refl ℤ (Int.ofNat 3000000000))
                                                                    have q15 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q3) _ (shield_eq 3000000000) (@Eq.refl Bool true)
                                                                    have q16 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 3000000000)
                                                                    let q17 := Oom.L q2
                                                                    have q18 := Oom.fuse_left _ _ _ _ _ _ q16 q17 (Int.negSucc 2999999999) (Int.negSucc 0) rfl
                                                                    have q19 := Oom.fuse_cancel _ _ _ _ _ _ q18 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q20 := Oom.fuse_both _ _ _ _ _ _ q19 Oom.dotU (Int.ofNat 0) (Int.negSucc 2999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 3000000000))
                                                                    have q21 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                    have q22 := Oom.fuse_cancel _ _ _ _ _ _ q21 (Oom.V R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q23 := Oom.fuse_both _ _ _ _ _ _ q22 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                                    have q26 := fun (q24 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V R) (Oom.dot (Int.negSucc 0) (Oom.V B₁) Oom.dotZ)))) =>
                                                                      Oom.Laws.V_le _ _ h₁ (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q24)
                                                                    have q27 := Oom.fuse_cancel _ _ _ _ _ _ q21 (Oom.V B₁) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q28 := Oom.fuse_both _ _ _ _ _ _ q27 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                                    have q31 := fun (q29 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V B₁) (Oom.dot (Int.negSucc 0) (Oom.V 0) Oom.dotZ)))) =>
                                                                      Oom.Laws.V_lt _ _ qi1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q29)
                                                                    have q32 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.V 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q33 := Oom.fuse_cancel _ _ _ _ _ _ q32 (Oom.V B₁) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q34 := Oom.fuse_both _ _ _ _ _ _ q33 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                                    have q35 := Oom.fuse_cancel _ _ _ _ _ _ q21 (Oom.V 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q37 := Oom.fuse_pos _ _ _ _ _ _ q36 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.V_floor _))
                                                                    have q38 := Oom.fuse_neg _ _ _ _ _ _ q34 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q37
                                                                    have q39 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q31 q38)
                                                                    have q40 := Oom.fuse_pos _ _ _ _ _ _ q28 rfl rfl rfl true _ Oom.miss_zero q39
                                                                    have q41 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.V B₁) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q42 := Oom.fuse_cancel _ _ _ _ _ _ q41 (Oom.V R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q43 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q44 := Oom.fuse_neg _ _ _ _ _ _ q43 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q40
                                                                    have q45 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q26 q44)
                                                                    have q46 := Oom.fuse_pos _ _ _ _ _ _ q23 rfl rfl rfl true _ Oom.miss_zero q45
                                                                    have q47 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.V R) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q48 := Oom.fuse_cancel _ _ _ _ _ _ q47 q17 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q49 := Oom.fuse_both _ _ _ _ _ _ q48 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q50 := Oom.fuse_neg _ _ _ _ _ _ q49 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q46
                                                                    have q51 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q17 (Oom.dot (Int.negSucc 0) (Oom.V R) Oom.dotZ)))) _
                                                                      (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q2)) q50
                                                                    have q52 := Oom.fuse_cancel _ _ _ _ _ _ q21 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q53 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                                    have q54 := Oom.fuse_pos _ _ _ _ _ _ q53 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q51)
                                                                    have q55 := Oom.fuse_neg _ _ _ _ _ _ q20 rfl rfl rfl false false q54
                                                                    have q56 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 (Oom.dot (Int.negSucc 2999999999) q17 Oom.dotZ)))) _ q15 q55
                                                                    have q57 := Oom.fuse_cancel _ _ _ _ _ _ q21 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.ofNat 3000000000) (Int.negSucc 2999999999) (Int.ofNat 0) rfl
                                                                    have q59 := Oom.fuse_pos _ _ _ _ _ _ q58 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q56)
                                                                    have q60 := Oom.fuse_neg _ _ _ _ _ _ q14 rfl rfl rfl false false q59
                                                                    have q63 := fun (q1 : Nat.le q3 0) => have q10 := (fun (q7 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) (Oom.dot
                                                                      (Int.negSucc 0) q8 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q8 _ _ _ rfl) q7) :); have q61 := (Oom.FM.Forward.toHolds _ _
                                                                      (Oom.FM.Forward.lift1 _ _ q10 q60) :); have q62 := (Oom.fuse_pos _ _ _ _ _ _ q6 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q61 :);
                                                                      (Oom.Laws.L_zeroRow _ rfl q62 :)
                                                                    exact Nat.lt_of_not_ge q63))
  filter_upwards [eventually_ge_atTop B₂] with dS h₂ c
  rintro rfl rfl rfl rfl rfl
  refine ⟨⟨g, N, B₁, B₂, by (set_option backward.isDefEq.respectTransparency false in
                             have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                             let q3 := Oom.V c.R0
                             have q4 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q5 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.L c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                             let q6 := Oom.L (g.P ^ shield 100)
                             have q7 := Oom.fuse_cancel _ _ _ _ _ _ q5 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q8 := Oom.fuse_both _ _ _ _ _ _ q7 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q9 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                             have q10 := Oom.fuse_cancel _ _ _ _ _ _ q9 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q11 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.L c.R0) (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q12 := Oom.fuse_both _ _ _ _ _ _ q11 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             let q13 := Oom.L (2 ^ c.R0)
                             have q14 := Oom.fuse_left _ _ _ _ _ _ q4 q13 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.L c.R0) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q16 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q17 := Oom.fuse_cancel _ _ _ _ _ _ q10 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q18 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q19 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q13 (Oom.dot (Int.ofNat 1) q3 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.R0)))
                             have q20 := Oom.fuse_pos _ _ _ _ _ _ q18 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q19
                             have q21 := Oom.fuse_neg _ _ _ _ _ _ q16 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q20
                             have q22 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.R0) (Oom.dot (Int.ofNat 1) q13 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Scale.R0_upper c)) q21
                             have q23 := Oom.fuse_pos _ _ _ _ _ _ q12 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q22)
                             have q24 := Oom.fuse_neg _ _ _ _ _ _ q8 rfl rfl rfl false false q23
                             have q28 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q29 := Oom.fuse_left _ _ _ _ _ _ q28 (Oom.L c.r0) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q30 := Oom.fuse_cancel _ _ _ _ _ _ q29 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q31 := Oom.fuse_both _ _ _ _ _ _ q30 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q34 := fun (q32 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.r0) (Oom.dot (Int.negSucc 0) q13 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                               (Scale.r0_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q13 _ _ _ rfl) q32)
                             have q35 := Oom.fuse_cancel _ _ _ _ _ _ q9 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q36 := Oom.fuse_cancel _ _ _ _ _ _ q35 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q37 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q38 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q13 (Oom.dot (Int.negSucc 0) q3 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.R0)))
                             have q39 := Oom.fuse_pos _ _ _ _ _ _ q37 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q38
                             have q40 := Oom.fuse_left _ _ _ _ _ _ q28 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q41 := Oom.fuse_cancel _ _ _ _ _ _ q40 (Oom.L c.r0) (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q42 := Oom.fuse_both _ _ _ _ _ _ q41 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q43 := Oom.fuse_neg _ _ _ _ _ _ q42 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q39
                             have q44 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q34 q43)
                             have q45 := Oom.fuse_cancel _ _ _ _ _ _ q35 (Oom.L c.r0) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q47 := Oom.fuse_pos _ _ _ _ _ _ q46 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q44
                             have q48 := Oom.fuse_neg _ _ _ _ _ _ q31 rfl rfl rfl true true q47
                             have q50 := Oom.fuse_cancel _ _ _ _ _ _ q35 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q54 := fun (q1 : Nat.lt c.r0 (g.P ^ shield 100)) => have q27 := (fun (q25 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) (Oom.L c.r0) Oom.dotZ)))) =>
                               And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q6 _ _ rfl) q25) :); have q49 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q27 q48) :);
                               have q52 := (Oom.fuse_pos _ _ _ _ _ _ q51 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ Oom.miss_zero q49 :);
                               (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q6 (Oom.dot (Int.ofNat 1) (Oom.L c.R0) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ hP) q24 q52 :)
                             exact Nat.le_of_not_gt q54), by (set_option backward.isDefEq.respectTransparency false in
                                                              let q2 := Nat.card (Bool × Fin c.k → Fin (Base.tints g + 1))
                                                              have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                              let q4 := Oom.V c.R0
                                                              have q5 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q6 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              let q7 := Oom.L q2
                                                              have q8 := Oom.fuse_cancel _ _ _ _ _ _ q6 q7 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q9 := Oom.fuse_both _ _ _ _ _ _ q8 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q10 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                              have q11 := Oom.fuse_cancel _ _ _ _ _ _ q10 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q12 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L c.R0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q13 := Oom.fuse_both _ _ _ _ _ _ q12 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              let q14 := Oom.L (2 ^ c.R0)
                                                              have q15 := Oom.fuse_left _ _ _ _ _ _ q5 q14 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q16 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.L c.R0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q17 := Oom.fuse_both _ _ _ _ _ _ q16 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q18 := Oom.fuse_cancel _ _ _ _ _ _ q11 q14 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q19 := Oom.fuse_both _ _ _ _ _ _ q18 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q20 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q14 (Oom.dot (Int.ofNat 1) q4 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ
                                                                (2 ^ c.R0)))
                                                              have q21 := Oom.fuse_pos _ _ _ _ _ _ q19 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q20
                                                              have q22 := Oom.fuse_neg _ _ _ _ _ _ q17 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q21
                                                              have q23 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.R0) (Oom.dot (Int.ofNat 1) q14 Oom.dotZ)))) _
                                                                (Oom.Laws.L_leRow _ _ (Scale.R0_upper c)) q22
                                                              have q24 := Oom.fuse_pos _ _ _ _ _ _ q13 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q23)
                                                              have q25 := Oom.fuse_neg _ _ _ _ _ _ q9 rfl rfl rfl false false q24
                                                              have q29 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q30 := Oom.fuse_left _ _ _ _ _ _ q29 (Oom.L c.r0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 q7 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q35 := fun (q33 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.r0) (Oom.dot (Int.negSucc 0) q14 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                                (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.r0_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q14 _ _ _ rfl) q33)
                                                              have q36 := Oom.fuse_cancel _ _ _ _ _ _ q10 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q37 := Oom.fuse_cancel _ _ _ _ _ _ q36 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q38 := Oom.fuse_both _ _ _ _ _ _ q37 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q39 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q14 (Oom.dot (Int.negSucc 0) q4 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ
                                                                (2 ^ c.R0)))
                                                              have q40 := Oom.fuse_pos _ _ _ _ _ _ q38 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q39
                                                              have q41 := Oom.fuse_left _ _ _ _ _ _ q29 q14 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q42 := Oom.fuse_cancel _ _ _ _ _ _ q41 (Oom.L c.r0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q43 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q44 := Oom.fuse_neg _ _ _ _ _ _ q43 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q40
                                                              have q45 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q35 q44)
                                                              have q46 := Oom.fuse_cancel _ _ _ _ _ _ q36 (Oom.L c.r0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q48 := Oom.fuse_pos _ _ _ _ _ _ q47 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q45
                                                              have q49 := Oom.fuse_neg _ _ _ _ _ _ q32 rfl rfl rfl true true q48
                                                              have q51 := Oom.fuse_cancel _ _ _ _ _ _ q36 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q52 := Oom.fuse_both _ _ _ _ _ _ q51 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q55 := fun (q1 : Nat.lt c.r0 q2) => have q28 := (fun (q26 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q7 (Oom.dot (Int.negSucc 0)
                                                                (Oom.L c.r0) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q7 _ _ rfl) q26) :); have q50 := (Oom.FM.Forward.toHolds _ _
                                                                (Oom.FM.Forward.lift1 _ _ q28 q49) :); have q53 := (Oom.fuse_pos _ _ _ _ _ _ q52 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ Oom.miss_zero q50 :);
                                                                (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q7 (Oom.dot (Int.ofNat 1) (Oom.L c.R0) Oom.dotZ)))) _
                                                                   (Oom.Laws.L_leRow _ _ hC) q25 q53 :)
                                                              exact Nat.le_of_not_gt q55), by (set_option backward.isDefEq.respectTransparency false in
                                                                                               have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                                               let q3 := Oom.V c.R0
                                                                                               have q4 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                               have q5 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.L c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                               have q6 := Oom.fuse_cancel _ _ _ _ _ _ q5 (Oom.L N) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                               have q7 := Oom.fuse_both _ _ _ _ _ _ q6 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                               have q8 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                                               have q9 := Oom.fuse_cancel _ _ _ _ _ _ q8 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                               have q10 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.L c.R0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                               have q11 := Oom.fuse_both _ _ _ _ _ _ q10 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                               let q12 := Oom.L (2 ^ c.R0)
                                                                                               have q13 := Oom.fuse_left _ _ _ _ _ _ q4 q12 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                               have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L c.R0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                               have q15 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                               have q16 := Oom.fuse_cancel _ _ _ _ _ _ q9 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                               have q17 := Oom.fuse_both _ _ _ _ _ _ q16 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                               have q18 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q12 (Oom.dot (Int.ofNat 1) q3 Oom.dotZ)))
                                                                                                 (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.R0)))
                                                                                               have q19 := Oom.fuse_pos _ _ _ _ _ _ q17 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q18
                                                                                               have q20 := Oom.fuse_neg _ _ _ _ _ _ q15 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q19
                                                                                               have q21 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.R0) (Oom.dot
                                                                                                 (Int.ofNat 1) q12 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Scale.R0_upper c)) q20
                                                                                               have q22 := Oom.fuse_pos _ _ _ _ _ _ q11 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q21)
                                                                                               have q23 := Oom.fuse_neg _ _ _ _ _ _ q7 rfl rfl rfl false false q22
                                                                                               have q27 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                               have q28 := Oom.fuse_left _ _ _ _ _ _ q27 (Oom.L c.r0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                               have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 (Oom.L N) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                               have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                               have q33 := fun (q31 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.r0) (Oom.dot
                                                                                                 (Int.negSucc 0) q12 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.r0_eq c))) (@Oom.Order.restore _ _ _ _
                                                                                                 (@Oom.Order.step _ _ q12 _ _ _ rfl) q31)
                                                                                               have q34 := Oom.fuse_cancel _ _ _ _ _ _ q8 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                               have q35 := Oom.fuse_cancel _ _ _ _ _ _ q34 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                               have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                               have q37 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q12 (Oom.dot (Int.negSucc 0) q3 Oom.dotZ)))
                                                                                                 (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.R0)))
                                                                                               have q38 := Oom.fuse_pos _ _ _ _ _ _ q36 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q37
                                                                                               have q39 := Oom.fuse_left _ _ _ _ _ _ q27 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                               have q40 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L c.r0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                               have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                               have q42 := Oom.fuse_neg _ _ _ _ _ _ q41 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q38
                                                                                               have q43 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q33 q42)
                                                                                               have q44 := Oom.fuse_cancel _ _ _ _ _ _ q34 (Oom.L c.r0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                               have q45 := Oom.fuse_both _ _ _ _ _ _ q44 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                               have q46 := Oom.fuse_pos _ _ _ _ _ _ q45 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q43
                                                                                               have q47 := Oom.fuse_neg _ _ _ _ _ _ q30 rfl rfl rfl true true q46
                                                                                               have q49 := Oom.fuse_cancel _ _ _ _ _ _ q34 (Oom.L N) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                               have q50 := Oom.fuse_both _ _ _ _ _ _ q49 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                               have q53 := fun (q1 : Nat.lt c.r0 N) => have q26 := (fun (q24 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L N)
                                                                                                 (Oom.dot (Int.negSucc 0) (Oom.L c.r0) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _
                                                                                                 (@Oom.Order.step _ _ _ _ _ _ rfl) q24) :); have q48 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q26 q47) :);
                                                                                                 have q51 := (Oom.fuse_pos _ _ _ _ _ _ q50 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ Oom.miss_zero q48 :);
                                                                                                 (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L N) (Oom.dot (Int.ofNat 1)
                                                                                                    (Oom.L c.R0) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ hN) q23 q51 :)
                                                                                               exact Nat.le_of_not_gt q53), by 
                                                                                              (set_option backward.isDefEq.respectTransparency false in
                                                                                               have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                                               let q3 := Oom.V c.R
                                                                                               have q4 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                               have q5 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.L c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                               have q6 := Oom.fuse_cancel _ _ _ _ _ _ q5 (Oom.L B₁) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                               have q7 := Oom.fuse_both _ _ _ _ _ _ q6 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                               have q8 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                                               have q9 := Oom.fuse_cancel _ _ _ _ _ _ q8 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                               have q10 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.L c.R) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                               have q11 := Oom.fuse_both _ _ _ _ _ _ q10 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                               let q12 := Oom.L (2 ^ c.R)
                                                                                               have q13 := Oom.fuse_left _ _ _ _ _ _ q4 q12 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                               have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L c.R) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                               have q15 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                               have q16 := Oom.fuse_cancel _ _ _ _ _ _ q9 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                               have q17 := Oom.fuse_both _ _ _ _ _ _ q16 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                               have q18 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q12 (Oom.dot (Int.ofNat 1) q3 Oom.dotZ)))
                                                                                                 (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.R)))
                                                                                               have q19 := Oom.fuse_pos _ _ _ _ _ _ q17 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q18
                                                                                               have q20 := Oom.fuse_neg _ _ _ _ _ _ q15 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q19
                                                                                               have q21 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.R) (Oom.dot
                                                                                                 (Int.ofNat 1) q12 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Scale.R_upper c)) q20
                                                                                               have q22 := Oom.fuse_pos _ _ _ _ _ _ q11 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q21)
                                                                                               have q23 := Oom.fuse_neg _ _ _ _ _ _ q7 rfl rfl rfl false false q22
                                                                                               have q27 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                               have q28 := Oom.fuse_left _ _ _ _ _ _ q27 (Oom.L c.r) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                               have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 (Oom.L B₁) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                               have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                               have q33 := fun (q31 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.r) (Oom.dot
                                                                                                 (Int.negSucc 0) q12 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.r_eq c))) (@Oom.Order.restore _ _ _ _
                                                                                                 (@Oom.Order.step _ _ q12 _ _ _ rfl) q31)
                                                                                               have q34 := Oom.fuse_cancel _ _ _ _ _ _ q8 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                               have q35 := Oom.fuse_cancel _ _ _ _ _ _ q34 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                               have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                               have q37 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q12 (Oom.dot (Int.negSucc 0) q3 Oom.dotZ)))
                                                                                                 (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.R)))
                                                                                               have q38 := Oom.fuse_pos _ _ _ _ _ _ q36 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q37
                                                                                               have q39 := Oom.fuse_left _ _ _ _ _ _ q27 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                               have q40 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L c.r) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                               have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                               have q42 := Oom.fuse_neg _ _ _ _ _ _ q41 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q38
                                                                                               have q43 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q33 q42)
                                                                                               have q44 := Oom.fuse_cancel _ _ _ _ _ _ q34 (Oom.L c.r) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                               have q45 := Oom.fuse_both _ _ _ _ _ _ q44 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                               have q46 := Oom.fuse_pos _ _ _ _ _ _ q45 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q43
                                                                                               have q47 := Oom.fuse_neg _ _ _ _ _ _ q30 rfl rfl rfl true true q46
                                                                                               have q49 := Oom.fuse_cancel _ _ _ _ _ _ q34 (Oom.L B₁) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                               have q50 := Oom.fuse_both _ _ _ _ _ _ q49 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                               have q53 := fun (q1 : Nat.lt c.r B₁) => have q26 := (fun (q24 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L B₁)
                                                                                                 (Oom.dot (Int.negSucc 0) (Oom.L c.r) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _
                                                                                                 (@Oom.Order.step _ _ _ _ _ _ rfl) q24) :); have q48 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q26 q47) :);
                                                                                                 have q51 := (Oom.fuse_pos _ _ _ _ _ _ q50 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ Oom.miss_zero q48 :);
                                                                                                 (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L B₁) (Oom.dot (Int.ofNat 1)
                                                                                                    (Oom.L c.R) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ h₁) q23 q51 :)
                                                                                               exact Nat.le_of_not_gt q53), by 
                                                                                              (set_option backward.isDefEq.respectTransparency false in
                                                                                               have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                                               let q3 := Oom.L c.dS
                                                                                               have q4 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                               have q5 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.L B₂) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                               have q6 := Oom.fuse_cancel _ _ _ _ _ _ q5 (Oom.L c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                               have q7 := Oom.fuse_both _ _ _ _ _ _ q6 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.negSucc 58) rfl
                                                                                               have q8 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 59)
                                                                                               have q9 := Oom.fuse_cancel _ _ _ _ _ _ q8 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                               have q10 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.L B₂) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                               have q11 := Oom.fuse_both _ _ _ _ _ _ q10 Oom.dotU (Int.negSucc 58) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                                               have q12 := Oom.fuse_pos _ _ _ _ _ _ q11 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _
                                                                                                 (@Oom.Laws.L_leRow B₂ _ h₂))
                                                                                               let q14 := Oom.L (shield 1000000000000000000 * c.dS)
                                                                                               have q16 := fun (q13 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.S) (Oom.dot
                                                                                                 (Int.negSucc 0) q14 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q14 _ _ _ rfl) q13)
                                                                                               have q17 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                                               have q18 := Oom.fuse_right _ _ _ _ _ _ q17 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                               have q19 := Oom.fuse_left _ _ _ _ _ _ q18 q14 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                               have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L c.S) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                               have q21 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) rfl
                                                                                               have q26 := fun (q22 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q14 (Oom.dot (Int.negSucc 0) q3 (Oom.dot
                                                                                                 (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))))) (q23 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                                                                 (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))) (q24 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                                                                 (Int.negSucc 0) q3 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q14 _ _ _
                                                                                                 (@Oom.Order.step _ _ _ q3 _ _ rfl) rfl) q22) q23 q24
                                                                                               have q27 := Oom.fuse_left _ _ _ _ _ _ q17 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                               have q28 := Oom.fuse_cancel _ _ _ _ _ _ q27 q3 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                               have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 q14 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                               have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
                                                                                               have q31 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                               have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) rfl
                                                                                               have q33 := Oom.Laws.L_num_lo _ _ (shield_eq 1000000000000000000) 59 rfl
                                                                                               have q34 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
                                                                                                 (shield 1000000000000000000)) Oom.dotZ)) q33
                                                                                               have q35 := Oom.fuse_pos _ _ _ _ _ _ q32 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q34
                                                                                               have q36 := Oom.fuse_neg _ _ _ _ _ _ q30 rfl rfl rfl false false q35
                                                                                               have q37 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 60)
                                                                                               have q38 := Oom.fuse_cancel _ _ _ _ _ _ q37 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                               have q39 := Oom.fuse_both _ _ _ _ _ _ q38 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 0) rfl
                                                                                               have q40 := Oom.fuse_pos _ _ _ _ _ _ q39 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false
                                                                                                 (Int.negSucc 0) rfl) q34
                                                                                               let q41 := Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) q14 (Oom.dot (Int.negSucc 0) q3 Oom.dotZ))
                                                                                               have q42 := Oom.FM.Forward.constImp (Oom.Miss false q41) _ q40
                                                                                               have q43 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1119)
                                                                                               have q44 := Oom.fuse_cancel _ _ _ _ _ _ q43 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                               have q45 := Oom.fuse_both _ _ _ _ _ _ q44 Oom.dotU (Int.negSucc 0) (Int.negSucc 1117) (Int.negSucc 0) rfl
                                                                                               let q47 := Oom.L (shield 1000000000000000000 * c.R)
                                                                                               have q49 := fun (q46 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3 (Oom.dot (Int.negSucc 0) q47 Oom.dotZ)))) =>
                                                                                                 Oom.Laws.L_leRow _ _ (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q47 q3 _ _ rfl) q46)
                                                                                               let q51 := Oom.L c.R
                                                                                               have q55 := fun (q50 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q47 (Oom.dot (Int.negSucc 0) q51 (Oom.dot
                                                                                                 (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))))) (q52 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                                                                 (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))) (q53 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                                                                 (Int.negSucc 0) q51 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q47 _ _ _
                                                                                                 (@Oom.Order.step _ _ _ q51 _ _ rfl) rfl) q50) q52 q53
                                                                                               let q57 := Oom.L (shield 1000000000000000000 * c.R0)
                                                                                               have q59 := fun (q56 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q51 (Oom.dot (Int.negSucc 0) q57 Oom.dotZ)))) =>
                                                                                                 Oom.Laws.L_leRow _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q57 q51 _ _ rfl) q56)
                                                                                               let q61 := Oom.L c.R0
                                                                                               have q65 := fun (q60 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q57 (Oom.dot (Int.negSucc 0) q61 (Oom.dot
                                                                                                 (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))))) (q62 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                                                                 (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))) (q63 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                                                                 (Int.negSucc 0) q61 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q57 _ _ _
                                                                                                 (@Oom.Order.step _ _ _ q61 _ _ rfl) rfl) q60) q62 q63
                                                                                               let q67 := Oom.L (g.P ^ shield 100)
                                                                                               have q69 := fun (q66 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q61 (Oom.dot (Int.negSucc 0) q67 Oom.dotZ)))) =>
                                                                                                 Oom.Laws.L_leRow _ _ hP (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q67 q61 _ _ rfl) q66)
                                                                                               have q70 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (g.P ^ shield 100)) _ (shield_eq 100) (@Eq.refl Bool true)
                                                                                               have q71 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 100)
                                                                                               have q72 := Oom.fuse_left _ _ _ _ _ _ q71 (Oom.L g.P) (Int.negSucc 99) (Int.negSucc 0) rfl
                                                                                               have q73 := Oom.fuse_cancel _ _ _ _ _ _ q72 q67 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                               have q74 := Oom.fuse_both _ _ _ _ _ _ q73 Oom.dotU (Int.ofNat 0) (Int.negSucc 999) (Int.ofNat 10) rfl
                                                                                               have q75 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.L g.P) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                               have q76 := Oom.fuse_both _ _ _ _ _ _ q75 Oom.dotU (Int.ofNat 10) (Int.negSucc 9) (Int.ofNat 0) rfl
                                                                                               have q79 := fun (q77 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L g.P) (Oom.dot (Int.negSucc 0)
                                                                                                 (Oom.L 1024) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Base.P_min c.k c.M g) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q77)
                                                                                               have q80 := Oom.fuse_left _ _ _ _ _ _ q17 (Oom.L 1024) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                               have q81 := Oom.fuse_cancel _ _ _ _ _ _ q80 (Oom.L g.P) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                               have q82 := Oom.fuse_both _ _ _ _ _ _ q81 Oom.dotU (Int.ofNat 0) (Int.negSucc 9) (Int.ofNat 10) rfl
                                                                                               have q83 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.L 1024) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                               have q84 := Oom.fuse_both _ _ _ _ _ _ q83 Oom.dotU (Int.ofNat 10) (Int.negSucc 9) (Int.ofNat 0) rfl
                                                                                               have q85 := Oom.fuse_pos _ _ _ _ _ _ q84 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1024 rfl 10
                                                                                                 (@Eq.refl Bool true)))
                                                                                               have q86 := Oom.fuse_neg _ _ _ _ _ _ q82 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q85
                                                                                               have q87 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q79 q86)
                                                                                               have q88 := Oom.fuse_pos _ _ _ _ _ _ q76 rfl rfl rfl true _ Oom.miss_zero q87
                                                                                               have q89 := Oom.fuse_neg _ _ _ _ _ _ q74 rfl rfl rfl false false q88
                                                                                               have q90 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q67 (Oom.dot (Int.negSucc 99)
                                                                                                 (Oom.L g.P) Oom.dotZ)))) _ q70 q89
                                                                                               have q91 := Oom.fuse_cancel _ _ _ _ _ _ q2 q67 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                               have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.ofNat 1000) (Int.negSucc 999) (Int.ofNat 0) rfl
                                                                                               have q93 := Oom.fuse_pos _ _ _ _ _ _ q92 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                                 (Oom.FM.Forward.toHolds _ _ q90)
                                                                                               have q94 := Oom.fuse_left _ _ _ _ _ _ q17 q67 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                               have q95 := Oom.fuse_cancel _ _ _ _ _ _ q94 q61 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                               have q96 := Oom.fuse_both _ _ _ _ _ _ q95 Oom.dotU (Int.ofNat 0) (Int.negSucc 999) (Int.ofNat 1000) (@Eq.refl ℤ (Int.ofNat 1000))
                                                                                               have q97 := Oom.fuse_neg _ _ _ _ _ _ q96 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q93
                                                                                               have q98 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q69 q97)
                                                                                               have q99 := Oom.fuse_left _ _ _ _ _ _ q2 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                               have q100 := Oom.fuse_cancel _ _ _ _ _ _ q99 q61 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                               have q101 := Oom.fuse_both _ _ _ _ _ _ q100 Oom.dotU (Int.ofNat 1059) (Int.negSucc 999) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
                                                                                               have q102 := Oom.fuse_pos _ _ _ _ _ _ q101 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q35 q98
                                                                                               have q103 := Oom.fuse_left _ _ _ _ _ _ q27 q61 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                               have q104 := Oom.fuse_cancel _ _ _ _ _ _ q103 q57 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                               have q105 := Oom.fuse_both _ _ _ _ _ _ q104 Oom.dotU (Int.ofNat 0) (Int.negSucc 1058) (Int.ofNat 1059) (@Eq.refl ℤ (Int.ofNat 1059))
                                                                                               have q106 := Oom.fuse_neg _ _ _ _ _ _ q105 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q102
                                                                                               have q107 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1001)
                                                                                               have q108 := Oom.fuse_cancel _ _ _ _ _ _ q107 q61 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                               have q109 := Oom.fuse_both _ _ _ _ _ _ q108 Oom.dotU (Int.negSucc 0) (Int.negSucc 999) (Int.negSucc 0) rfl
                                                                                               have q110 := Oom.fuse_pos _ _ _ _ _ _ q109 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q98
                                                                                               have q111 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 1058) Oom.dotU (Oom.dot (Int.ofNat 1) q57 Oom.dotZ))) _ q110
                                                                                               have q112 := Oom.FM.Forward.lift3 _ _ _ _ q65 q106 (@Oom.FM.Forward.constImp _ _ q40) q111
                                                                                               have q113 := Oom.fuse_cancel _ _ _ _ _ _ q2 q57 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                               have q114 := Oom.fuse_both _ _ _ _ _ _ q113 Oom.dotU (Int.ofNat 1059) (Int.negSucc 1058) (Int.ofNat 0) rfl
                                                                                               have q115 := Oom.fuse_pos _ _ _ _ _ _ q114 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                                 (Oom.FM.Forward.toHolds _ _ q112)
                                                                                               have q116 := Oom.fuse_left _ _ _ _ _ _ q17 q57 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                               have q117 := Oom.fuse_cancel _ _ _ _ _ _ q116 q51 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                               have q118 := Oom.fuse_both _ _ _ _ _ _ q117 Oom.dotU (Int.ofNat 0) (Int.negSucc 1058) (Int.ofNat 1059) (@Eq.refl ℤ (Int.ofNat 1059))
                                                                                               have q119 := Oom.fuse_neg _ _ _ _ _ _ q118 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q115
                                                                                               have q120 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q59 q119)
                                                                                               have q121 := Oom.fuse_cancel _ _ _ _ _ _ q99 q51 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                               have q122 := Oom.fuse_both _ _ _ _ _ _ q121 Oom.dotU (Int.ofNat 1118) (Int.negSucc 1058) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
                                                                                               have q123 := Oom.fuse_pos _ _ _ _ _ _ q122 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q35 q120
                                                                                               have q124 := Oom.fuse_left _ _ _ _ _ _ q27 q51 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                               have q125 := Oom.fuse_cancel _ _ _ _ _ _ q124 q47 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                               have q126 := Oom.fuse_both _ _ _ _ _ _ q125 Oom.dotU (Int.ofNat 0) (Int.negSucc 1117) (Int.ofNat 1118) (@Eq.refl ℤ (Int.ofNat 1118))
                                                                                               have q127 := Oom.fuse_neg _ _ _ _ _ _ q126 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q123
                                                                                               have q128 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1060)
                                                                                               have q129 := Oom.fuse_cancel _ _ _ _ _ _ q128 q51 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                               have q130 := Oom.fuse_both _ _ _ _ _ _ q129 Oom.dotU (Int.negSucc 0) (Int.negSucc 1058) (Int.negSucc 0) rfl
                                                                                               have q131 := Oom.fuse_pos _ _ _ _ _ _ q130 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q120
                                                                                               have q132 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 1117) Oom.dotU (Oom.dot (Int.ofNat 1) q47 Oom.dotZ))) _ q131
                                                                                               have q133 := Oom.FM.Forward.lift3 _ _ _ _ q55 q127 (@Oom.FM.Forward.constImp _ _ q40) q132
                                                                                               have q134 := Oom.fuse_cancel _ _ _ _ _ _ q2 q47 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                               have q135 := Oom.fuse_both _ _ _ _ _ _ q134 Oom.dotU (Int.ofNat 1118) (Int.negSucc 1117) (Int.ofNat 0) rfl
                                                                                               have q136 := Oom.fuse_pos _ _ _ _ _ _ q135 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                                 (Oom.FM.Forward.toHolds _ _ q133)
                                                                                               have q137 := Oom.fuse_left _ _ _ _ _ _ q17 q47 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                               have q138 := Oom.fuse_cancel _ _ _ _ _ _ q137 q3 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                               have q139 := Oom.fuse_both _ _ _ _ _ _ q138 Oom.dotU (Int.ofNat 0) (Int.negSucc 1117) (Int.ofNat 1118) (@Eq.refl ℤ (Int.ofNat 1118))
                                                                                               have q140 := Oom.fuse_neg _ _ _ _ _ _ q139 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q136
                                                                                               have q141 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q49 q140)
                                                                                               have q142 := Oom.fuse_pos _ _ _ _ _ _ q45 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q141
                                                                                               have q143 := Oom.FM.Forward.constImp (Oom.Miss false q41) _ q142
                                                                                               have q144 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q26 q36 q42 q143)
                                                                                               have q145 := Oom.fuse_cancel _ _ _ _ _ _ q2 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                               have q146 := Oom.fuse_cancel _ _ _ _ _ _ q145 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                               have q147 := Oom.fuse_both _ _ _ _ _ _ q146 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) rfl
                                                                                               have q148 := Oom.fuse_pos _ _ _ _ _ _ q147 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q144
                                                                                               have q149 := Oom.fuse_neg _ _ _ _ _ _ q21 rfl rfl rfl false false q148
                                                                                               have q150 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q16 q149)
                                                                                               have q151 := Oom.fuse_pos _ _ _ _ _ _ q7 rfl rfl rfl true _ q12 q150
                                                                                               have q152 := fun (q1 : Nat.lt c.S B₂) => And.left (Oom.Laws.L_ltRow _ _ q1) q151
                                                                                               exact Nat.le_of_not_gt q152), ?_, ?_⟩⟩
  · simpa only [L1, H1, c.r0_eq] using off₁
  · simpa only [L2, H2, c.r_eq] using off₂

namespace Data
variable (g : Data c)

lemma P_upper : g.P ≤ c.r0 := by (set_option backward.isDefEq.respectTransparency false in
                                  have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 99)
                                  let q3 := Oom.L g.P
                                  have q4 := Oom.fuse_both _ _ _ _ _ _ q2 q3 (Int.ofNat 1) (Int.negSucc 99) (Int.negSucc 0) rfl
                                  have q5 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.L c.r0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                  have q6 := Oom.fuse_both _ _ _ _ _ _ q5 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                  have q7 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 10)
                                  have q8 := Oom.fuse_cancel _ _ _ _ _ _ q7 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                                  have q9 := Oom.fuse_both _ _ _ _ _ _ q8 Oom.dotU (Int.ofNat 0) (Int.negSucc 9) (Int.negSucc 0) rfl
                                  have q12 := fun (q10 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3 (Oom.dot (Int.negSucc 0) (Oom.L 1024) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Base.P_min c.k c.M g.toBase)
                                    (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q3 _ _ rfl) q10)
                                  have q13 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                  have q14 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.L 1024) (Int.negSucc 0) (Int.negSucc 0) rfl
                                  have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 q3 (Int.ofNat 1) (Int.ofNat 1) rfl
                                  have q16 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.ofNat 0) (Int.negSucc 9) (Int.ofNat 10) rfl
                                  have q17 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                  have q18 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.L 1024) (Int.negSucc 0) (Int.ofNat 1) rfl
                                  have q19 := Oom.fuse_both _ _ _ _ _ _ q18 Oom.dotU (Int.ofNat 10) (Int.negSucc 9) (Int.ofNat 0) rfl
                                  have q20 := Oom.fuse_pos _ _ _ _ _ _ q19 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1024 rfl 10 rfl))
                                  have q21 := Oom.fuse_neg _ _ _ _ _ _ q16 rfl rfl rfl false false q20
                                  have q22 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q12 q21)
                                  have q23 := Oom.fuse_pos _ _ _ _ _ _ q9 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q22
                                  have q26 := fun (q24 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.r0) (Oom.dot (Int.negSucc 0) (Oom.L (g.P ^ shield 100)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                    (@P_small c g) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q24)
                                  have q27 := Oom.fuse_right _ _ _ _ _ _ q13 q3 (Int.negSucc 99) (Int.ofNat 100) rfl
                                  have q28 := Oom.fuse_left _ _ _ _ _ _ q27 (Oom.L (g.P ^ shield 100)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                  have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 (Oom.L c.r0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                  have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                  have q31 := Oom.fuse_cancel _ _ _ _ _ _ q17 q3 (Int.ofNat 100) (Int.negSucc 99) rfl
                                  have q32 := Oom.fuse_cancel _ _ _ _ _ _ q31 (Oom.L (g.P ^ shield 100)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                  have q33 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                  have q34 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (g.P ^ shield 100)) (Oom.dot (Int.negSucc 99) q3 Oom.dotZ))) (@Oom.Laws.L_powRow_lo _ _ _ rfl 100
                                    (@shield_eq _) (@Eq.refl Bool true))
                                  have q35 := Oom.fuse_pos _ _ _ _ _ _ q33 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q34
                                  have q36 := Oom.fuse_neg _ _ _ _ _ _ q30 rfl rfl rfl false false q35
                                  have q37 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q26 q36)
                                  have q38 := Oom.fuse_pos _ _ _ _ _ _ q6 rfl rfl rfl true _ q23 q37
                                  have q39 := fun (q1 : Nat.lt c.r0 g.P) => And.left (Oom.Laws.L_ltRow _ _ q1) q38
                                  exact Nat.le_of_not_gt q39)

/-- Factor chosen to get capacity per axis exactly the number of catalysts;
see `capacity`. -/
def layout : Layout c where
  M := g.F.M
  factor := 2 * (g.h + g.F.m * g.F.h) * (4 * radixD c.M)
  M_pos := g.F.M_pos
  M_le := by (set_option backward.isDefEq.respectTransparency false in
              have q2 := Oom.Laws.L_leRow _ _ (@Base.P_M c.k c.M g.toBase)
              have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
              let q4 := Oom.V c.R0
              have q5 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
              let q6 := Oom.L g.P
              have q7 := Oom.fuse_left _ _ _ _ _ _ q5 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
              let q8 := Oom.L g.F.M
              have q9 := Oom.fuse_cancel _ _ _ _ _ _ q7 q8 (Int.negSucc 0) (Int.negSucc 0) rfl
              have q10 := Oom.fuse_both _ _ _ _ _ _ q9 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
              have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
              have q12 := Oom.fuse_cancel _ _ _ _ _ _ q11 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
              have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
              have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
              have q15 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.r0_eq c))
              let q16 := Oom.L (2 ^ c.R0)
              have q17 := Oom.fuse_left _ _ _ _ _ _ q5 q16 (Int.ofNat 1) (Int.ofNat 1) rfl
              let q18 := Oom.L c.r0
              have q19 := Oom.fuse_cancel _ _ _ _ _ _ q17 q18 (Int.negSucc 0) (Int.negSucc 0) rfl
              have q20 := Oom.fuse_both _ _ _ _ _ _ q19 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
              have q21 := Oom.fuse_cancel _ _ _ _ _ _ q12 q16 (Int.ofNat 1) (Int.negSucc 0) rfl
              have q22 := Oom.fuse_both _ _ _ _ _ _ q21 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
              have q23 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q16 (Oom.dot (Int.ofNat 1) q4 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.R0)))
              have q24 := Oom.fuse_pos _ _ _ _ _ _ q22 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q23
              have q25 := Oom.fuse_neg _ _ _ _ _ _ q20 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q24
              have q26 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q18 (Oom.dot (Int.ofNat 1) q16 Oom.dotZ)))) _ q15 q25
              have q27 := Oom.fuse_cancel _ _ _ _ _ _ q12 q18 (Int.ofNat 1) (Int.negSucc 0) rfl
              have q28 := Oom.fuse_both _ _ _ _ _ _ q27 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
              have q29 := Oom.fuse_pos _ _ _ _ _ _ q28 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q26)
              have q30 := Oom.fuse_left _ _ _ _ _ _ q5 q18 (Int.ofNat 1) (Int.ofNat 1) rfl
              have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
              have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
              have q33 := Oom.fuse_neg _ _ _ _ _ _ q32 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q29
              have q34 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q6 (Oom.dot (Int.ofNat 1) q18 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (@P_upper c g)) q33
              have q35 := Oom.fuse_pos _ _ _ _ _ _ q14 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q34)
              have q36 := Oom.fuse_neg _ _ _ _ _ _ q10 rfl rfl rfl false false q35
              have q40 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
              have q41 := Oom.fuse_left _ _ _ _ _ _ q40 q18 (Int.negSucc 0) (Int.negSucc 0) rfl
              have q42 := Oom.fuse_cancel _ _ _ _ _ _ q41 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
              have q43 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
              have q46 := fun (q44 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q18 (Oom.dot (Int.negSucc 0) q16 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.r0_eq c)))
                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q16 q18 _ _ rfl) q44)
              have q47 := Oom.fuse_cancel _ _ _ _ _ _ q11 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
              have q48 := Oom.fuse_cancel _ _ _ _ _ _ q47 q16 (Int.negSucc 0) (Int.ofNat 1) rfl
              have q49 := Oom.fuse_both _ _ _ _ _ _ q48 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
              have q50 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q16 (Oom.dot (Int.negSucc 0) q4 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.R0)))
              have q51 := Oom.fuse_pos _ _ _ _ _ _ q49 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q50
              have q52 := Oom.fuse_left _ _ _ _ _ _ q40 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
              have q53 := Oom.fuse_cancel _ _ _ _ _ _ q52 q18 (Int.ofNat 1) (Int.ofNat 1) rfl
              have q54 := Oom.fuse_both _ _ _ _ _ _ q53 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
              have q55 := Oom.fuse_neg _ _ _ _ _ _ q54 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q51
              have q56 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q46 q55)
              have q57 := Oom.fuse_cancel _ _ _ _ _ _ q47 q18 (Int.negSucc 0) (Int.ofNat 1) rfl
              have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
              have q59 := Oom.fuse_pos _ _ _ _ _ _ q58 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q56
              have q60 := Oom.fuse_neg _ _ _ _ _ _ q43 rfl rfl rfl true true q59
              have q62 := Oom.fuse_cancel _ _ _ _ _ _ q47 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
              have q63 := Oom.fuse_both _ _ _ _ _ _ q62 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
              have q66 := fun (q1 : Nat.lt c.r0 g.F.M) => have q39 := (fun (q37 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 (Oom.dot (Int.negSucc 0) q18 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1)
                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q18 q8 _ _ rfl) q37) :); have q61 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q39 q60) :); have q64 := (Oom.fuse_pos _ _ _ _ _ _ q63 (@Eq.refl Bool true)
                (@Eq.refl Bool true) (@Eq.refl Bool true) false _ Oom.miss_zero q61 :); (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q8 (Oom.dot (Int.ofNat 1) q6 Oom.dotZ)))) _ q2 q36 q64 :)
              exact Nat.le_of_not_gt q66)
  factor_pos := by (set_option backward.isDefEq.respectTransparency false in
                    let q2 := g.F
                    let q3 := q2.m * q2.h
                    let q4 := g.h + q3
                    let q5 := 2 * q4
                    let q6 := radixD c.M
                    let q7 := q5 * (4 * q6)
                    have q8 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                    have q9 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                    let q10 := Oom.L q7
                    have q11 := Oom.fuse_cancel _ _ _ _ _ _ q9 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q12 := Oom.fuse_both _ _ _ _ _ _ q11 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q13 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                    have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q15 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q16 := Oom.fuse_pos _ _ _ _ _ _ q15 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 rfl))
                    have q17 := Oom.fuse_neg _ _ _ _ _ _ q12 rfl rfl rfl true true q16
                    let q19 := Oom.L (4 * q6)
                    let q20 := Oom.L q5
                    let q21 := Oom.dot (Int.negSucc 0) q20 Oom.dotZ
                    have q25 := fun (q18 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q10 (Oom.dot (Int.negSucc 0) q19 q21)))) (q22 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q21)) (q23 : Oom.Miss false
                      (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q19 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q10 _ _ _
                      (@Oom.Order.step _ _ q20 q19 _ q21 rfl) rfl) q18) q22 q23
                    have q26 := Oom.fuse_left _ _ _ _ _ _ q8 q20 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q27 := Oom.fuse_left _ _ _ _ _ _ q26 q19 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q28 := Oom.fuse_cancel _ _ _ _ _ _ q27 q10 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q29 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.ofNat 0) (Int.negSucc 10000000000000000000001) (Int.ofNat 10000000000000000000002) (@Eq.refl ℤ (Int.ofNat 10000000000000000000002))
                    let q31 := Oom.L q4
                    have q35 := fun (q30 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q20 (Oom.dot (Int.negSucc 0) q31 (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ))))) (q32 : Oom.Miss false (Oom.dot
                      (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ))) (q33 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q31 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q20 _ _ _ (@Oom.Order.step _ _ _ q31 _ _ rfl) rfl) q30) q32 q33
                    have q36 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.L 2) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q37 := Oom.fuse_left _ _ _ _ _ _ q36 q31 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q38 := Oom.fuse_cancel _ _ _ _ _ _ q37 q20 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q39 := Oom.fuse_both _ _ _ _ _ _ q38 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                    have q40 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q4))
                    let q41 := Oom.L q2.h
                    have q42 := Oom.fuse_left _ _ _ _ _ _ q8 q41 (Int.negSucc 0) (Int.negSucc 0) rfl
                    let q43 := Oom.L q2.m
                    have q44 := Oom.fuse_left _ _ _ _ _ _ q42 q43 (Int.negSucc 0) (Int.negSucc 0) rfl
                    let q45 := Oom.L q3
                    have q46 := Oom.fuse_cancel _ _ _ _ _ _ q44 q45 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q50 := fun (q48 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q41 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@h_pos c.k q2) (@Oom.Order.restore _ _ _ _
                      (@Oom.Order.step _ _ _ q41 _ _ rfl) q48)
                    have q51 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q52 := Oom.fuse_cancel _ _ _ _ _ _ q51 q41 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q53 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q54 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q55 := Oom.fuse_both _ _ _ _ _ _ q54 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q56 := Oom.fuse_pos _ _ _ _ _ _ q55 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 rfl 0 (@Eq.refl Bool true)))
                    have q57 := Oom.fuse_neg _ _ _ _ _ _ q53 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q56
                    have q58 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q50 q57)
                    have q59 := Oom.fuse_cancel _ _ _ _ _ _ q13 q41 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q60 := Oom.fuse_both _ _ _ _ _ _ q59 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q61 := Oom.fuse_pos _ _ _ _ _ _ q60 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q58
                    have q64 := fun (q62 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q43 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@m_pos c.k q2) (@Oom.Order.restore _ _ _ _
                      (@Oom.Order.step _ _ _ q43 _ _ rfl) q62)
                    have q65 := Oom.fuse_cancel _ _ _ _ _ _ q51 q43 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q66 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q67 := Oom.fuse_neg _ _ _ _ _ _ q66 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q56
                    have q68 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q64 q67)
                    have q69 := Oom.fuse_left _ _ _ _ _ _ q13 q41 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q70 := Oom.fuse_cancel _ _ _ _ _ _ q69 q43 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q71 := Oom.fuse_both _ _ _ _ _ _ q70 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q72 := Oom.fuse_pos _ _ _ _ _ _ q71 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q61 q68
                    have q73 := Oom.fuse_neg _ _ _ _ _ _ q47 rfl rfl rfl false false q72
                    have q74 := Oom.fuse_cancel _ _ _ _ _ _ q13 q43 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q75 := Oom.fuse_both _ _ _ _ _ _ q74 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                    have q76 := Oom.fuse_pos _ _ _ _ _ _ q75 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q68
                    let q77 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q45 Oom.dotZ)
                    have q78 := Oom.FM.Forward.constImp (Oom.Miss false q77) _ q76
                    have q79 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q45 (Oom.dot (Int.negSucc 0) q43 (Oom.dot (Int.negSucc 0) q41 Oom.dotZ))))) (Oom.Miss false (Oom.dot
                      (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q43 Oom.dotZ))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q41 Oom.dotZ))) _ (Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ q3)) q73 q78
                      (@Oom.FM.Forward.constImp _ _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ q59 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) q58))
                    have q80 := Oom.fuse_cancel _ _ _ _ _ _ q13 q45 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q81 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q82 := Oom.fuse_pos _ _ _ _ _ _ q81 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q79)
                    have q83 := Oom.fuse_left _ _ _ _ _ _ q8 q45 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q84 := Oom.fuse_cancel _ _ _ _ _ _ q83 q31 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q85 := Oom.fuse_both _ _ _ _ _ _ q84 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q86 := Oom.fuse_neg _ _ _ _ _ _ q85 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q82
                    have q87 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q31 (Oom.dot (Int.negSucc 0) q45 Oom.dotZ)))) _ q40 q86
                    have q88 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.L 2) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q89 := Oom.fuse_cancel _ _ _ _ _ _ q88 q31 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q90 := Oom.fuse_both _ _ _ _ _ _ q89 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                    have q91 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L 2) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                    have q93 := Oom.fuse_pos _ _ _ _ _ _ q92 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 2 rfl 1 (@Eq.refl Bool true)))
                    have q94 := Oom.fuse_pos _ _ _ _ _ _ q90 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q93 (Oom.FM.Forward.toHolds _ _ q87)
                    have q95 := Oom.fuse_neg _ _ _ _ _ _ q39 rfl rfl rfl false false q94
                    have q96 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                    have q97 := Oom.fuse_cancel _ _ _ _ _ _ q96 (Oom.L 2) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q98 := Oom.fuse_both _ _ _ _ _ _ q97 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q99 := Oom.fuse_pos _ _ _ _ _ _ q98 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 2 rfl 1 (@Eq.refl Bool true)))
                    let q100 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) q20 Oom.dotZ)
                    have q101 := Oom.FM.Forward.constImp (Oom.Miss false q100) _ q99
                    have q102 := Oom.fuse_cancel _ _ _ _ _ _ q13 q31 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q103 := Oom.fuse_both _ _ _ _ _ _ q102 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                    have q104 := Oom.fuse_pos _ _ _ _ _ _ q103 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q87)
                    have q105 := Oom.FM.Forward.constImp (Oom.Miss false q100) _ q104
                    have q106 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q35 q95 q101 q105)
                    have q107 := Oom.fuse_cancel _ _ _ _ _ _ q13 q20 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q108 := Oom.fuse_both _ _ _ _ _ _ q107 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                    have q109 := Oom.fuse_pos _ _ _ _ _ _ q108 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q106
                    let q111 := Oom.L q6
                    have q115 := fun (q110 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q19 (Oom.dot (Int.negSucc 0) q111 (Oom.dot (Int.negSucc 0) (Oom.L 4) Oom.dotZ))))) (q112 : Oom.Miss false (Oom.dot
                      (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 4) Oom.dotZ))) (q113 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q111 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q19 _ _ _ (@Oom.Order.step _ _ _ q111 _ _ rfl) rfl) q110) q112 q113
                    have q116 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.L 4) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q117 := Oom.fuse_left _ _ _ _ _ _ q116 q111 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q118 := Oom.fuse_cancel _ _ _ _ _ _ q117 q19 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q119 := Oom.fuse_both _ _ _ _ _ _ q118 Oom.dotU (Int.ofNat 0) (Int.negSucc 10000000000000000000000) (Int.ofNat 10000000000000000000001) (@Eq.refl ℤ (Int.ofNat 10000000000000000000001))
                    let q121 := shield 10000 * c.M
                    let q122 := q121 - 1
                    let q123 := Oom.L (2 ^ q122)
                    have q125 := fun (q120 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q111 (Oom.dot (Int.negSucc 0) q123 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ q6 rfl) (@Oom.Order.restore _ _ _ _
                      (@Oom.Order.step _ _ q123 q111 _ _ rfl) q120)
                    let q127 := Oom.V q122
                    let q128 := Oom.V q121
                    have q130 := fun (q126 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q127 (Oom.dot (Int.ofNat 1) (Oom.V 1) (Oom.dot (Int.negSucc 0) q128 Oom.dotZ))))) => Oom.Laws.V_sub_lo _ _ _ rfl
                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q127 _ _ _ (@Oom.Order.step _ _ q128 _ _ _ rfl) rfl) q126)
                    have q131 := Oom.fuse_left _ _ _ _ _ _ q8 q128 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q132 := Oom.fuse_left _ _ _ _ _ _ q131 (Oom.V 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q133 := Oom.fuse_cancel _ _ _ _ _ _ q132 q127 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q134 := Oom.fuse_both _ _ _ _ _ _ q133 Oom.dotU (Int.ofNat 0) (Int.negSucc 9999999999999999999998) (Int.ofNat 9999999999999999999999) (@Eq.refl ℤ (Int.ofNat 9999999999999999999999))
                    have q135 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ q121) _ (shield_eq 10000)
                    have q136 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
                    have q137 := Oom.fuse_left _ _ _ _ _ _ q136 (Oom.V c.M) (Int.negSucc 9999) (Int.negSucc 0) rfl
                    have q138 := Oom.fuse_cancel _ _ _ _ _ _ q137 q128 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q139 := Oom.fuse_both _ _ _ _ _ _ q138 Oom.dotU (Int.ofNat 0) (Int.negSucc 9999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                    have q140 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q141 := Oom.fuse_both _ _ _ _ _ _ q140 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                    have q144 := fun (q142 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q142)
                    have q145 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                    have q146 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q145)
                    have q147 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q148 := Oom.fuse_both _ _ _ _ _ _ q147 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                    have q149 := Oom.fuse_pos _ _ _ _ _ _ q148 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q146
                    have q150 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q151 := Oom.fuse_cancel _ _ _ _ _ _ q150 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q152 := Oom.fuse_both _ _ _ _ _ _ q151 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                    have q153 := Oom.fuse_neg _ _ _ _ _ _ q152 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q149
                    have q154 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q144 q153)
                    have q155 := Oom.fuse_pos _ _ _ _ _ _ q141 rfl rfl rfl true _ Oom.miss_zero q154
                    have q156 := Oom.fuse_neg _ _ _ _ _ _ q139 rfl rfl rfl false false q155
                    have q157 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q128 (Oom.dot (Int.negSucc 9999) (Oom.V c.M) Oom.dotZ)))) _ q135 q156
                    have q158 := Oom.fuse_cancel _ _ _ _ _ _ q13 q128 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q159 := Oom.fuse_both _ _ _ _ _ _ q158 Oom.dotU (Int.ofNat 10000000000000000000000) (Int.negSucc 9999999999999999999999) (Int.ofNat 0) rfl
                    have q160 := Oom.fuse_pos _ _ _ _ _ _ q159 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q157)
                    have q161 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 1) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (@Eq.refl ℕ 1)))
                    have q162 := Oom.fuse_left _ _ _ _ _ _ q13 q128 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q163 := Oom.fuse_cancel _ _ _ _ _ _ q162 (Oom.V 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q164 := Oom.fuse_both _ _ _ _ _ _ q163 Oom.dotU (Int.ofNat 9999999999999999999999) (Int.ofNat 1) (Int.ofNat 10000000000000000000000) (@Eq.refl ℤ (Int.ofNat 10000000000000000000000))
                    have q165 := Oom.fuse_pos _ _ _ _ _ _ q164 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q160 q161
                    have q166 := Oom.fuse_neg _ _ _ _ _ _ q134 rfl rfl rfl false false q165
                    have q167 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q130 q166)
                    have q168 := Oom.fuse_cancel _ _ _ _ _ _ q13 q127 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q169 := Oom.fuse_both _ _ _ _ _ _ q168 Oom.dotU (Int.ofNat 9999999999999999999999) (Int.negSucc 9999999999999999999998) (Int.ofNat 0) rfl
                    have q170 := Oom.fuse_pos _ _ _ _ _ _ q169 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q167
                    have q171 := Oom.fuse_left _ _ _ _ _ _ q8 q127 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q172 := Oom.fuse_cancel _ _ _ _ _ _ q171 q123 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q173 := Oom.fuse_both _ _ _ _ _ _ q172 Oom.dotU (Int.ofNat 0) (Int.negSucc 9999999999999999999998) (Int.ofNat 9999999999999999999999) (@Eq.refl ℤ (Int.ofNat 9999999999999999999999))
                    have q174 := Oom.fuse_neg _ _ _ _ _ _ q173 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q170
                    have q175 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q123 (Oom.dot (Int.negSucc 0) q127 Oom.dotZ)))) _ (@Oom.Laws.L_powTwo_lo q122 _ rfl) q174
                    have q176 := Oom.fuse_cancel _ _ _ _ _ _ q13 q123 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q177 := Oom.fuse_both _ _ _ _ _ _ q176 Oom.dotU (Int.ofNat 9999999999999999999999) (Int.negSucc 9999999999999999999998) (Int.ofNat 0) rfl
                    have q178 := Oom.fuse_pos _ _ _ _ _ _ q177 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q175)
                    have q179 := Oom.fuse_left _ _ _ _ _ _ q8 q123 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q180 := Oom.fuse_cancel _ _ _ _ _ _ q179 q111 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q181 := Oom.fuse_both _ _ _ _ _ _ q180 Oom.dotU (Int.ofNat 0) (Int.negSucc 9999999999999999999998) (Int.ofNat 9999999999999999999999) (@Eq.refl ℤ (Int.ofNat 9999999999999999999999))
                    have q182 := Oom.fuse_neg _ _ _ _ _ _ q181 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q178
                    have q183 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q125 q182)
                    have q184 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.L 4) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q185 := Oom.fuse_cancel _ _ _ _ _ _ q184 q111 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q186 := Oom.fuse_both _ _ _ _ _ _ q185 Oom.dotU (Int.ofNat 10000000000000000000001) (Int.negSucc 9999999999999999999998) (Int.ofNat 2) rfl
                    have q187 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L 4) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q188 := Oom.fuse_both _ _ _ _ _ _ q187 Oom.dotU (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 0) rfl
                    have q189 := Oom.fuse_pos _ _ _ _ _ _ q188 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 4 rfl 2 (@Eq.refl Bool true)))
                    have q190 := Oom.fuse_pos _ _ _ _ _ _ q186 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q189 q183
                    have q191 := Oom.fuse_neg _ _ _ _ _ _ q119 rfl rfl rfl false false q190
                    have q192 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3)
                    have q193 := Oom.fuse_cancel _ _ _ _ _ _ q192 (Oom.L 4) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q194 := Oom.fuse_both _ _ _ _ _ _ q193 Oom.dotU (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 0) rfl
                    have q195 := Oom.fuse_pos _ _ _ _ _ _ q194 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 4 rfl 2 (@Eq.refl Bool true)))
                    let q196 := Oom.dot (Int.negSucc 10000000000000000000000) Oom.dotU (Oom.dot (Int.ofNat 1) q19 Oom.dotZ)
                    have q197 := Oom.FM.Forward.constImp (Oom.Miss false q196) _ q195
                    have q198 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 10000000000000000000000)
                    have q199 := Oom.fuse_cancel _ _ _ _ _ _ q198 q111 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q200 := Oom.fuse_both _ _ _ _ _ _ q199 Oom.dotU (Int.negSucc 0) (Int.negSucc 9999999999999999999998) (Int.negSucc 0) rfl
                    have q201 := Oom.fuse_pos _ _ _ _ _ _ q200 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q183
                    have q202 := Oom.FM.Forward.constImp (Oom.Miss false q196) _ q201
                    have q203 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q115 q191 q197 q202)
                    have q204 := Oom.fuse_left _ _ _ _ _ _ q13 q20 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q205 := Oom.fuse_cancel _ _ _ _ _ _ q204 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q206 := Oom.fuse_both _ _ _ _ _ _ q205 Oom.dotU (Int.ofNat 10000000000000000000002) (Int.negSucc 10000000000000000000000) (Int.ofNat 1) rfl
                    have q207 := Oom.fuse_pos _ _ _ _ _ _ q206 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q109 q203
                    have q208 := Oom.fuse_neg _ _ _ _ _ _ q29 rfl rfl rfl false false q207
                    have q209 := Oom.fuse_cancel _ _ _ _ _ _ q96 q20 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q210 := Oom.fuse_both _ _ _ _ _ _ q209 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q211 := Oom.fuse_pos _ _ _ _ _ _ q210 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q106
                    let q212 := Oom.dot (Int.negSucc 10000000000000000000001) Oom.dotU (Oom.dot (Int.ofNat 1) q10 Oom.dotZ)
                    have q213 := Oom.FM.Forward.constImp (Oom.Miss false q212) _ q211
                    have q214 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 10000000000000000000002)
                    have q215 := Oom.fuse_cancel _ _ _ _ _ _ q214 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q216 := Oom.fuse_both _ _ _ _ _ _ q215 Oom.dotU (Int.negSucc 0) (Int.negSucc 10000000000000000000000) (Int.negSucc 0) rfl
                    have q217 := Oom.fuse_pos _ _ _ _ _ _ q216 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q203
                    have q218 := Oom.FM.Forward.constImp (Oom.Miss false q212) _ q217
                    have q219 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q25 q208 q213 q218)
                    have q220 := Oom.fuse_cancel _ _ _ _ _ _ q214 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q221 := Oom.fuse_both _ _ _ _ _ _ q220 Oom.dotU (Int.ofNat 0) (Int.negSucc 10000000000000000000001) (Int.negSucc 0) rfl
                    have q222 := Oom.fuse_pos _ _ _ _ _ _ q221 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q219
                    have q224 := fun (q1 : Nat.lt q7 1) => Oom.FM.Forward.lift1 (Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q10 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (And.left
                      (Oom.Laws.L_ltRow _ _ q1)) q17 q222
                    exact Nat.le_of_not_gt q224)
  factor_le := by (set_option backward.isDefEq.respectTransparency false in
                   let q2 := g.toBase
                   let q3 := q2.F
                   let q4 := q3.m * q3.h
                   let q5 := q2.h + q4
                   let q6 := 2 * q5
                   let q7 := 4 * radixD c.M
                   let q8 := q6 * q7
                   let q10 := Oom.L q8
                   let q11 := Oom.L q7
                   let q12 := Oom.L q6
                   have q15 := fun (q9 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q10 (Oom.dot (Int.ofNat 1) q11 (Oom.dot (Int.ofNat 1) q12 Oom.dotZ))))) (q13 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
                     (Oom.dot (Int.negSucc 0) q10 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q8)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q10 _ _ _ (@Oom.Order.step _ _ q12 q11 _ _ rfl) rfl) q9) q13
                   have q16 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                   let q17 := Oom.V c.M
                   have q18 := Oom.fuse_right _ _ _ _ _ _ q16 q17 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                   let q19 := Oom.L q2.P
                   have q20 := Oom.fuse_right _ _ _ _ _ _ q18 q19 (Int.ofNat 2) (Int.negSucc 1) rfl
                   have q21 := Oom.fuse_left _ _ _ _ _ _ q20 q12 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q22 := Oom.fuse_left _ _ _ _ _ _ q21 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q23 := Oom.fuse_cancel _ _ _ _ _ _ q22 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q24 := Oom.fuse_both _ _ _ _ _ _ q23 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) rfl
                   have q25 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                   have q26 := Oom.fuse_cancel _ _ _ _ _ _ q25 q17 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                   have q27 := Oom.fuse_left _ _ _ _ _ _ q26 q19 (Int.negSucc 1) (Int.negSucc 1) rfl
                   have q28 := Oom.fuse_left _ _ _ _ _ _ q27 q12 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 1) rfl
                   let q32 := Oom.L q5
                   have q35 := fun (q31 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q12 (Oom.dot (Int.ofNat 1) q32 (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ))))) (q33 : Oom.Miss false (Oom.dot
                     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q12 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q6)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q12 _ _ _
                     (@Oom.Order.step _ _ _ q32 _ _ rfl) rfl) q31) q33
                   have q36 := Oom.fuse_right _ _ _ _ _ _ q16 q19 (Int.ofNat 2) (Int.negSucc 1) rfl
                   have q37 := Oom.fuse_left _ _ _ _ _ _ q36 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q38 := Oom.fuse_left _ _ _ _ _ _ q37 q32 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q39 := Oom.fuse_cancel _ _ _ _ _ _ q38 q12 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q40 := Oom.fuse_both _ _ _ _ _ _ q39 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) rfl
                   have q41 := Oom.fuse_cancel _ _ _ _ _ _ q25 q19 (Int.negSucc 1) (Int.ofNat 2) rfl
                   have q42 := Oom.fuse_left _ _ _ _ _ _ q41 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q43 := Oom.fuse_cancel _ _ _ _ _ _ q42 q32 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q44 := Oom.fuse_both _ _ _ _ _ _ q43 Oom.dotU (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q45 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q5))
                   have q46 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 9999999999999999999999)
                   have q47 := Oom.fuse_cancel _ _ _ _ _ _ q46 q17 (Int.negSucc 9999) (Int.ofNat 1) rfl
                   have q48 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                   have q51 := fun (q49 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q17 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
                     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q17 _ _ rfl) q49)
                   have q52 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                   have q53 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q52)
                   have q54 := Oom.fuse_cancel _ _ _ _ _ _ q25 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q55 := Oom.fuse_both _ _ _ _ _ _ q54 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                   have q56 := Oom.fuse_pos _ _ _ _ _ _ q55 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q53
                   have q57 := Oom.fuse_left _ _ _ _ _ _ q16 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q58 := Oom.fuse_cancel _ _ _ _ _ _ q57 q17 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q59 := Oom.fuse_both _ _ _ _ _ _ q58 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                   have q60 := Oom.fuse_neg _ _ _ _ _ _ q59 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q56
                   have q61 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q51 q60)
                   have q62 := Oom.fuse_pos _ _ _ _ _ _ q48 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q61
                   let q64 := Oom.L (radixD c.M)
                   have q66 := fun (q63 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q19 (Oom.dot (Int.negSucc 0) q64 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Base.P_radix c.k c.M q2) (@Oom.Order.restore _ _ _ _
                     (@Oom.Order.step _ _ q64 q19 _ _ rfl) q63)
                   have q67 := Oom.fuse_right _ _ _ _ _ _ q16 q17 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                   have q68 := Oom.fuse_left _ _ _ _ _ _ q67 q64 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q69 := Oom.fuse_cancel _ _ _ _ _ _ q68 q19 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q70 := Oom.fuse_both _ _ _ _ _ _ q69 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   let q72 := shield 10000 * c.M
                   let q73 := q72 - 1
                   let q74 := Oom.L (2 ^ q73)
                   have q76 := fun (q71 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q64 (Oom.dot (Int.negSucc 0) q74 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _
                     (@Oom.Order.step _ _ q74 q64 _ _ rfl) q71)
                   let q78 := Oom.V q73
                   let q79 := Oom.V q72
                   have q81 := fun (q77 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q78 (Oom.dot (Int.ofNat 1) (Oom.V 1) (Oom.dot (Int.negSucc 0) q79 Oom.dotZ))))) => Oom.Laws.V_sub_lo _ _ _ rfl
                     (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q78 _ _ _ (@Oom.Order.step _ _ q79 _ _ _ rfl) rfl) q77)
                   have q82 := Oom.fuse_left _ _ _ _ _ _ q67 q79 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q83 := Oom.fuse_left _ _ _ _ _ _ q82 (Oom.V 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q84 := Oom.fuse_cancel _ _ _ _ _ _ q83 q78 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q85 := Oom.fuse_both _ _ _ _ _ _ q84 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q86 := Oom.fuse_left _ _ _ _ _ _ q25 q17 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                   have q87 := Oom.fuse_left _ _ _ _ _ _ q86 q79 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q88 := Oom.fuse_cancel _ _ _ _ _ _ q87 (Oom.V 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q89 := Oom.fuse_both _ _ _ _ _ _ q88 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q90 := Oom.fuse_cancel _ _ _ _ _ _ q25 q17 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                   have q91 := Oom.fuse_cancel _ _ _ _ _ _ q90 q79 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q93 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ q72) _ (shield_eq 10000)
                   have q94 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q79 (Oom.dot (Int.negSucc 9999) q17 Oom.dotZ))) q93
                   have q95 := Oom.fuse_pos _ _ _ _ _ _ q92 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q94
                   have q96 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 1) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (@Eq.refl ℕ 1)))
                   have q97 := Oom.fuse_pos _ _ _ _ _ _ q89 rfl rfl rfl true _ q95 q96
                   have q98 := Oom.fuse_neg _ _ _ _ _ _ q85 rfl rfl rfl false false q97
                   have q99 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q81 q98)
                   have q100 := Oom.fuse_cancel _ _ _ _ _ _ q90 q78 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q101 := Oom.fuse_both _ _ _ _ _ _ q100 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                   have q102 := Oom.fuse_pos _ _ _ _ _ _ q101 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q99
                   have q103 := Oom.fuse_left _ _ _ _ _ _ q67 q78 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q104 := Oom.fuse_cancel _ _ _ _ _ _ q103 q74 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q105 := Oom.fuse_both _ _ _ _ _ _ q104 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q106 := Oom.fuse_neg _ _ _ _ _ _ q105 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q102
                   let q107 := Oom.dot (Int.negSucc 0) q78 Oom.dotZ
                   have q108 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q74 q107))) _ (@Oom.Laws.L_powTwo_lo q73 _ rfl) q106
                   have q109 := Oom.fuse_cancel _ _ _ _ _ _ q90 q74 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q110 := Oom.fuse_both _ _ _ _ _ _ q109 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                   have q111 := Oom.fuse_pos _ _ _ _ _ _ q110 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q108)
                   have q112 := Oom.fuse_left _ _ _ _ _ _ q67 q74 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q113 := Oom.fuse_cancel _ _ _ _ _ _ q112 q64 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q114 := Oom.fuse_both _ _ _ _ _ _ q113 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q115 := Oom.fuse_neg _ _ _ _ _ _ q114 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q111
                   have q116 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q76 q115)
                   have q117 := Oom.fuse_cancel _ _ _ _ _ _ q90 q64 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q118 := Oom.fuse_both _ _ _ _ _ _ q117 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                   have q119 := Oom.fuse_pos _ _ _ _ _ _ q118 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q116
                   have q120 := Oom.fuse_neg _ _ _ _ _ _ q70 rfl rfl rfl false false q119
                   have q121 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q66 q120)
                   have q122 := Oom.fuse_right _ _ _ _ _ _ q25 q17 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                   have q123 := Oom.fuse_cancel _ _ _ _ _ _ q122 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q124 := Oom.fuse_both _ _ _ _ _ _ q123 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q125 := Oom.fuse_pos _ _ _ _ _ _ q124 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q62 q121
                   have q126 := Oom.fuse_both _ _ _ _ _ _ q25 q19 (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                   let q127 := Oom.L q2.h
                   have q128 := Oom.fuse_cancel _ _ _ _ _ _ q126 q127 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q129 := Oom.fuse_both _ _ _ _ _ _ q128 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q130 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q127 (Oom.dot (Int.ofNat 1) q19 Oom.dotZ))) (Oom.Laws.L_leRow _ _ (@Base.P_h c.k c.M q2))
                   have q131 := Oom.fuse_pos _ _ _ _ _ _ q129 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q125 q130
                   have q132 := Oom.fuse_left _ _ _ _ _ _ q36 q127 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q133 := Oom.fuse_cancel _ _ _ _ _ _ q132 q32 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q134 := Oom.fuse_both _ _ _ _ _ _ q133 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q135 := Oom.fuse_neg _ _ _ _ _ _ q134 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q131
                   let q137 := Oom.L q4
                   let q138 := Oom.L q3.h
                   let q139 := Oom.L q3.m
                   have q142 := fun (q136 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q137 (Oom.dot (Int.ofNat 1) q138 (Oom.dot (Int.ofNat 1) q139 Oom.dotZ))))) (q140 : Oom.Miss false (Oom.dot
                     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q137 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q4)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q137 _ _ _
                     (@Oom.Order.step _ _ q139 q138 _ _ rfl) rfl) q136) q140
                   have q143 := Oom.fuse_left _ _ _ _ _ _ q36 q139 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q144 := Oom.fuse_left _ _ _ _ _ _ q143 q138 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q145 := Oom.fuse_cancel _ _ _ _ _ _ q144 q137 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q146 := Oom.fuse_both _ _ _ _ _ _ q145 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q147 := Oom.fuse_cancel _ _ _ _ _ _ q25 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q148 := Oom.fuse_cancel _ _ _ _ _ _ q147 q139 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q149 := Oom.fuse_both _ _ _ _ _ _ q148 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q150 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q139 (Oom.dot (Int.ofNat 1) q19 Oom.dotZ))) (Oom.Laws.L_leRow _ _ (@Base.P_m c.k c.M q2))
                   have q151 := Oom.fuse_pos _ _ _ _ _ _ q149 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q150
                   have q152 := Oom.fuse_right _ _ _ _ _ _ q16 q19 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q153 := Oom.fuse_left _ _ _ _ _ _ q152 q127 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q154 := Oom.fuse_cancel _ _ _ _ _ _ q153 q138 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q155 := Oom.fuse_both _ _ _ _ _ _ q154 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q156 := Oom.fuse_neg _ _ _ _ _ _ q155 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q147 q127 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
                     (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero q130)
                   have q157 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q138 (Oom.dot (Int.ofNat 1) q127 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (@Base.h_le c.k c.M q2)) q156
                   have q158 := Oom.fuse_left _ _ _ _ _ _ q126 q139 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q159 := Oom.fuse_cancel _ _ _ _ _ _ q158 q138 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q160 := Oom.fuse_both _ _ _ _ _ _ q159 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q161 := Oom.fuse_pos _ _ _ _ _ _ q160 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q151 (Oom.FM.Forward.toHolds _ _ q157)
                   have q162 := Oom.fuse_neg _ _ _ _ _ _ q146 rfl rfl rfl false false q161
                   have q163 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1)
                   have q164 := Oom.fuse_right _ _ _ _ _ _ q163 q17 (Int.negSucc 9999) (Int.negSucc 19999) rfl
                   have q165 := Oom.fuse_cancel _ _ _ _ _ _ q164 q19 (Int.negSucc 1) (Int.ofNat 1) rfl
                   have q166 := Oom.fuse_both _ _ _ _ _ _ q165 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q167 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20000) (Int.ofNat 19999999999999999999999)
                   have q168 := Oom.fuse_cancel _ _ _ _ _ _ q167 q17 (Int.negSucc 19999) (Int.ofNat 1) rfl
                   have q169 := Oom.fuse_both _ _ _ _ _ _ q168 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                   have q170 := Oom.fuse_pos _ _ _ _ _ _ q169 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q61
                   have q171 := Oom.fuse_pos _ _ _ _ _ _ q166 rfl rfl rfl true _ q170 q121
                   have q172 := Oom.fuse_cancel _ _ _ _ _ _ q36 q137 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q173 := Oom.fuse_both _ _ _ _ _ _ q172 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                   have q174 := Oom.fuse_neg _ _ _ _ _ _ q173 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q171
                   have q175 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q142 q162 q174)
                   have q176 := Oom.fuse_cancel _ _ _ _ _ _ q41 q137 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q177 := Oom.fuse_both _ _ _ _ _ _ q176 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q178 := Oom.fuse_pos _ _ _ _ _ _ q177 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q175
                   have q179 := Oom.fuse_left _ _ _ _ _ _ q36 q137 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q180 := Oom.fuse_cancel _ _ _ _ _ _ q179 q32 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q181 := Oom.fuse_both _ _ _ _ _ _ q180 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q182 := Oom.fuse_neg _ _ _ _ _ _ q181 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q178
                   have q183 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q32 (Oom.dot (Int.ofNat 1) q127 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                     (Int.negSucc 0) q32 (Oom.dot (Int.ofNat 1) q137 Oom.dotZ)))) _ q45 q135 q182
                   have q184 := Oom.fuse_pos _ _ _ _ _ _ q44 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q25 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
                     (Int.ofNat 0))) rfl rfl rfl _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1 rfl))) (Oom.FM.Forward.toHolds _ _ q183)
                   have q185 := Oom.fuse_neg _ _ _ _ _ _ q40 rfl rfl rfl false false q184
                   have q186 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20000) (Int.ofNat 20000000000000000000001)
                   have q187 := Oom.fuse_cancel _ _ _ _ _ _ q186 q17 (Int.negSucc 19999) (Int.ofNat 1) rfl
                   have q188 := Oom.fuse_both _ _ _ _ _ _ q187 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                   have q189 := Oom.fuse_pos _ _ _ _ _ _ q188 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q61
                   have q190 := Oom.fuse_both _ _ _ _ _ _ q165 Oom.dotU (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q191 := Oom.fuse_pos _ _ _ _ _ _ q190 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q189 q121
                   have q192 := Oom.fuse_cancel _ _ _ _ _ _ q36 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q193 := Oom.fuse_both _ _ _ _ _ _ q192 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 2) rfl
                   have q194 := Oom.fuse_neg _ _ _ _ _ _ q193 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q191
                   have q195 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q35 q185 q194)
                   have q196 := Oom.fuse_cancel _ _ _ _ _ _ q41 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q197 := Oom.fuse_both _ _ _ _ _ _ q196 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                   have q198 := Oom.fuse_pos _ _ _ _ _ _ q197 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q195
                   have q199 := And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q7))
                   have q200 := Oom.fuse_left _ _ _ _ _ _ q18 q64 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q201 := Oom.fuse_left _ _ _ _ _ _ q200 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q202 := Oom.fuse_cancel _ _ _ _ _ _ q201 q11 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q203 := Oom.fuse_both _ _ _ _ _ _ q202 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q204 := Oom.fuse_left _ _ _ _ _ _ q25 q17 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                   have q205 := Oom.fuse_left _ _ _ _ _ _ q204 q64 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q206 := Oom.fuse_cancel _ _ _ _ _ _ q205 (Oom.L 4) (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q207 := Oom.fuse_both _ _ _ _ _ _ q206 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                   have q211 := fun (q208 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q78 (Oom.dot (Int.negSucc 0) (Oom.V 1) (Oom.dot (Int.ofNat 1) q79 Oom.dotZ))))) (q209 : Oom.Miss false (Oom.dot
                     (Int.ofNat 0) Oom.dotU q107)) => Oom.Laws.V_sub_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q78 _ _ _ (@Oom.Order.step _ _ q79 _ _ _ rfl) rfl) q208) q209
                   have q212 := Oom.fuse_left _ _ _ _ _ _ q18 q79 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q213 := Oom.fuse_left _ _ _ _ _ _ q212 (Oom.V 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q214 := Oom.fuse_cancel _ _ _ _ _ _ q213 q78 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q215 := Oom.fuse_both _ _ _ _ _ _ q214 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                   have q216 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V 1) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (@Eq.refl ℕ 1)))
                   have q217 := Oom.fuse_left _ _ _ _ _ _ q204 q79 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q218 := Oom.fuse_cancel _ _ _ _ _ _ q217 (Oom.V 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q219 := Oom.fuse_both _ _ _ _ _ _ q218 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q220 := Oom.fuse_cancel _ _ _ _ _ _ q26 q79 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q221 := Oom.fuse_both _ _ _ _ _ _ q220 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q222 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ q72) _ (shield_eq 10000)
                   have q223 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q79 (Oom.dot (Int.ofNat 10000) q17 Oom.dotZ))) q222
                   have q224 := Oom.fuse_pos _ _ _ _ _ _ q221 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q223
                   have q225 := Oom.fuse_pos _ _ _ _ _ _ q219 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q224 q216
                   have q226 := Oom.fuse_neg _ _ _ _ _ _ q215 rfl rfl rfl false false q225
                   have q227 := Oom.FM.Forward.lift2 _ _ _ q211 q226 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ q107 _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q18 q78 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1)))
                     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q62)
                   have q228 := Oom.fuse_cancel _ _ _ _ _ _ q26 q78 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q229 := Oom.fuse_both _ _ _ _ _ _ q228 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                   have q230 := Oom.fuse_pos _ _ _ _ _ _ q229 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q227)
                   have q231 := Oom.fuse_left _ _ _ _ _ _ q18 q78 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q232 := Oom.fuse_cancel _ _ _ _ _ _ q231 q74 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q233 := Oom.fuse_both _ _ _ _ _ _ q232 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                   have q234 := Oom.fuse_neg _ _ _ _ _ _ q233 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q230
                   have q235 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q74 (Oom.dot (Int.ofNat 1) q78 Oom.dotZ)))) _ (@Oom.Laws.L_powTwo_up q73 _ rfl) q234
                   have q236 := Oom.fuse_cancel _ _ _ _ _ _ q26 q74 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q237 := Oom.fuse_both _ _ _ _ _ _ q236 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                   have q238 := Oom.fuse_pos _ _ _ _ _ _ q237 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q235)
                   have q239 := Oom.fuse_left _ _ _ _ _ _ q18 q74 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q240 := Oom.fuse_cancel _ _ _ _ _ _ q239 q64 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q241 := Oom.fuse_both _ _ _ _ _ _ q240 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                   have q242 := Oom.fuse_neg _ _ _ _ _ _ q241 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q238
                   have q243 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q64 (Oom.dot (Int.ofNat 1) q74 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q242
                   have q244 := Oom.fuse_cancel _ _ _ _ _ _ q26 q64 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q245 := Oom.fuse_both _ _ _ _ _ _ q244 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                   have q246 := Oom.fuse_pos _ _ _ _ _ _ q245 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q243)
                   have q247 := Oom.fuse_pos _ _ _ _ _ _ q207 rfl rfl rfl true _ q246 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 4 rfl 2 (@Eq.refl Bool true)))
                   have q248 := Oom.fuse_neg _ _ _ _ _ _ q203 rfl rfl rfl false false q247
                   have q249 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                   have q250 := Oom.fuse_right _ _ _ _ _ _ q249 q17 (Int.ofNat 10000) (Int.negSucc 4999) rfl
                   have q251 := Oom.fuse_cancel _ _ _ _ _ _ q250 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q252 := Oom.fuse_both _ _ _ _ _ _ q251 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q253 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 5000) (Int.ofNat 5000000000000000000001)
                   have q254 := Oom.fuse_cancel _ _ _ _ _ _ q253 q17 (Int.negSucc 4999) (Int.ofNat 1) rfl
                   have q255 := Oom.fuse_both _ _ _ _ _ _ q254 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                   have q256 := Oom.fuse_pos _ _ _ _ _ _ q255 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q61
                   have q257 := Oom.fuse_neg _ _ _ _ _ _ q252 rfl rfl rfl false false q256
                   have q258 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q11 (Oom.dot (Int.ofNat 1) (Oom.L 4) (Oom.dot (Int.ofNat 1) q64 Oom.dotZ))))) (Oom.Miss false (Oom.dot
                     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q11 Oom.dotZ))) _ q199 q248 q257
                   have q259 := Oom.fuse_pos _ _ _ _ _ _ q30 rfl rfl rfl true _ q198 (Oom.FM.Forward.toHolds _ _ q258)
                   have q260 := Oom.fuse_neg _ _ _ _ _ _ q24 rfl rfl rfl false false q259
                   have q261 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 15000) (Int.ofNat 15000000000000000000001)
                   have q262 := Oom.fuse_cancel _ _ _ _ _ _ q261 q17 (Int.negSucc 14999) (Int.ofNat 1) rfl
                   have q263 := Oom.fuse_both _ _ _ _ _ _ q262 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                   have q264 := Oom.fuse_pos _ _ _ _ _ _ q263 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q61
                   have q265 := Oom.fuse_both _ _ _ _ _ _ q25 q17 (Int.negSucc 4999) (Int.negSucc 9999) (Int.negSucc 14999) rfl
                   have q266 := Oom.fuse_cancel _ _ _ _ _ _ q265 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q267 := Oom.fuse_both _ _ _ _ _ _ q266 Oom.dotU (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q268 := Oom.fuse_pos _ _ _ _ _ _ q267 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q264 q121
                   have q269 := Oom.fuse_right _ _ _ _ _ _ q250 q19 (Int.ofNat 2) (Int.negSucc 0) rfl
                   have q270 := Oom.fuse_cancel _ _ _ _ _ _ q269 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q271 := Oom.fuse_both _ _ _ _ _ _ q270 Oom.dotU (Int.negSucc 0) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 3))
                   have q272 := Oom.fuse_neg _ _ _ _ _ _ q271 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q268
                   have q273 := Oom.fuse_left _ _ _ _ _ _ q86 q19 (Int.ofNat 2) (Int.ofNat 2) rfl
                   have q274 := Oom.fuse_right _ _ _ _ _ _ q273 (Oom.L c.r0) (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q275 := Oom.fuse_cancel _ _ _ _ _ _ q274 q10 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q276 := Oom.fuse_both _ _ _ _ _ _ q275 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                   have q277 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 98) (Int.ofNat 1)
                   have q278 := Oom.fuse_both _ _ _ _ _ _ q277 q17 (Int.ofNat 10000) (Int.negSucc 9999) (Int.negSucc 969999) rfl
                   have q279 := Oom.fuse_cancel _ _ _ _ _ _ q278 q19 (Int.negSucc 97) (Int.ofNat 1) rfl
                   have q280 := Oom.fuse_both _ _ _ _ _ _ q279 Oom.dotU (Int.ofNat 3) (Int.ofNat 1) (Int.ofNat 101) rfl
                   have q281 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 970000) (Int.ofNat 969999999999999999999899)
                   have q282 := Oom.fuse_cancel _ _ _ _ _ _ q281 q17 (Int.negSucc 969999) (Int.ofNat 1) rfl
                   have q283 := Oom.fuse_both _ _ _ _ _ _ q282 Oom.dotU (Int.ofNat 101) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                   have q284 := Oom.fuse_pos _ _ _ _ _ _ q283 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q61
                   have q285 := Oom.fuse_pos _ _ _ _ _ _ q280 rfl rfl rfl true _ q284 q121
                   let q287 := Oom.L (q2.P ^ shield 100)
                   have q289 := fun (q286 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.r0) (Oom.dot (Int.negSucc 0) q287 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@P_small c g) (@Oom.Order.restore _ _ _ _
                     (@Oom.Order.step _ _ q287 _ _ _ rfl) q286)
                   have q290 := Oom.fuse_right _ _ _ _ _ _ q16 q19 (Int.negSucc 99) (Int.ofNat 100) rfl
                   have q291 := Oom.fuse_left _ _ _ _ _ _ q290 q287 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q292 := Oom.fuse_cancel _ _ _ _ _ _ q291 (Oom.L c.r0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q293 := Oom.fuse_both _ _ _ _ _ _ q292 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q294 := Oom.fuse_cancel _ _ _ _ _ _ q25 q19 (Int.ofNat 100) (Int.negSucc 99) rfl
                   have q295 := Oom.fuse_cancel _ _ _ _ _ _ q294 q287 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q296 := Oom.fuse_both _ _ _ _ _ _ q295 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q297 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q287 (Oom.dot (Int.negSucc 99) q19 Oom.dotZ))) (@Oom.Laws.L_powRow_lo _ _ _ rfl 100 (@shield_eq _) (@Eq.refl Bool true))
                   have q298 := Oom.fuse_pos _ _ _ _ _ _ q296 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q297
                   have q299 := Oom.fuse_neg _ _ _ _ _ _ q293 rfl rfl rfl false false q298
                   have q300 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q289 q299)
                   have q301 := Oom.fuse_both _ _ _ _ _ _ q86 q19 (Int.ofNat 2) (Int.negSucc 99) (Int.negSucc 97) rfl
                   have q302 := Oom.fuse_cancel _ _ _ _ _ _ q301 (Oom.L c.r0) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q303 := Oom.fuse_both _ _ _ _ _ _ q302 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                   have q304 := Oom.fuse_pos _ _ _ _ _ _ q303 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q285 q300
                   have q309 := fun (q1 : Nat.lt c.r0 q8) => have q307 := (fun (q305 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q10 (Oom.dot (Int.negSucc 0) (Oom.L c.r0) Oom.dotZ)))) => And.left
                     (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q10 _ _ rfl) q305) :); have q308 := (Oom.fuse_pos _ _ _ _ _ _ q276 rfl rfl rfl false _ q304 (Oom.FM.Forward.toHolds _ _ q307) :);
                     (Oom.FM.Forward.lift2 _ _ _ q15 q260 q272 q308 :)
                   exact Nat.le_of_not_gt q309)
  bits := 3 + g.d + (⌜10000⌝ * c.M - 1)
  binary := by
    rw [g.binary, pow_add, pow_add]
    unfold radixD
    ring

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Data
