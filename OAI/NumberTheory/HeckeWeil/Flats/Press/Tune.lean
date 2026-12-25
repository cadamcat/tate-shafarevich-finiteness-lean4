-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Protocol

/-! Parameter ordering: fix stamp inflation rates before geometric strategy, strategy bounds
before M, and stamp precision and tax before dS. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit

namespace Tune

/-- Low cut parameter for stamps. -/
def low (r : ℕ) := r ^ ⌜10000⌝

/-- High cut parameter for stamps. -/
def high (r : ℕ) := r ^ ⌜30000⌝

variable {rates : Market → ℕ} {k : ℕ} {D D' : Alphabet} {a b : Weight} {r : ℝ}
  {m : Move k D D'}

/-- Structural complexity of one move. -/
def size (s : Sound rates a b r m) : ℕ :=
  let g := m.shape
  max (max (max (Nat.card g.S.ty) (Nat.card g.A.ty)) (max (Nat.card g.R.ty) (Nat.card g.L.ty)))
    (max (max (Nat.card g.C.ty) (Nat.card g.T.ty)) (max (rates g.market)
      (max s.bound.choose (max (Nat.card D'.ty)
        (max (Nat.card m.stencil.H.ty) (peak fun i => (m.stencil.path i).length))))))

variable (s : Strategy rates)

/-- Extract a uniform bound. -/
def complexity : ℕ :=
  max (peak fun i => size (s.sound i))
    (max (max (Nat.card (s.D 0).ty) (s.last + 1))
      (max (max ⌈(s.weight 0).a⌉₊ ⌈(s.weight 0).b⌉₊) (max ⌜1000000⌝ (2 ^ s.k))))

/-- Stamps with tax in allowed bound. -/
def Fits (D D' : Alphabet) (rates : Market → ℕ) (r p : ℕ) (m : Move k D D') : Prop :=
  ∃ tax ≤ p, Stamp.Offers m.shape.market.listing (Demand k D) (rates m.shape.market)
    (low r) (high r) tax

/-- Parameters for an entire run. -/
structure Tuned (c : Scale) (τ : ℕ) : Prop where
  bounded : complexity s ≤ τ
  huge : τ ^ 8 ≤ c.M
  fits i : Fits _ _ rates c.r c.p (s.move i)

/-- Tuned strategy available at this scale. -/
def Armed (c : Scale) : Prop :=
  ∃ rates, ∃ s : Strategy rates, ∃ τ, Tuned s c τ

open Filter in
/-- Setting parameters in order under flat failure. -/
theorem armed [Technique] [Stamp.API] (k : ℕ) (fail : ¬ Euc.Flat (k + 1)) :
    Scale.Large k Armed := by
  let r := fun m : Market => (Stamp.API.stamps m.listing).choose
  obtain ⟨s⟩ := Technique.exists_strategy (by omega) fail r
  unfold Scale.Large
  filter_upwards [eventually_ge_atTop (complexity s ^ 8)] with M hM
  refine Eventually.of_forall fun _ => Eventually.of_forall fun R => ?_
  have h (i) : ∃ tax, Stamp.Offers (s.move i).shape.market.listing (Demand s.k (s.D i))
      (r (s.move i).shape.market) (low (2 ^ R)) (high (2 ^ R)) tax := by
    obtain ⟨B, _, q⟩ := (Stamp.API.stamps (s.move i).shape.market.listing).choose_spec.2
      (Demand s.k (s.D i)) (low (2 ^ R)) (high (2 ^ R)) (by (set_option backward.isDefEq.respectTransparency false in
                                                             let q2 := 2 ^ R
                                                             have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                             have q4 := Oom.fuse_cancel _ _ _ _ _ _ q3 (Oom.L 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q5 := Oom.fuse_both _ _ _ _ _ _ q4 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                             have q9 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                             have q10 := Oom.fuse_left _ _ _ _ _ _ q9 (Oom.L (low q2)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q11 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q12 := Oom.fuse_both _ _ _ _ _ _ q11 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             let q14 := Oom.L (q2 ^ shield 10000)
                                                             have q16 := fun (q13 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (low q2)) (Oom.dot (Int.negSucc 0) q14 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                               (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q14 _ _ _ rfl) q13)
                                                             have q17 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
                                                             have q18 := Oom.fuse_left _ _ _ _ _ _ q17 (Oom.L q2) (Int.negSucc 9999) (Int.negSucc 0) rfl
                                                             have q19 := Oom.fuse_cancel _ _ _ _ _ _ q18 q14 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q20 := Oom.fuse_both _ _ _ _ _ _ q19 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q21 := Oom.fuse_left _ _ _ _ _ _ q9 (Oom.V R) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q22 := Oom.fuse_cancel _ _ _ _ _ _ q21 (Oom.L q2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q23 := Oom.fuse_both _ _ _ _ _ _ q22 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q24 := Oom.fuse_cancel _ _ _ _ _ _ q3 (Oom.V R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q25 := Oom.fuse_both _ _ _ _ _ _ q24 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q26 := Oom.fuse_pos _ _ _ _ _ _ q25 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.V_floor R))
                                                             have q27 := Oom.fuse_neg _ _ _ _ _ _ q23 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q26
                                                             have q28 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2) (Oom.dot (Int.negSucc 0) (Oom.V R) Oom.dotZ)))) _
                                                               (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q2)) q27
                                                             have q29 := Oom.fuse_cancel _ _ _ _ _ _ q3 (Oom.L q2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q31 := Oom.fuse_pos _ _ _ _ _ _ q30 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q28)
                                                             have q32 := Oom.fuse_neg _ _ _ _ _ _ q20 rfl rfl rfl false false q31
                                                             have q33 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q14 (Oom.dot (Int.negSucc 9999) (Oom.L q2) Oom.dotZ)))) _
                                                               (@Oom.Laws.L_powRow_lo q2 _ _ rfl 10000 (@shield_eq _) rfl) q32
                                                             have q34 := Oom.fuse_cancel _ _ _ _ _ _ q3 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q36 := Oom.fuse_pos _ _ _ _ _ _ q35 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q33)
                                                             have q37 := Oom.fuse_left _ _ _ _ _ _ q9 q14 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q38 := Oom.fuse_cancel _ _ _ _ _ _ q37 (Oom.L (low q2)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q39 := Oom.fuse_both _ _ _ _ _ _ q38 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q40 := Oom.fuse_neg _ _ _ _ _ _ q39 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q36
                                                             have q41 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q16 q40)
                                                             have q42 := Oom.fuse_cancel _ _ _ _ _ _ q3 (Oom.L (low q2)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q43 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q44 := Oom.fuse_pos _ _ _ _ _ _ q43 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q41
                                                             have q45 := Oom.fuse_neg _ _ _ _ _ _ q12 rfl rfl rfl false false q44
                                                             have q48 := fun (q1 : Nat.le (low q2) 0) => have q8 := (fun (q6 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) (Oom.dot (Int.negSucc 0) (Oom.L
                                                               (low q2)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q6) :); have q46 := (Oom.FM.Forward.toHolds _ _
                                                               (Oom.FM.Forward.lift1 _ _ q8 q45) :); have q47 := (Oom.fuse_pos _ _ _ _ _ _ q5 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q46 :);
                                                               (Oom.Laws.L_zeroRow _ rfl q47 :)
                                                             exact Nat.lt_of_not_ge q48)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                               let q2 := 2 ^ R
                                                                                               let q3 := high q2
                                                                                               have q4 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                                               have q5 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.L 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                               have q6 := Oom.fuse_both _ _ _ _ _ _ q5 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                                               have q10 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                                               have q11 := Oom.fuse_left _ _ _ _ _ _ q10 (Oom.L q3) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                               have q12 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                               have q13 := Oom.fuse_both _ _ _ _ _ _ q12 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                               let q15 := Oom.L (q2 ^ shield 30000)
                                                                                               have q17 := fun (q14 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q3) (Oom.dot
                                                                                                 (Int.negSucc 0) q15 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ q3 rfl) (@Oom.Order.restore _ _ _ _
                                                                                                 (@Oom.Order.step _ _ q15 _ _ _ rfl) q14)
                                                                                               have q18 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 30000)
                                                                                               have q19 := Oom.fuse_left _ _ _ _ _ _ q18 (Oom.L q2) (Int.negSucc 29999) (Int.negSucc 0) rfl
                                                                                               have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 q15 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                               have q21 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                               have q22 := Oom.fuse_left _ _ _ _ _ _ q10 (Oom.V R) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                               have q23 := Oom.fuse_cancel _ _ _ _ _ _ q22 (Oom.L q2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                               have q24 := Oom.fuse_both _ _ _ _ _ _ q23 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                               have q25 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.V R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                               have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                               have q27 := Oom.fuse_pos _ _ _ _ _ _ q26 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.V_floor R))
                                                                                               have q28 := Oom.fuse_neg _ _ _ _ _ _ q24 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q27
                                                                                               have q29 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2) (Oom.dot (Int.negSucc 0)
                                                                                                 (Oom.V R) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q2)) q28
                                                                                               have q30 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.L q2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                               have q31 := Oom.fuse_both _ _ _ _ _ _ q30 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                               have q32 := Oom.fuse_pos _ _ _ _ _ _ q31 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                                 (Oom.FM.Forward.toHolds _ _ q29)
                                                                                               have q33 := Oom.fuse_neg _ _ _ _ _ _ q21 rfl rfl rfl false false q32
                                                                                               have q34 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q15 (Oom.dot (Int.negSucc 29999)
                                                                                                 (Oom.L q2) Oom.dotZ)))) _ (@Oom.Laws.L_powRow_lo q2 _ _ rfl 30000 (@shield_eq _) rfl) q33
                                                                                               have q35 := Oom.fuse_cancel _ _ _ _ _ _ q4 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                               have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                               have q37 := Oom.fuse_pos _ _ _ _ _ _ q36 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                                 (Oom.FM.Forward.toHolds _ _ q34)
                                                                                               have q38 := Oom.fuse_left _ _ _ _ _ _ q10 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                               have q39 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.L q3) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                               have q40 := Oom.fuse_both _ _ _ _ _ _ q39 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                               have q41 := Oom.fuse_neg _ _ _ _ _ _ q40 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q37
                                                                                               have q42 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q17 q41)
                                                                                               have q43 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.L q3) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                               have q44 := Oom.fuse_both _ _ _ _ _ _ q43 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                               have q45 := Oom.fuse_pos _ _ _ _ _ _ q44 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q42
                                                                                               have q46 := Oom.fuse_neg _ _ _ _ _ _ q13 rfl rfl rfl false false q45
                                                                                               have q49 := fun (q1 : Nat.le q3 0) => have q9 := (fun (q7 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0)
                                                                                                 (Oom.dot (Int.negSucc 0) (Oom.L q3) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q1 (@Oom.Order.restore _ _ _ _
                                                                                                 (@Oom.Order.step _ _ _ _ _ _ rfl) q7) :); have q47 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q9 q46) :);
                                                                                                 have q48 := (Oom.fuse_pos _ _ _ _ _ _ q6 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q47 :); (Oom.Laws.L_zeroRow _ rfl q48 :)
                                                                                               exact Nat.lt_of_not_ge q49))
    exact ⟨B, q⟩
  choose B q using h
  filter_upwards [eventually_ge_atTop (peak B)] with d hd c _ e _ f g
  refine ⟨r, s, complexity s, le_rfl, e.symm ▸ hM, fun i => ⟨B i, ?_, ?_⟩⟩
  · exact (le_peak B i).trans (hd.trans (by rw [← g]; (set_option backward.isDefEq.respectTransparency false in
                                                       have qq2 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                       have qq3 := Oom.fuse_right _ _ _ _ _ _ qq2 (Oom.V d) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                       have qq4 := Oom.fuse_left _ _ _ _ _ _ qq3 (Oom.L (2 ^ c.dS) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                       have qq5 := Oom.fuse_cancel _ _ _ _ _ _ qq4 (Oom.L c.dS) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                       have qq6 := Oom.fuse_both _ _ _ _ _ _ qq5 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                       have qq7 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 999999999999999999999999999999999999)
                                                       have qq8 := Oom.fuse_both _ _ _ _ _ _ qq7 (Oom.V d) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                       have qq9 := Oom.fuse_cancel _ _ _ _ _ _ qq8 (Oom.L (2 ^ c.dS) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                       have qq10 := Oom.fuse_both _ _ _ _ _ _ qq9 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                       have qq11 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dS :))
                                                       have qq12 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                       have qq13 := Oom.fuse_right _ _ _ _ _ _ qq12 (Oom.V d) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                       have qq14 := Oom.fuse_left _ _ _ _ _ _ qq13 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                       have qq15 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.L (2 ^ c.dS) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                       have qq16 := Oom.fuse_both _ _ _ _ _ _ qq15 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                       have qq17 := Oom.fuse_cancel _ _ _ _ _ _ qq2 (Oom.V d) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                       have qq18 := Oom.fuse_cancel _ _ _ _ _ _ qq17 (Oom.V c.dS) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                       have qq19 := Oom.fuse_both _ _ _ _ _ _ qq18 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                       have qq20 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V c.dS) (Oom.dot (Int.ofNat 1) (Oom.V d) Oom.dotZ))) (Oom.Laws.V_le _ _
                                                         (Oom.eq_le _ _ g))
                                                       have qq21 := Oom.fuse_pos _ _ _ _ _ _ qq19 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq20
                                                       have qq22 := Oom.fuse_neg _ _ _ _ _ _ qq16 rfl rfl rfl false false qq21
                                                       have qq23 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dS)) (Oom.dot (Int.ofNat 1)
                                                         (Oom.V c.dS) Oom.dotZ))) :) _ qq11 qq22
                                                       have qq24 := Oom.fuse_pos _ _ _ _ _ _ qq10 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ qq2 _ _ _ (@Eq.refl ℤ
                                                         (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) rfl rfl rfl _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.V_floor d))) (Oom.FM.Forward.toHolds _ _ qq23)
                                                       have qq28 := Oom.fuse_right _ _ _ _ _ _ qq12 (Oom.V d) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                                       have qq29 := Oom.fuse_left _ _ _ _ _ _ qq28 (Oom.L c.p) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                       have qq30 := Oom.fuse_cancel _ _ _ _ _ _ qq29 (Oom.L c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                       have qq31 := Oom.fuse_both _ _ _ _ _ _ qq30 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                       have qq34 := fun (qq32 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.p) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :)) =>
                                                         Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) qq32)
                                                       have qq35 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                                                       let qq37 := Oom.V (shield 1000000000000000000 * c.S)
                                                       have qq39 := fun (qq36 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dp) (Oom.dot (Int.negSucc 0) qq37 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                         (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ qq37 _ _ _ rfl) qq36)
                                                       have qq40 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                       have qq41 := Oom.fuse_right _ _ _ _ _ _ qq40 (Oom.V d) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                       have qq42 := Oom.fuse_left _ _ _ _ _ _ qq41 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                       have qq43 := Oom.fuse_cancel _ _ _ _ _ _ qq42 qq37 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                       have qq44 := Oom.fuse_both _ _ _ _ _ _ qq43 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                       let qq46 := Oom.V (shield 1000000000000000000 * c.dS)
                                                       have qq48 := fun (qq45 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) qq46 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                         (Scale.S_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ qq46 _ _ _ rfl) qq45)
                                                       have qq49 := Oom.fuse_right _ _ _ _ _ _ qq12 (Oom.V d) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                       have qq50 := Oom.fuse_left _ _ _ _ _ _ qq49 qq46 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                       have qq51 := Oom.fuse_cancel _ _ _ _ _ _ qq50 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                       have qq52 := Oom.fuse_both _ _ _ _ _ _ qq51 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                       have qq53 := Oom.fuse_right _ _ _ _ _ _ qq40 (Oom.V d) (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                                                       have qq54 := Oom.fuse_left _ _ _ _ _ _ qq53 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                       have qq55 := Oom.fuse_cancel _ _ _ _ _ _ qq54 qq46 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                       have qq56 := Oom.fuse_both _ _ _ _ _ _ qq55 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                       have qq59 := fun (qq57 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) (Oom.V d) Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                         (Oom.eq_le _ _ (Oom.eq_bwd _ _ g)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) qq57)
                                                       have qq60 := Oom.fuse_cancel _ _ _ _ _ _ qq2 (Oom.V d) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                       have qq61 := Oom.fuse_cancel _ _ _ _ _ _ qq60 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                       have qq62 := Oom.fuse_both _ _ _ _ _ _ qq61 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                       have qq63 := Oom.fuse_pos _ _ _ _ _ _ qq62 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq59)
                                                       have qq64 := Oom.fuse_neg _ _ _ _ _ _ qq56 rfl rfl rfl false false qq63
                                                       have qq65 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq46 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                                         (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) qq64
                                                       have qq66 := Oom.fuse_cancel _ _ _ _ _ _ qq2 (Oom.V d) (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                       have qq67 := Oom.fuse_cancel _ _ _ _ _ _ qq66 qq46 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                       have qq68 := Oom.fuse_both _ _ _ _ _ _ qq67 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                       have qq69 := Oom.fuse_pos _ _ _ _ _ _ qq68 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq65)
                                                       have qq70 := Oom.fuse_neg _ _ _ _ _ _ qq52 rfl rfl rfl false false qq69
                                                       have qq71 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq48 qq70)
                                                       have qq72 := Oom.fuse_cancel _ _ _ _ _ _ qq66 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                       have qq73 := Oom.fuse_both _ _ _ _ _ _ qq72 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                       have qq74 := Oom.fuse_pos _ _ _ _ _ _ qq73 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq71
                                                       have qq75 := Oom.fuse_neg _ _ _ _ _ _ qq44 rfl rfl rfl false false qq74
                                                       have qq76 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq37 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _
                                                         (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) qq75
                                                       have qq77 := Oom.fuse_cancel _ _ _ _ _ _ qq2 (Oom.V d) (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                       have qq78 := Oom.fuse_cancel _ _ _ _ _ _ qq77 qq37 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                       have qq79 := Oom.fuse_both _ _ _ _ _ _ qq78 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                       have qq80 := Oom.fuse_pos _ _ _ _ _ _ qq79 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq76)
                                                       have qq81 := Oom.fuse_left _ _ _ _ _ _ qq28 qq37 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                       have qq82 := Oom.fuse_cancel _ _ _ _ _ _ qq81 (Oom.V c.dp) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                       have qq83 := Oom.fuse_both _ _ _ _ _ _ qq82 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                       have qq84 := Oom.fuse_neg _ _ _ _ _ _ qq83 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq80
                                                       have qq85 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq39 qq84)
                                                       have qq86 := Oom.fuse_cancel _ _ _ _ _ _ qq77 (Oom.V c.dp) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                       have qq87 := Oom.fuse_both _ _ _ _ _ _ qq86 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                       have qq88 := Oom.fuse_pos _ _ _ _ _ _ qq87 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq85
                                                       have qq89 := Oom.fuse_left _ _ _ _ _ _ qq28 (Oom.V c.dp) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                       have qq90 := Oom.fuse_cancel _ _ _ _ _ _ qq89 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                       have qq91 := Oom.fuse_both _ _ _ _ _ _ qq90 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                       have qq92 := Oom.fuse_neg _ _ _ _ _ _ qq91 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq88
                                                       have qq93 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.negSucc 0)
                                                         (Oom.V c.dp) Oom.dotZ))) :) _ qq35 qq92
                                                       have qq94 := Oom.fuse_cancel _ _ _ _ _ _ qq77 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                       have qq95 := Oom.fuse_both _ _ _ _ _ _ qq94 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                       have qq96 := Oom.fuse_pos _ _ _ _ _ _ qq95 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq93)
                                                       have qq97 := Oom.fuse_left _ _ _ _ _ _ qq28 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                       have qq98 := Oom.fuse_cancel _ _ _ _ _ _ qq97 (Oom.L c.p) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                       have qq99 := Oom.fuse_both _ _ _ _ _ _ qq98 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                       have qq100 := Oom.fuse_neg _ _ _ _ _ _ qq99 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq96
                                                       have qq101 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq34 qq100)
                                                       have qq102 := Oom.fuse_cancel _ _ _ _ _ _ qq77 (Oom.L c.p) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                       have qq103 := Oom.fuse_both _ _ _ _ _ _ qq102 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                       have qq104 := Oom.fuse_pos _ _ _ _ _ _ qq103 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq101
                                                       have qq105 := Oom.fuse_neg _ _ _ _ _ _ qq31 rfl rfl rfl true true qq104
                                                       have qq108 := fun (qq1 : Nat.lt c.p c.dS) => have qq27 := (fun (qq25 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.dS) (Oom.dot (Int.negSucc 0)
                                                         (Oom.L c.p) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ qq1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) qq25) :); have qq106 := (Oom.FM.Forward.toHolds _ _
                                                         (Oom.FM.Forward.lift1 _ _ qq27 qq105) :); have qq107 := (Oom.fuse_pos _ _ _ _ _ _ qq6 rfl rfl rfl false _ qq24 qq106 :); (Oom.Laws.L_leRow _ _ (Scale.dS_upper c) qq107 :)
                                                       exact Nat.le_of_not_gt qq108)))
  · rw [c.r_eq, f]; exact q i

end OAI.NumberTheory.HeckeWeil.Flats.Press.Tune
