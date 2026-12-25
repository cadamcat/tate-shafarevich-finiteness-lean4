-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Primitives
public import OAI.NumberTheory.RankCircuits.Rich.Tokens
public import OAI.NumberTheory.EllipticRank.Oracle.Ops

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA


variable {G : Scale} {I J : Obj} {f g : I → G.R}

theorem Penalty.pull (h : Penalty f) (u : J → I)
    (hu : IsInternal u) :
    Penalty (fun j => f (u j)) :=
  Reward.pull h u hu

theorem TwoWay.pull (h : TwoWay f) (u : J → I)
    (hu : IsInternal u) :
    TwoWay (fun j => f (u j)) :=
  ⟨h.1.pull u hu,h.2.pull u hu⟩

theorem Penalty.legal (h : Penalty f) : Legal f := by
  let m := fun i => -f i
  have : Legal m := Reward.legal h
  have : Legal (fun i => - m i) := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Scale.legal_neg J) (Plot.app (this J) ‹Plot x›)
  simpa only [m,neg_neg] using this

theorem TwoWay.legal (h : TwoWay f) : Legal f :=
  h.1.legal

theorem Penalty.congr (h : Penalty f) (e : ∀ i, f i = g i) : Penalty g :=
  funext e ▸ h

theorem TwoWay.congr (h : TwoWay f) (e : ∀ i, f i = g i) : TwoWay g :=
  funext e ▸ h

theorem TwoWay.reward (h : TwoWay f) : Reward f := h.1

theorem TwoWay.penalty (h : TwoWay f) : Penalty f := h.2

theorem Global.penalty (h : Global f) : Penalty f := h.neg.reward

theorem Global.twoWay (h : Global f) : TwoWay f := ⟨h.reward,h.penalty⟩

theorem TwoWay.mk (h : Reward f) (k : Penalty f) : TwoWay f := ⟨h,k⟩

/-- Petit implies global by factoring along a small projection. -/
theorem Petit.global (h : Petit f) : Global f := by
  obtain ⟨_,r,x,l,rfl⟩ := h.factor
  exact l.global.pull (hu := by (set_option backward.isDefEq.respectTransparency false in
                      rename_i qi1
                      have q46 := fun (q1 : ShelfModel.Stage) => have q44 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2
                        (@Transfer.Prog.models_empty q1) q3 :); have q42 := (fun (q4 : ShelfModel.Sample → Type 3) (q5 : Rep q1 qi1.obj q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                        (Type 3)) _ qi1.obj _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q40 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → q4 (q9.run i))
                        (q11 : Rep q9.stage r q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :);
                        have q13 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ qi1.obj _ (fun i => q4 (q9.run i)) q12 (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
                        ρ.1.2 → ρ.2) _ _ q13 :); have q34 := (fun (q15 : Obj.El (Arr I qi1.obj)) (q16 : Reidx q9.stage) (q17 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run i)) → q4 (q9.run (q16.run i))) (q18 : Rep q16.stage q15 q17) =>
                        have q32 := (fun (q19 : Obj.El I) (q20 : Reidx q16.stage) (q21 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run (q20.run i)))) (q22 : Rep q20.stage q19 q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ =>
                        Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q9.run (q16.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q20) :);
                        have q24 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ qi1.obj _ (fun i => q4 (q9.run (q16.run (q20.run i)))) q23 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q16) q20) :);
                        have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I qi1.obj) _ r _ (fun i => q10 (q16.run (q20.run i))) q24 (Rep.reidx (Rep.reidx q11 q16) q20) :); have q26 := (Transfer.Prog.models_push _
                        (fun ρ => ρ.1.1.2) I _ q19 _ q21 q25 q22 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qi1.obj r q19) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
                        (Arr I qi1.obj) _ q15 _ (fun i => q17 (q20.run i)) q24 (@Rep.reidx _ _ _ q15 q17 q18 q20) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q19 _ q21 q28 q22 :);
                        have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qi1.obj q15 q19) _ q29 :); (Transfer.tr_eq _ _ (ieval r q19) (ieval q15 q19) _ _ q27 q30 :) :); (Transfer.tr_all _ _ (fun i => ieval r i = ieval q15 i)
                        (fun i i_1 => q10 (q16.run i) i_1 = q17 i i_1) (Rep.reidx (Rep.reidx q3 q9) q16) q32 :) :); have q35 := (@Transfer.tr_ex q9.stage (Arr I qi1.obj) (fun i => q2 (q9.run i) → q4 (q9.run i)) (fun g =>
                        ∀ (i : Obj.El I), ieval r i = ieval g i) (fun i g => ∀ (i_1 : q2 (q9.run i)), q10 i i_1 = g i_1) q14 q34 :); have q38 := (fun (q36 : ShelfModel.Sample) => @AutoInt.solve (q2 (q9.run q36)) (q4 (q9.run q36))
                        (q10 q36) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q35 q38) :) :); (Transfer.discharge _ _ (Arr I qi1.obj) _ _ q8 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4)
                        (Type 3)) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q44 :)
                      exact AutoInt.of_spec (Transfer.doneClose _ _ q46))) r


theorem TwoWay.const (x : G.R) : TwoWay (fun _ : I => x) :=
  (Global.const _).twoWay


theorem Reward.penalty_neg (h : Reward f) : Penalty (fun i => -f i) := by
  simpa only [Penalty,neg_neg]

theorem Penalty.reward_neg (h : Penalty f) : Reward (fun i => -f i) := h

theorem TwoWay.neg (h : TwoWay f) : TwoWay (fun i => -f i) :=
  ⟨h.2.reward_neg,h.1.penalty_neg⟩

theorem Penalty.add (h : Penalty f) (k : Penalty g) : Penalty (fun i => f i + g i) := by
  simp only [Penalty,neg_add]
  exact Reward.add h k

theorem TwoWay.add (h : TwoWay f) (k : TwoWay g) : TwoWay (fun i => f i + g i) :=
  ⟨h.1.add k.1,h.2.add k.2⟩

theorem Reward.sub_penalty (h : Reward f) (k : Penalty g) :
    Reward (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg] using h.add k.reward_neg

theorem Penalty.sub_reward (h : Penalty f) (k : Reward g) :
    Penalty (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg] using h.add k.penalty_neg

theorem TwoWay.sub (h : TwoWay f) (k : TwoWay g) : TwoWay (fun i => f i - g i) :=
  ⟨h.1.sub_penalty k.2,h.2.sub_reward k.1⟩

theorem Penalty.min (h : Penalty f) (k : Penalty g) :
    Penalty (fun i => min (f i) (g i)) := by
  simpa only [Penalty, neg_inf] using Reward.max h k

theorem TwoWay.reward_abs (h : TwoWay f) : Reward (fun i => |f i|) :=
  h.1.max h.2.reward_neg

theorem Penalty.mul_left (h : Penalty f) (k : Global g) (nn : ∀ i, 0 ≤ g i) :
    Penalty (fun i => g i * f i) := by
  simpa only [Penalty,mul_neg] using h.reward_neg.mul_left k nn

theorem Penalty.mul_right (h : Penalty f) (k : Global g) (nn : ∀ i, 0 ≤ g i) :
    Penalty (fun i => f i * g i) :=
  (h.mul_left k nn).congr fun _ => mul_comm ..

/-- Multiply by a global: write it as a difference of two
nonnegative globals. -/
theorem TwoWay.mul_left (h : TwoWay f) (k : Global g) : TwoWay (fun i => g i * f i) := by
  let a i := max (g i) 0
  have ha : Global a := k.max (.const _)
  have n : ∀ i, 0 ≤ a i := fun _ => le_max_right ..
  have m : ∀ i, 0 ≤ a i - g i := fun _ => sub_nonneg.mpr (le_max_left ..)
  have b : TwoWay (fun i => a i * f i) :=
    ⟨h.1.mul_left ha n,h.2.mul_left ha n⟩
  have c : TwoWay (fun i => (a i - g i)* f i) :=
    ⟨h.1.mul_left (ha.sub k) m,h.2.mul_left (ha.sub k) m⟩
  exact (b.sub c).congr fun i => by rw [← sub_mul, sub_sub_cancel]

theorem TwoWay.mul_right (h : TwoWay f) (k : Global g) : TwoWay (fun i => f i * g i) :=
  (h.mul_left k).congr fun _ => mul_comm ..

/-! Prefer multiplication by a coefficient on the left; check sign
conditions first where present. -/

namespace RichRules

theorem mul_reward_left (n : ∀ i, 0 ≤ g i) (k : Global g)
    (h : Reward f) : Reward (fun i => g i * f i) :=
  h.mul_left k n

theorem mul_reward_right (n : ∀ i, 0 ≤ g i) (k : Global g)
    (h : Reward f) : Reward (fun i => f i * g i) :=
  h.mul_right k n

theorem div_reward (n : ∀ i, 0 ≤ g i)
    (k : Global (fun i => (g i)⁻¹))
    (h : Reward f) : Reward (fun i => f i / g i) := by
  simpa only [div_eq_mul_inv] using h.mul_right k (fun i => inv_nonneg.mpr (n i))

theorem mul_penalty_left (n : ∀ i, 0 ≤ g i) (k : Global g)
    (h : Penalty f) : Penalty (fun i => g i * f i) :=
  h.mul_left k n

theorem mul_penalty_right (n : ∀ i, 0 ≤ g i) (k : Global g)
    (h : Penalty f) : Penalty (fun i => f i * g i) :=
  h.mul_right k n

theorem div_penalty (n : ∀ i, 0 ≤ g i)
    (k : Global (fun i => (g i)⁻¹))
    (h : Penalty f) : Penalty (fun i => f i / g i) := by
  simpa only [div_eq_mul_inv] using h.mul_right k (fun i => inv_nonneg.mpr (n i))

theorem mul_twoway_left (k : Global g)
    (h : TwoWay f) : TwoWay (fun i => g i * f i) :=
  h.mul_left k

theorem mul_twoway_right (k : Global g)
    (h : TwoWay f) : TwoWay (fun i => f i * g i) :=
  h.mul_right k

theorem div_twoway (k : Global (fun i => (g i)⁻¹))
    (h : TwoWay f) : TwoWay (fun i => f i / g i) := by
  simpa only [div_eq_mul_inv] using h.mul_right k

theorem mul_reward_left_nonpos (n : ∀ i, g i ≤ 0) (k : Global g)
    (h : Penalty f) : Reward (fun i => g i * f i) := by
  simpa only [neg_mul_neg] using h.reward_neg.mul_left k.neg (fun i => neg_nonneg.mpr (n i))

theorem mul_reward_right_nonpos (n : ∀ i, g i ≤ 0) (k : Global g)
    (h : Penalty f) : Reward (fun i => f i * g i) := by
  simpa only [neg_mul_neg] using h.reward_neg.mul_right k.neg (fun i => neg_nonneg.mpr (n i))

theorem mul_penalty_left_nonpos (n : ∀ i, g i ≤ 0) (k : Global g)
    (h : Reward f) : Penalty (fun i => g i * f i) := by
  simpa only [neg_mul_neg] using h.penalty_neg.mul_left k.neg (fun i => neg_nonneg.mpr (n i))

theorem mul_penalty_right_nonpos (n : ∀ i, g i ≤ 0) (k : Global g)
    (h : Reward f) : Penalty (fun i => f i * g i) := by
  simpa only [neg_mul_neg] using h.penalty_neg.mul_right k.neg (fun i => neg_nonneg.mpr (n i))

theorem div_reward_nonpos (n : ∀ i, g i ≤ 0)
    (k : Global (fun i => (g i)⁻¹))
    (h : Penalty f) : Reward (fun i => f i / g i) := by
  simp only [div_eq_mul_inv]
  exact mul_reward_right_nonpos (fun i => inv_nonpos.mpr (n i)) k h

theorem div_penalty_nonpos (n : ∀ i, g i ≤ 0)
    (k : Global (fun i => (g i)⁻¹))
    (h : Reward f) : Penalty (fun i => f i / g i) := by
  simp only [div_eq_mul_inv]
  exact mul_penalty_right_nonpos (fun i => inv_nonpos.mpr (n i)) k h
