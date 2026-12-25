-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.ShaFiniteness.Green.Height

/-!
## Uniform height bounds

We use a filter for qualitative "bounded by constants locally, by
one at almost all finite places." In addition we keep track of
absolute sums when a sharp height estimate is required.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter Real

def Tag {K : Amb} {ι : Type*} (B : Matrix ι ι K) (b : ℝ) : Prop :=
  ∃ f : World → ℝ, WFinite f ∧ (∀ w, 0 ≤ f w) ∧ asum f ≤ b ∧
    ∀ w i j, w.v (B i j) ≤ exp (f w)

/-- Local budget. -/
structure Stamp (E : Geo) where
  w : World
  M : ℝ
  ok : E.slack w ≤ M

variable {E : Geo}

def postage (E : Geo) : Filter (Stamp E) where
  sets := {s | ∃ f : World → ℝ, WFinite f ∧ ∀ x, exp (f x.w) ≤ x.M → x ∈ s}
  univ_sets := ⟨_, .zero, fun _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro s t ⟨f,hf,h⟩ hst
    exact ⟨f,hf,fun x hx => hst (h x hx)⟩
  inter_sets := by
    rintro s t ⟨f,hf,h⟩ ⟨g,hg,k⟩
    refine ⟨_,hf.max hg, fun x hx =>
      ⟨h x ((exp_le_exp.mpr le_sup_left).trans hx), k x ((exp_le_exp.mpr le_sup_right).trans hx)⟩⟩

namespace Stamp

variable (x : Stamp E)

lemma slack : E.slack x.w ≤ x.M := x.ok

lemma one : 1 ≤ x.M := by (set_option backward.isDefEq.respectTransparency false in
                           have q2 := Tropic.Op.subRow Mist.kit (log (Tropic.Step.one Mist.kit)) (log x.M)
                           let q3 : ℝ := Tropic.Op.sub Mist.kit (log (Tropic.Step.one Mist.kit)) (log x.M)
                           let q4 := Geo.slack E x.w
                           have q5 := Tropic.spot_intro Mist.kit ({ base := 13, env := Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => log x.M) fun h => log (Tropic.Step.one Mist.kit)))
                                                                      (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (log q4) (log x.M)) (Tropic.fork Mist.kit 4 (fun h => log q4) fun h => Tropic.Op.sub Mist.kit (log
                             (Tropic.Step.one Mist.kit)) (log q4))) }) 0 q3 13 rfl rfl
                           have q6 := Tropic.spot_intro Mist.kit ({ base := 13, env := Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => log x.M) fun h => log (Tropic.Step.one Mist.kit)))
                                                                      (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (log q4) (log x.M)) (Tropic.fork Mist.kit 4 (fun h => log q4) fun h => Tropic.Op.sub Mist.kit (log
                             (Tropic.Step.one Mist.kit)) (log q4))) }) 1 (log x.M) 13 rfl rfl
                           have q7 := Tropic.spot_intro Mist.kit ({ base := 13, env := Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => log x.M) fun h => log (Tropic.Step.one Mist.kit)))
                                                                      (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (log q4) (log x.M)) (Tropic.fork Mist.kit 4 (fun h => log q4) fun h => Tropic.Op.sub Mist.kit (log
                             (Tropic.Step.one Mist.kit)) (log q4))) }) 2 (log (Tropic.Step.one Mist.kit)) 13 rfl rfl
                           have q8 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 q2)
                           have q9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 3 _ 13 rfl rfl) _ _ q6 _ _ (@Tropic.spot_intro _ _ 4 _ 13 rfl rfl) (Tropic.Op.subRow Mist.kit (log q4) (log x.M))
                           have q10 := Tropic.Op.subRow Mist.kit (log (Tropic.Step.one Mist.kit)) (log q4)
                           have q11 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 5 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 4 _ 13 rfl rfl) _ _ q7 q10
                           have q12 := Tropic.Lin.rzPlus _ _ _ q8 _ (Tropic.Lin.rzPlus _ _ _ q9 _ q11)
                           have q14 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q4
                           have q15 := @Iff.mp (1 ≤ q4) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q4)) q14 (@And.left _ _ (@Geo.slack_basic E _))
                           have q17 := fun (q13 : Tropic.Good Mist.kit true true q4) => have q16 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q4 true q15 q13 :); (Tropic.Step.pos_one _ q16 :)
                           have q18 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 x.M)) (Tropic.Op.leSub Mist.kit q4 x.M) (@slack E x)
                           have q19 := Tropic.spot_intro Mist.kit ({ base := 13, env := Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => log x.M) fun h => log (Tropic.Step.one Mist.kit)))
                                                                       (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (log q4) (log x.M)) (Tropic.fork Mist.kit 4 (fun h => log q4) fun h => Tropic.Op.sub Mist.kit (log
                             (Tropic.Step.one Mist.kit)) (log q4))) }) 3 (Tropic.Op.sub Mist.kit (log q4) (log x.M)) 13 rfl rfl
                           have q20 := Tropic.Lin.ofGood _ _ true q3 true _ _ q19 (Mist.Rule.bridge_lr q4 x.M false q18 q17)
                           have q21 := Mist.Rule.bridge_lr (Tropic.Step.one Mist.kit) q4 false q15 (Tropic.Step.pos_one Mist.kit)
                           have q22 := Tropic.spot_intro Mist.kit ({ base := 13, env := Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => log x.M) fun h => log (Tropic.Step.one Mist.kit)))
                                                                       (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (log q4) (log x.M)) (Tropic.fork Mist.kit 4 (fun h => log q4) fun h => Tropic.Op.sub Mist.kit (log
                             (Tropic.Step.one Mist.kit)) (log q4))) }) 5 (Tropic.Op.sub Mist.kit (log (Tropic.Step.one Mist.kit)) (log q4)) 13 rfl rfl
                           have q23 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Lin.ofGood _ _ true q3 true _ _ q22 q21)
                           have q24 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q12) _ q23
                           have q26 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) x.M
                           have q31 := fun (q29 : Tropic.Good Mist.kit true true x.M) => have q30 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q4 true q15 (Mist.Rule.bridge_nn q4 x.M true q18 q29) :); (Tropic.Step.pos_one _ q30 :)
                           have q34 := fun (q1 : ¬1 ≤ x.M) => have q28 := (fun (q25 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) x.M)) => have q27 := (@Iff.mpr (1 ≤ x.M) (Tropic.Good Mist.kit true true
                             (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) x.M)) q26 q25 :); (q1 q27 :) :); have q32 := (Mist.Rule.bridge_s (Tropic.Step.one Mist.kit) x.M false q28 q31 :);
                             (Tropic.Lin.finish Mist.kit ({ base := 13, env := Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => log x.M) fun h => log (Tropic.Step.one Mist.kit)))
                                                              (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (log q4) (log x.M)) (Tropic.fork Mist.kit 4 (fun h => log q4) fun h => Tropic.Op.sub Mist.kit (log
                                (Tropic.Step.one Mist.kit)) (log q4))) }) true q3 true (Tropic.Pack.spot (Nat.pow 13 0)) (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5))
                                (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 13 5))))) q24 0 (@Tropic.checked _ _ _ 13 rfl rfl) q32 :)
                           exact Classical.byContradiction q34)

lemma pos : 0 < x.M := one_pos.trans_le x.one

def boost (n : ℕ) [NeZero n] : Stamp E :=
  ⟨x.w, x.M ^ n, x.ok.trans (le_self_pow₀ x.one (NeZero.ne _))⟩

@[simp] lemma boost_M (n) [NeZero n] : (x.boost n).M = x.M ^ n := rfl
@[simp] lemma boost_w (n) [NeZero n] : (x.boost n).w = x.w := rfl

end Stamp

namespace Postage

variable {p : Stamp E → Prop}

lemma extract (h : ∀ᶠ x in postage E, p x) :
    ∃ f, WFinite f ∧ (∀ w, E.slack w ≤ exp (f w)) ∧ ∀ x, exp (f x.w) ≤ x.M → p x := by
  obtain ⟨f,hf,h⟩ := h
  exact ⟨_,hf.max (WFinite.log_slack E),
    fun w => (log_le_iff_le_exp (by (set_option backward.isDefEq.respectTransparency false in
                                     have q3 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) (Geo.slack E w)
                                     have q7 := fun (q1 : ¬0 < Geo.slack E w) => have q5 := (fun (q2 : ¬Tropic.Good Mist.kit true true (Geo.slack E w)) => have q4 := (@Iff.mpr (0 < Geo.slack E w) (¬Tropic.Good Mist.kit true true
                                       (Geo.slack E w)) q3 q2 :); (q1 q4 :) :); have q6 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) (Geo.slack E w) true (@Iff.mp _ _ (@Tropic.Op.leSub _ _ _) (@And.left _ _ (@Geo.slack_basic E w)))
                                       (Classical.byContradiction q5) :); (Tropic.Step.pos_one _ q6 :)
                                     exact Classical.byContradiction q7))).mp le_sup_right,
    fun x hx => h x ((exp_le_exp.mpr le_sup_left).trans hx)⟩

lemma boost (n : ℕ) [NeZero n] (h : ∀ᶠ x in postage E, p (x.boost n)) :
    ∀ᶠ x in postage E, p x := by
  obtain ⟨f,hf,k,h⟩ := extract h
  refine ⟨_, hf.const_mul n, ?_⟩
  rintro ⟨w,M,ok⟩ hx
  change exp (n * f w) ≤ M at hx
  have s : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  let a := exp (log M / n)
  have ha : exp (f w) ≤ a :=
    exp_le_exp.mpr ((le_div_iff₀' s).mpr ((le_log_iff_exp_le (by (set_option backward.isDefEq.respectTransparency false in
                                                                  have q3 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) M
                                                                  have q6 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Geo.slack E w) M)) (Tropic.Op.leSub Mist.kit (Geo.slack E w) M) ok
                                                                  have q9 := fun (q1 : ¬0 < M) => have q5 := (fun (q2 : ¬Tropic.Good Mist.kit true true M) => have q4 := (@Iff.mpr (0 < M) (¬Tropic.Good Mist.kit true true M) q3 q2 :);
                                                                    (q1 q4 :) :); have q7 := (Mist.Rule.bridge_nn (Geo.slack E w) M true q6 (Classical.byContradiction q5) :); have q8 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit)
                                                                    (Geo.slack E w) true (@Iff.mp _ _ (@Tropic.Op.leSub _ _ _) (@And.left _ _ (@Geo.slack_basic E w))) q7 :); (Tropic.Step.pos_one _ q8 :)
                                                                  exact Classical.byContradiction q9))).mpr hx))
  have e : a ^ n = M := by
    rw [show a = _ from rfl, ← exp_nat_mul, mul_div_cancel₀ _ s.ne', exp_log (by (set_option backward.isDefEq.respectTransparency false in
                                                                                  have q3 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) M
                                                                                  have q6 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Geo.slack E w) M)) (Tropic.Op.leSub Mist.kit (Geo.slack E w) M) ok
                                                                                  have q9 := fun (q1 : ¬0 < M) => have q5 := (fun (q2 : ¬Tropic.Good Mist.kit true true M) => have q4 := (@Iff.mpr (0 < M)
                                                                                    (¬Tropic.Good Mist.kit true true M) q3 q2 :); (q1 q4 :) :); have q7 := (Mist.Rule.bridge_nn (Geo.slack E w) M true q6 (Classical.byContradiction q5) :);
                                                                                    have q8 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) (Geo.slack E w) true (@Iff.mp _ _ (@Tropic.Op.leSub _ _ _) (@And.left _ _
                                                                                    (@Geo.slack_basic E w))) q7 :); (Tropic.Step.pos_one _ q8 :)
                                                                                  exact Classical.byContradiction q9))]
  simpa only [Stamp.boost,e,Set.mem_ofPred_eq] using h ⟨w,a,(k w).trans ha⟩ ha

lemma scalar (E : Geo) {z : ℂ} (hz : z ∈ alg) :
    ∀ᶠ x in postage E, x.w.v z ≤ x.M :=
  ⟨_,.log_v hz, fun _ hx => (le_exp_log _).trans hx⟩

lemma loss (E : Geo) (a : ℝ) :
    ∀ᶠ x in postage E, x.w.loss a ≤ x.M := by
  refine ⟨_,.winf (log a), ?_⟩
  rintro ⟨w,M,ok⟩ hx
  cases w with
  | inf => exact (le_exp_log a).trans hx
  | fin => exact (E.one_le_slack _).trans ok

lemma rho {P} (hp : P ∈ Algebraic E) (hne : P ≠ 0) :
    ∀ᶠ x in postage E, 1 ≤ E.rho x.w P * x.M := by
  apply boost 2
  refine ⟨_,(WFinite.log_green hp).neg, ?_⟩
  intro x hx
  change exp (-log (green E x.w P)) ≤ _ at hx
  rw [exp_neg, green, if_neg hne, exp_log (E.delta_pos _ hne)] at hx
  change 1 ≤ E.rho x.w P * x.M ^ 2
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Model.rho E.toModel x.w P
   let q3 : ℝ := Tropic.Op.mul Mist.kit q2 (Tropic.Op.pow Mist.kit x.M 2)
   let q4 := log q3
   let q5 : ℝ := Tropic.Step.one Mist.kit
   let q6 : ℝ := Tropic.Op.sub Mist.kit (log q5) q4
   let q7 := E.delta x.w P
   let q8 := Geo.slack E x.w
   let q9 : ℝ := Tropic.Op.mul Mist.kit q8 q2
   have q10 := Tropic.spot_intro Mist.kit ({ base := 39, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => log (Tropic.Op.pow Mist.kit x.M 2)) fun h => log x.M)
                                               (Tropic.fork Mist.kit 2 (fun h => log q2) fun h => Tropic.Op.add Mist.kit (log q2) (log (Tropic.Op.pow Mist.kit x.M 2)))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q2) (log (Tropic.Op.pow Mist.kit x.M 2))) q4) fun h => q4) (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7 (fun h => log q5)
                                               fun h => log (Tropic.Op.inv Mist.kit q7))))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => log q7) fun h => Tropic.Step.zero Mist.kit)
     (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (log (Tropic.Op.inv Mist.kit q7)) (log x.M)) fun h => Tropic.Op.sub Mist.kit (log q8) (log x.M))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => log q8) fun h =>
     Tropic.Op.add Mist.kit (log q8) (log q2)) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q8) (log q2)) (log q9)) (Tropic.fork Mist.kit 16 (fun h => log q9) fun h => Tropic.Op.sub Mist.kit
     (log q7) (log q9))))) }) 0 (log (Tropic.Op.pow Mist.kit x.M 2)) 39 rfl rfl
   have q11 := Tropic.spot_intro Mist.kit ({ base := 39, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => log (Tropic.Op.pow Mist.kit x.M 2)) fun h => log x.M)
                                               (Tropic.fork Mist.kit 2 (fun h => log q2) fun h => Tropic.Op.add Mist.kit (log q2) (log (Tropic.Op.pow Mist.kit x.M 2)))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q2) (log (Tropic.Op.pow Mist.kit x.M 2))) q4) fun h => q4) (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7 (fun h => log q5)
                                               fun h => log (Tropic.Op.inv Mist.kit q7))))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => log q7) fun h => Tropic.Step.zero Mist.kit)
     (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (log (Tropic.Op.inv Mist.kit q7)) (log x.M)) fun h => Tropic.Op.sub Mist.kit (log q8) (log x.M))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => log q8) fun h =>
     Tropic.Op.add Mist.kit (log q8) (log q2)) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q8) (log q2)) (log q9)) (Tropic.fork Mist.kit 16 (fun h => log q9) fun h => Tropic.Op.sub Mist.kit
     (log q7) (log q9))))) }) 1 (log x.M) 39 rfl rfl
   have q12 := Tropic.Lin.rscale _ _ _ _ q10 _ _ q11 _ _ (Mist.Rule.log_pow x.M 2)
   have q13 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 2 _ 39 rfl rfl) _ _ q10 _ _ (@Tropic.spot_intro _ _ 3 _ 39 rfl rfl) rfl)
   have q14 := Tropic.spot_intro Mist.kit ({ base := 39, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => log (Tropic.Op.pow Mist.kit x.M 2)) fun h => log x.M)
                                               (Tropic.fork Mist.kit 2 (fun h => log q2) fun h => Tropic.Op.add Mist.kit (log q2) (log (Tropic.Op.pow Mist.kit x.M 2)))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q2) (log (Tropic.Op.pow Mist.kit x.M 2))) q4) fun h => q4) (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7 (fun h => log q5)
                                               fun h => log (Tropic.Op.inv Mist.kit q7))))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => log q7) fun h => Tropic.Step.zero Mist.kit)
     (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (log (Tropic.Op.inv Mist.kit q7)) (log x.M)) fun h => Tropic.Op.sub Mist.kit (log q8) (log x.M))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => log q8) fun h =>
     Tropic.Op.add Mist.kit (log q8) (log q2)) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q8) (log q2)) (log q9)) (Tropic.fork Mist.kit 16 (fun h => log q9) fun h => Tropic.Op.sub Mist.kit
     (log q7) (log q9))))) }) 6 q6 39 rfl rfl
   have q15 := Tropic.spot_intro Mist.kit ({ base := 39, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => log (Tropic.Op.pow Mist.kit x.M 2)) fun h => log x.M)
                                               (Tropic.fork Mist.kit 2 (fun h => log q2) fun h => Tropic.Op.add Mist.kit (log q2) (log (Tropic.Op.pow Mist.kit x.M 2)))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q2) (log (Tropic.Op.pow Mist.kit x.M 2))) q4) fun h => q4) (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7 (fun h => log q5)
                                               fun h => log (Tropic.Op.inv Mist.kit q7))))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => log q7) fun h => Tropic.Step.zero Mist.kit)
     (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (log (Tropic.Op.inv Mist.kit q7)) (log x.M)) fun h => Tropic.Op.sub Mist.kit (log q8) (log x.M))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => log q8) fun h =>
     Tropic.Op.add Mist.kit (log q8) (log q2)) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q8) (log q2)) (log q9)) (Tropic.fork Mist.kit 16 (fun h => log q9) fun h => Tropic.Op.sub Mist.kit
     (log q7) (log q9))))) }) 5 q4 39 rfl rfl
   have q16 := Tropic.spot_intro Mist.kit ({ base := 39, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => log (Tropic.Op.pow Mist.kit x.M 2)) fun h => log x.M)
                                               (Tropic.fork Mist.kit 2 (fun h => log q2) fun h => Tropic.Op.add Mist.kit (log q2) (log (Tropic.Op.pow Mist.kit x.M 2)))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q2) (log (Tropic.Op.pow Mist.kit x.M 2))) q4) fun h => q4) (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7 (fun h => log q5)
                                               fun h => log (Tropic.Op.inv Mist.kit q7))))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => log q7) fun h => Tropic.Step.zero Mist.kit)
     (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (log (Tropic.Op.inv Mist.kit q7)) (log x.M)) fun h => Tropic.Op.sub Mist.kit (log q8) (log x.M))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => log q8) fun h =>
     Tropic.Op.add Mist.kit (log q8) (log q2)) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q8) (log q2)) (log q9)) (Tropic.fork Mist.kit 16 (fun h => log q9) fun h => Tropic.Op.sub Mist.kit
     (log q7) (log q9))))) }) 7 (log q5) 39 rfl rfl
   have q17 := Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ q16 (Tropic.Op.subRow Mist.kit (log q5) q4)
   have q18 := Tropic.spot_intro Mist.kit ({ base := 39, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => log (Tropic.Op.pow Mist.kit x.M 2)) fun h => log x.M)
                                               (Tropic.fork Mist.kit 2 (fun h => log q2) fun h => Tropic.Op.add Mist.kit (log q2) (log (Tropic.Op.pow Mist.kit x.M 2)))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q2) (log (Tropic.Op.pow Mist.kit x.M 2))) q4) fun h => q4) (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7 (fun h => log q5)
                                               fun h => log (Tropic.Op.inv Mist.kit q7))))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => log q7) fun h => Tropic.Step.zero Mist.kit)
     (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (log (Tropic.Op.inv Mist.kit q7)) (log x.M)) fun h => Tropic.Op.sub Mist.kit (log q8) (log x.M))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => log q8) fun h =>
     Tropic.Op.add Mist.kit (log q8) (log q2)) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q8) (log q2)) (log q9)) (Tropic.fork Mist.kit 16 (fun h => log q9) fun h => Tropic.Op.sub Mist.kit
     (log q7) (log q9))))) }) 8 (log (Tropic.Op.inv Mist.kit q7)) 39 rfl rfl
   have q19 := Tropic.spot_intro Mist.kit ({ base := 39, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => log (Tropic.Op.pow Mist.kit x.M 2)) fun h => log x.M)
                                               (Tropic.fork Mist.kit 2 (fun h => log q2) fun h => Tropic.Op.add Mist.kit (log q2) (log (Tropic.Op.pow Mist.kit x.M 2)))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q2) (log (Tropic.Op.pow Mist.kit x.M 2))) q4) fun h => q4) (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7 (fun h => log q5)
                                               fun h => log (Tropic.Op.inv Mist.kit q7))))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => log q7) fun h => Tropic.Step.zero Mist.kit)
     (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (log (Tropic.Op.inv Mist.kit q7)) (log x.M)) fun h => Tropic.Op.sub Mist.kit (log q8) (log x.M))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => log q8) fun h =>
     Tropic.Op.add Mist.kit (log q8) (log q2)) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q8) (log q2)) (log q9)) (Tropic.fork Mist.kit 16 (fun h => log q9) fun h => Tropic.Op.sub Mist.kit
     (log q7) (log q9))))) }) 9 (log q7) 39 rfl rfl
   have q20 := Tropic.spot_intro Mist.kit ({ base := 39, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => log (Tropic.Op.pow Mist.kit x.M 2)) fun h => log x.M)
                                               (Tropic.fork Mist.kit 2 (fun h => log q2) fun h => Tropic.Op.add Mist.kit (log q2) (log (Tropic.Op.pow Mist.kit x.M 2)))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q2) (log (Tropic.Op.pow Mist.kit x.M 2))) q4) fun h => q4) (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7 (fun h => log q5)
                                               fun h => log (Tropic.Op.inv Mist.kit q7))))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => log q7) fun h => Tropic.Step.zero Mist.kit)
     (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (log (Tropic.Op.inv Mist.kit q7)) (log x.M)) fun h => Tropic.Op.sub Mist.kit (log q8) (log x.M))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => log q8) fun h =>
     Tropic.Op.add Mist.kit (log q8) (log q2)) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q8) (log q2)) (log q9)) (Tropic.fork Mist.kit 16 (fun h => log q9) fun h => Tropic.Op.sub Mist.kit
     (log q7) (log q9))))) }) 10 (Tropic.Step.zero Mist.kit) 39 rfl rfl
   have q21 := Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ q20 (Mist.Rule.log_inv q7)
   have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q21
   have q23 := Tropic.spot_intro Mist.kit ({ base := 39, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => log (Tropic.Op.pow Mist.kit x.M 2)) fun h => log x.M)
                                               (Tropic.fork Mist.kit 2 (fun h => log q2) fun h => Tropic.Op.add Mist.kit (log q2) (log (Tropic.Op.pow Mist.kit x.M 2)))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q2) (log (Tropic.Op.pow Mist.kit x.M 2))) q4) fun h => q4) (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7 (fun h => log q5)
                                               fun h => log (Tropic.Op.inv Mist.kit q7))))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => log q7) fun h => Tropic.Step.zero Mist.kit)
     (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (log (Tropic.Op.inv Mist.kit q7)) (log x.M)) fun h => Tropic.Op.sub Mist.kit (log q8) (log x.M))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => log q8) fun h =>
     Tropic.Op.add Mist.kit (log q8) (log q2)) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q8) (log q2)) (log q9)) (Tropic.fork Mist.kit 16 (fun h => log q9) fun h => Tropic.Op.sub Mist.kit
     (log q7) (log q9))))) }) 4 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q2) (log (Tropic.Op.pow Mist.kit x.M 2))) q4) 39 rfl rfl
   have q24 := Tropic.spot_intro Mist.kit ({ base := 39, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => log (Tropic.Op.pow Mist.kit x.M 2)) fun h => log x.M)
                                               (Tropic.fork Mist.kit 2 (fun h => log q2) fun h => Tropic.Op.add Mist.kit (log q2) (log (Tropic.Op.pow Mist.kit x.M 2)))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q2) (log (Tropic.Op.pow Mist.kit x.M 2))) q4) fun h => q4) (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7 (fun h => log q5)
                                               fun h => log (Tropic.Op.inv Mist.kit q7))))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => log q7) fun h => Tropic.Step.zero Mist.kit)
     (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (log (Tropic.Op.inv Mist.kit q7)) (log x.M)) fun h => Tropic.Op.sub Mist.kit (log q8) (log x.M))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => log q8) fun h =>
     Tropic.Op.add Mist.kit (log q8) (log q2)) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q8) (log q2)) (log q9)) (Tropic.fork Mist.kit 16 (fun h => log q9) fun h => Tropic.Op.sub Mist.kit
     (log q7) (log q9))))) }) 3 (Tropic.Op.add Mist.kit (log q2) (log (Tropic.Op.pow Mist.kit x.M 2))) 39 rfl rfl
   have q25 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (log q2) (log (Tropic.Op.pow Mist.kit x.M 2))) q4
   have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q23 _ _ q15 _ _ q24 q25) _ q22
   have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q12 _ q13) _ q26
   have q28 := Tropic.spot_intro Mist.kit ({ base := 39, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => log (Tropic.Op.pow Mist.kit x.M 2)) fun h => log x.M)
                                               (Tropic.fork Mist.kit 2 (fun h => log q2) fun h => Tropic.Op.add Mist.kit (log q2) (log (Tropic.Op.pow Mist.kit x.M 2)))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q2) (log (Tropic.Op.pow Mist.kit x.M 2))) q4) fun h => q4) (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7 (fun h => log q5)
                                               fun h => log (Tropic.Op.inv Mist.kit q7))))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => log q7) fun h => Tropic.Step.zero Mist.kit)
     (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (log (Tropic.Op.inv Mist.kit q7)) (log x.M)) fun h => Tropic.Op.sub Mist.kit (log q8) (log x.M))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => log q8) fun h =>
     Tropic.Op.add Mist.kit (log q8) (log q2)) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q8) (log q2)) (log q9)) (Tropic.fork Mist.kit 16 (fun h => log q9) fun h => Tropic.Op.sub Mist.kit
     (log q7) (log q9))))) }) 15 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q8) (log q2)) (log q9)) 39 rfl rfl
   have q29 := Tropic.spot_intro Mist.kit ({ base := 39, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => log (Tropic.Op.pow Mist.kit x.M 2)) fun h => log x.M)
                                               (Tropic.fork Mist.kit 2 (fun h => log q2) fun h => Tropic.Op.add Mist.kit (log q2) (log (Tropic.Op.pow Mist.kit x.M 2)))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q2) (log (Tropic.Op.pow Mist.kit x.M 2))) q4) fun h => q4) (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7 (fun h => log q5)
                                               fun h => log (Tropic.Op.inv Mist.kit q7))))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => log q7) fun h => Tropic.Step.zero Mist.kit)
     (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (log (Tropic.Op.inv Mist.kit q7)) (log x.M)) fun h => Tropic.Op.sub Mist.kit (log q8) (log x.M))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => log q8) fun h =>
     Tropic.Op.add Mist.kit (log q8) (log q2)) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q8) (log q2)) (log q9)) (Tropic.fork Mist.kit 16 (fun h => log q9) fun h => Tropic.Op.sub Mist.kit
     (log q7) (log q9))))) }) 16 (log q9) 39 rfl rfl
   have q30 := Tropic.spot_intro Mist.kit ({ base := 39, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => log (Tropic.Op.pow Mist.kit x.M 2)) fun h => log x.M)
                                               (Tropic.fork Mist.kit 2 (fun h => log q2) fun h => Tropic.Op.add Mist.kit (log q2) (log (Tropic.Op.pow Mist.kit x.M 2)))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q2) (log (Tropic.Op.pow Mist.kit x.M 2))) q4) fun h => q4) (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7 (fun h => log q5)
                                               fun h => log (Tropic.Op.inv Mist.kit q7))))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => log q7) fun h => Tropic.Step.zero Mist.kit)
     (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (log (Tropic.Op.inv Mist.kit q7)) (log x.M)) fun h => Tropic.Op.sub Mist.kit (log q8) (log x.M))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => log q8) fun h =>
     Tropic.Op.add Mist.kit (log q8) (log q2)) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q8) (log q2)) (log q9)) (Tropic.fork Mist.kit 16 (fun h => log q9) fun h => Tropic.Op.sub Mist.kit
     (log q7) (log q9))))) }) 14 (Tropic.Op.add Mist.kit (log q8) (log q2)) 39 rfl rfl
   have q31 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (log q8) (log q2)) (log q9)
   have q32 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q28 _ _ q29 _ _ q30 q31)
   have q33 := Tropic.spot_intro Mist.kit ({ base := 39, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => log (Tropic.Op.pow Mist.kit x.M 2)) fun h => log x.M)
                                               (Tropic.fork Mist.kit 2 (fun h => log q2) fun h => Tropic.Op.add Mist.kit (log q2) (log (Tropic.Op.pow Mist.kit x.M 2)))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q2) (log (Tropic.Op.pow Mist.kit x.M 2))) q4) fun h => q4) (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7 (fun h => log q5)
                                               fun h => log (Tropic.Op.inv Mist.kit q7))))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => log q7) fun h => Tropic.Step.zero Mist.kit)
     (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (log (Tropic.Op.inv Mist.kit q7)) (log x.M)) fun h => Tropic.Op.sub Mist.kit (log q8) (log x.M))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => log q8) fun h =>
     Tropic.Op.add Mist.kit (log q8) (log q2)) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q8) (log q2)) (log q9)) (Tropic.fork Mist.kit 16 (fun h => log q9) fun h => Tropic.Op.sub Mist.kit
     (log q7) (log q9))))) }) 17 (Tropic.Op.sub Mist.kit (log q7) (log q9)) 39 rfl rfl
   have q34 := Tropic.Lin.radd _ _ _ _ q33 _ _ q29 _ _ q19 (Tropic.Op.subRow Mist.kit (log q7) (log q9))
   have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 13 _ 39 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 39 rfl rfl) _ _ (@Tropic.spot_intro _ _ 14 _ 39 rfl rfl) rfl) _ (Tropic.Lin.rzPlus _ _ _ q32 _ q34)
   have q36 := Tropic.Op.subRow Mist.kit (log (Tropic.Op.inv Mist.kit q7)) (log x.M)
   have q37 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 11 _ 39 rfl rfl) _ _ q11 _ _ q18 q36
   have q38 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 12 _ 39 rfl rfl) _ _ q11 _ _ (@Tropic.spot_intro _ _ 13 _ 39 rfl rfl) (Tropic.Op.subRow Mist.kit (log q8) (log x.M))
   have q39 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q37 _ q38) _ q35
   have q40 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q39)
   have q41 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
   have q42 := Tropic.Lin.plus _ _ _ _ _ q40 (Tropic.Pack.spot (Nat.pow 39 10)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q20 q41)
   have q45 := fun (q43 : Tropic.Good Mist.kit false false q2) => have q44 := (Iff.mp (@And.right _ _ (@And.right _ _ (@Model.rho_basic _ _ P))) q43 :); (Iff.mp (Iff.refl (¬P = 0)) hne q44 :)
   have q47 := @Iff.mp (q2 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q5)) (Tropic.Op.leSub Mist.kit q2 q5) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ _ P)))
   have q48 := Tropic.Step.pow_zero_link Mist.kit x.M (Tropic.Op.pow Mist.kit x.M 2) 1 rfl
   have q50 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 x.M)) (Tropic.Op.leSub Mist.kit q8 x.M) (@Stamp.slack E x)
   have q52 := @Iff.mp (1 ≤ q8) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 q8)) (Tropic.Op.leSub Mist.kit q5 q8) (@And.left _ _ (@Geo.slack_basic E _))
   have q56 := fun (q46 : Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit x.M 2)) => have q49 := (@Iff.mp (Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit x.M 2)) (Tropic.Good Mist.kit false false x.M) q48 q46 :);
     have q51 := (Mist.Rule.bridge_nn q8 x.M true q50 (Tropic.Step.of_zero Mist.kit x.M true q49) :); have q53 := (Mist.Rule.bridge_nn q2 q5 true q47 (Mist.Rule.bridge_nn q5 q8 true q52 q51) :);
     have q54 := (Tropic.Step.sign_zero Mist.kit q2 (@And.left _ _ (@Model.rho_basic _ _ P)) q53 :); have q55 := (Iff.mp (@And.right _ _ (@And.right _ _ (@Model.rho_basic _ _ P))) q54 :); (Iff.mp (Iff.refl (¬P = 0)) hne q55 :)
   have q57 := Tropic.Step.prod_nz Mist.kit q2 (Tropic.Op.pow Mist.kit x.M 2) q3 (@Eq.refl ℝ q3) q45 q56
   have q58 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q2) (log (Tropic.Op.pow Mist.kit x.M 2))) q4) true (Mist.Rule.log_mul _ _ _ rfl q57)
   have q59 := Tropic.Step.of_zero Mist.kit (log q5) true log_one
   have q60 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q23 q58) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q16 q59)
   have q65 := fun (q63 : ¬Tropic.Good Mist.kit true false q5) => Mist.Rule.bridge_np q2 q5 true q47 q63 (@And.left _ _ (@Model.rho_basic _ _ P))
   have q67 := fun (q62 : ¬Tropic.Good Mist.kit true false q8) => Mist.Rule.bridge_np q5 q8 true q52 q62 (Classical.byContradiction q65)
   let q68 : ℝ := Tropic.Op.mul Mist.kit q8 q7
   have q70 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q68)) (Tropic.Op.leSub Mist.kit q2 q68) (@And.right _ _ (@Geo.delta_compare E _ P))
   have q73 := fun (q61 : Tropic.Good Mist.kit true true (Tropic.Op.inv Mist.kit q7)) => have q69 := (Tropic.Step.prod_sign _ _ _ q68 rfl _ _ (Classical.byContradiction q67) (@Iff.mp _ _ (@Tropic.Step.inv_good _ q7 _ rfl _ _) q61) :);
     have q71 := (Tropic.Step.sign_zero Mist.kit q2 (@And.left _ _ (@Model.rho_basic _ _ P)) (Mist.Rule.bridge_nn q2 q68 true q70 q69) :); have q72 := (Iff.mp (@And.right _ _ (@And.right _ _ (@Model.rho_basic _ _ P))) q71 :);
     (Iff.mp (Iff.refl (¬P = 0)) hne q72 :)
   have q74 := Mist.Rule.bridge_lr (Tropic.Op.inv Mist.kit q7) x.M false (@Iff.mp _ _ (@Tropic.Op.leSub _ _ _) hx) q73
   have q75 := Tropic.spot_intro Mist.kit ({ base := 39, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => log (Tropic.Op.pow Mist.kit x.M 2)) fun h => log x.M)
                                               (Tropic.fork Mist.kit 2 (fun h => log q2) fun h => Tropic.Op.add Mist.kit (log q2) (log (Tropic.Op.pow Mist.kit x.M 2)))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q2) (log (Tropic.Op.pow Mist.kit x.M 2))) q4) fun h => q4) (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7 (fun h => log q5)
                                               fun h => log (Tropic.Op.inv Mist.kit q7))))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => log q7) fun h => Tropic.Step.zero Mist.kit)
     (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (log (Tropic.Op.inv Mist.kit q7)) (log x.M)) fun h => Tropic.Op.sub Mist.kit (log q8) (log x.M))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => log q8) fun h =>
     Tropic.Op.add Mist.kit (log q8) (log q2)) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q8) (log q2)) (log q9)) (Tropic.fork Mist.kit 16 (fun h => log q9) fun h => Tropic.Op.sub Mist.kit
     (log q7) (log q9))))) }) 11 (Tropic.Op.sub Mist.kit (log (Tropic.Op.inv Mist.kit q7)) (log x.M)) 39 rfl rfl
   have q80 := fun (q76 : Tropic.Good Mist.kit true true q8) => have q77 := (Mist.Rule.bridge_nn q2 q5 true q47 (Mist.Rule.bridge_nn q5 q8 true q52 q76) :); have q78 := (Tropic.Step.sign_zero Mist.kit q2 (@And.left _ _
     (@Model.rho_basic _ _ P)) q77 :); have q79 := (Iff.mp (@And.right _ _ (@And.right _ _ (@Model.rho_basic _ _ P))) q78 :); (Iff.mp (Iff.refl (¬P = 0)) hne q79 :)
   have q81 := Tropic.spot_intro Mist.kit ({ base := 39, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => log (Tropic.Op.pow Mist.kit x.M 2)) fun h => log x.M)
                                               (Tropic.fork Mist.kit 2 (fun h => log q2) fun h => Tropic.Op.add Mist.kit (log q2) (log (Tropic.Op.pow Mist.kit x.M 2)))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q2) (log (Tropic.Op.pow Mist.kit x.M 2))) q4) fun h => q4) (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7 (fun h => log q5)
                                               fun h => log (Tropic.Op.inv Mist.kit q7))))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => log q7) fun h => Tropic.Step.zero Mist.kit)
     (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (log (Tropic.Op.inv Mist.kit q7)) (log x.M)) fun h => Tropic.Op.sub Mist.kit (log q8) (log x.M))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => log q8) fun h =>
     Tropic.Op.add Mist.kit (log q8) (log q2)) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q8) (log q2)) (log q9)) (Tropic.fork Mist.kit 16 (fun h => log q9) fun h => Tropic.Op.sub Mist.kit
     (log q7) (log q9))))) }) 12 (Tropic.Op.sub Mist.kit (log q8) (log x.M)) 39 rfl rfl
   have q82 := Tropic.Lin.ofGood _ _ true q6 true _ _ q81 (Mist.Rule.bridge_lr q8 x.M false q50 q80)
   have q83 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Lin.ofGood _ _ true q6 true _ _ q75 q74) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12))) q82
   have q88 := fun (q84 : Tropic.Good Mist.kit false false q8) => have q85 := (Mist.Rule.bridge_nn q5 q8 true q52 (Tropic.Step.of_zero Mist.kit q8 true q84) :); have q86 := (Tropic.Step.sign_zero Mist.kit q2 (@And.left _ _
     (@Model.rho_basic _ _ P)) (Mist.Rule.bridge_nn q2 q5 true q47 q85) :); have q87 := (Iff.mp (@And.right _ _ (@And.right _ _ (@Model.rho_basic _ _ P))) q86 :); (Iff.mp (Iff.refl (¬P = 0)) hne q87 :)
   have q89 := Tropic.Step.prod_nz Mist.kit q8 q2 q9 rfl q88 q45
   have q90 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q8) (log q2)) (log q9)) false (Mist.Rule.log_mul _ _ _ rfl q89)
   have q95 := fun (q91 : Tropic.Good Mist.kit true true q7) => have q92 := (Tropic.Step.prod_sign _ _ _ q68 rfl _ _ (Classical.byContradiction q67) q91 :); have q93 := (Tropic.Step.sign_zero Mist.kit q2 (@And.left _ _
     (@Model.rho_basic _ _ P)) (Mist.Rule.bridge_nn q2 q68 true q70 q92) :); have q94 := (Iff.mp (@And.right _ _ (@And.right _ _ (@Model.rho_basic _ _ P))) q93 :); (Iff.mp (Iff.refl (¬P = 0)) hne q94 :)
   have q96 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q9)) (Tropic.Op.leSub Mist.kit q7 q9) (@And.left _ _ (@Geo.delta_compare E _ P))
   have q97 := Tropic.Lin.ofGood _ _ true q6 true _ _ q33 (Mist.Rule.bridge_lr q7 q9 false q96 q95)
   have q98 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 15)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q28 q90) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17))) q97
   have q99 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q42 _ q60) _ (Tropic.Lin.plus _ _ _ _ _ q83 _ q98)
   have q104 := Tropic.Step.pow_even Mist.kit x.M (Tropic.Op.pow Mist.kit x.M 2) 1 rfl
   have q105 := Tropic.Step.prod_sign Mist.kit q2 (Tropic.Op.pow Mist.kit x.M 2) q3 rfl false false (@And.left _ _ (@Model.rho_basic _ _ P)) q104
   have q107 := fun (q103 : Tropic.Good Mist.kit true true q3) => Tropic.Step.prod_nz Mist.kit q2 (Tropic.Op.pow Mist.kit x.M 2) q3 (@Eq.refl ℝ q3) q45 q56 (Tropic.Step.sign_zero _ _ q105 q103)
   have q109 := fun (q1 : (¬1 ≤ q2 * x.M ^ 2 :)) => have q102 := (fun (q100 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 q3)) => have q101 := (@Iff.mpr (1 ≤ q2 * x.M ^ 2 :) (Tropic.Good Mist.kit true true
     (Tropic.Op.sub Mist.kit q5 q3)) (Tropic.Op.leSub Mist.kit q5 q3) q100 :); (q1 q101 :) :);
     (Tropic.Lin.finish Mist.kit ({ base := 39, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => log (Tropic.Op.pow Mist.kit x.M 2)) fun h => log x.M) (Tropic.fork Mist.kit 2
                                      (fun h => log q2) fun h => Tropic.Op.add Mist.kit (log q2) (log (Tropic.Op.pow Mist.kit x.M 2)))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                      (log q2) (log (Tropic.Op.pow Mist.kit x.M 2))) q4) fun h => q4) (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7 (fun h => log q5) fun h => log (Tropic.Op.inv Mist.kit q7)))))
                                      (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => log q7) fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (log
        (Tropic.Op.inv Mist.kit q7)) (log x.M)) fun h => Tropic.Op.sub Mist.kit (log q8) (log x.M))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => log q8) fun h => Tropic.Op.add Mist.kit (log q8) (log q2))
        (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q8) (log q2)) (log q9)) (Tropic.fork Mist.kit 16 (fun h => log q9) fun h => Tropic.Op.sub Mist.kit (log q7) (log q9))))) }) true q6 true
        (Tropic.Pack.spot (Nat.pow 39 6)) (@Tropic.spot_intro _ _ 6 _ 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 39 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.spot
        (Nat.pow 39 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 4)) (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 39 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 6)) (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 8)) (Tropic.Pack.spot (Nat.pow 39 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.spot (Nat.pow 39 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 12)) (Tropic.Pack.spot (Nat.pow 39 1)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 13)) (Tropic.Pack.spot (Nat.pow 39 2))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 39 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 15)) (Tropic.Pack.spot (Nat.pow 39 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 14)))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 17)) (Tropic.Pack.spot (Nat.pow 39 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9)))))))) (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.plus
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 39 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17)))))) q99 0 (@Tropic.checked _ _ _ 39 rfl rfl)
        (Mist.Rule.bridge_s q5 q3 false q102 q107) :)
   exact Classical.byContradiction q109)

/-- Extract a uniform cost constant for *all* the bounds produced at once. -/
lemma tag {K : Amb} (h : ∀ᶠ x in postage E, p x) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {ι : Type*} (B : Matrix ι ι K) (n : ℕ),
      (∀ x, p x → ∀ i j, x.w.v (B i j) ≤ x.M ^ n) → Tag B (n * c) := by
  obtain ⟨f,hf,k,h⟩ := extract h
  have hn w : 0 ≤ f w := one_le_exp_iff.mp ((E.one_le_slack w).trans (k w))
  refine ⟨asum f,asum_nonneg hf hn,fun B n hB =>
    ⟨_,hf.const_mul n,fun w => mul_nonneg (Nat.cast_nonneg _) (hn w), (asum_const_mul _ _).le, ?_⟩⟩
  intro w i j
  rw [exp_nat_mul]
  exact hB ⟨w,_,k w⟩ (h _ le_rfl) i j

end Postage
end OAI.NumberTheory.ShaFiniteness.Jets
