-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Update
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.MarginSharp

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

variable {K : Type} [Field K] [NumberField K] {N : Type}

open Analytic Filter Encoder

namespace Kite
variable [IsGalois ℚ K] [Laws P] [Harvest P] [Gaussian P] [Destruction P]
variable (k : Kite) {ι : K →+* F} {C D A : ℝ} (gate : Gates P ι C D)
variable (c : 1 ≤ C) (d : 1 ≤ D)

include gate c d

theorem plans (soft : Bool) (g : ℝ) (hg : C ≤ g) (extra : ℝ)
    (license : Calibrated P ι ∧ extra = 0 ∨
      soft = false ∧ Plan.premium K C D * (g + log k.base.L) ≤ extra) :
    ∀ᶠ v in atTop, ∀ u : ℝ, ∃ p : Plan K, p.t = k.wing u ∧ p.C = C ∧
      p.g = g ∧ p.soft = soft ∧ p.v ∈ Set.Icc v (v+1) ∧ p.Ready P ι extra := by
  obtain ⟨B,b,works⟩ := gate.perturb soft _ _ _ k.base.scale g hg
  obtain ⟨V,av⟩ := Plan.available P ι
  obtain ⟨W,com⟩ := Plan.eventually_comfortable P ι B
  have sharp : ∃ X : ℝ, Calibrated P ι → ∀ p : Plan K,
      p.C = C → p.g = g → p.B = B → p.t.a = k.base.a →
      (∀ i, X ≤ p.w i) → Nonempty (p.Margin P ι 0) := by
    by_cases h : Calibrated P ι
    · obtain ⟨X,x⟩ := Plan.sharp h C g B k.base.a c b k.base.scale.freq
      exact ⟨X,fun _ => x⟩
    · exact ⟨0,fun e => (h e).elim⟩
  obtain ⟨X,x⟩ := sharp
  filter_upwards [works (max (max B (V+B)) (max W X))] with v h u
  obtain ⟨q,good,run,lo,hi,w⟩ := h _ (k.wing u).fit
  let p : Plan K :=
    ⟨q,k.wing u,C,D,B,g,soft,c,d,b,hg,good,fun i => by (set_option backward.isDefEq.respectTransparency false in
                                                        rename_i qqi1 _ _ _ _ _ _
                                                        have qq2 := @Cash.Rules.max_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (max B (V + B)) (max W X)
                                                        have qq6 := @Cash.Rules.max_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) B (V + B)
                                                        have qq9 := fun (qq1 : ¬B ≤ q.w i) => have qq3 : ((max B (V + B)) : ℝ) ≤ (max (max B (V + B)) (max W X)) := ((And.left qq2) :);
                                                          have qq4 : ((max (max B (V + B)) (max W X)) : ℝ) ≤ (q.w i) := ((w i) :); have qq5 : ((q.w i) : ℝ) < B := ((not_le.mp qq1) :);
                                                          have qq7 : (B : ℝ) ≤ (max B (V + B)) := ((And.left qq6) :); (lt_irrefl _ (by linear_combination qq3 + qq4 + qq5 + qq7 : (0 : ℝ) < 0) :)
                                                        exact Classical.byContradiction qq9)⟩
  refine ⟨p,rfl,rfl,rfl,rfl,⟨lo,hi⟩, av p (fun i => ?_),run,com p rfl (fun i => ?_),?_⟩
  · change V+B ≤ q.w i; (set_option backward.isDefEq.respectTransparency false in
                         rename_i qqi1 _ _ _ _ _ _
                         have qq2 := @Cash.Rules.max_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (max B (V + B)) (max W X)
                         have qq5 := @Cash.Rules.max_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) B (V + B)
                         have qq9 := fun (qq1 : ¬V + B ≤ q.w i) => have qq3 : ((max B (V + B)) : ℝ) ≤ (max (max B (V + B)) (max W X)) := ((And.left qq2) :); have qq4 : ((q.w i) : ℝ) < (V + B) := ((not_le.mp qq1) :);
                           have qq6 : ((V + B) : ℝ) ≤ (max B (V + B)) := ((And.left (And.right qq5)) :); have qq7 : ((max (max B (V + B)) (max W X)) : ℝ) ≤ (q.w i) := ((w i) :);
                           (lt_irrefl _ (by linear_combination qq3 + qq4 + qq6 + qq7 : (0 : ℝ) < 0) :)
                         exact Classical.byContradiction qq9)
  · change W ≤ q.w i; (set_option backward.isDefEq.respectTransparency false in
                       rename_i qqi1 _ _ _ _ _ _
                       have qq2 := @Cash.Rules.max_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (max B (V + B)) (max W X)
                       have qq6 := @Cash.Rules.max_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) W X
                       have qq9 := fun (qq1 : ¬W ≤ q.w i) => have qq3 : ((max W X) : ℝ) ≤ (max (max B (V + B)) (max W X)) := ((And.left (And.right qq2)) :); have qq4 : ((max (max B (V + B)) (max W X)) : ℝ) ≤ (q.w i) := ((w i) :);
                         have qq5 : ((q.w i) : ℝ) < W := ((not_le.mp qq1) :); have qq7 : (W : ℝ) ≤ (max W X) := ((And.left qq6) :); (lt_irrefl _ (by linear_combination qq3 + qq4 + qq5 + qq7 : (0 : ℝ) < 0) :)
                       exact Classical.byContradiction qq9)
  rcases license with ⟨cal,rfl⟩ | ⟨hard,fee⟩
  · exact x cal p rfl rfl rfl rfl (fun i => by change X ≤ q.w i; (set_option backward.isDefEq.respectTransparency false in
                                                                  rename_i qqi1 _ _ _ _ _ _
                                                                  have qq2 := @Cash.Rules.max_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (max B (V + B)) (max W X)
                                                                  have qq6 := @Cash.Rules.max_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) W X
                                                                  have qq9 := fun (qq1 : ¬X ≤ q.w i) => have qq3 : ((max W X) : ℝ) ≤ (max (max B (V + B)) (max W X)) := ((And.left (And.right qq2)) :);
                                                                    have qq4 : ((max (max B (V + B)) (max W X)) : ℝ) ≤ (q.w i) := ((w i) :); have qq5 : ((q.w i) : ℝ) < X := ((not_le.mp qq1) :); have qq7 : (X : ℝ) ≤ (max W X) := ((And.left
                                                                    (And.right qq6)) :); (lt_irrefl _ (by linear_combination qq3 + qq4 + qq5 + qq7 : (0 : ℝ) < 0) :)
                                                                  exact Classical.byContradiction qq9))
  · exact Plan.coarse hard fee

variable [Spectrum.WAPI] (high : 10000*C ≤ A)
include high

theorem hard (extra : ℝ → ℝ)
    (license : ∀ g, A ≤ g → Calibrated P ι ∧ extra g = 0 ∨
      Plan.premium K C D * (2*g + log k.base.L) ≤ extra g) :
    LP.Hard (k.region P ι) k.base.L A extra := by
  intro g hg
  have b := k.plans gate c d false (2*g) (by (set_option backward.isDefEq.respectTransparency false in
                                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                              have q5 := fun (q1 : ¬C ≤ 2 * g) => have q3 : ((2 * g) : ℝ) < C := ((not_le.mp q1) :);
                                                (lt_irrefl _ (by linear_combination c + (2 / 19999) * hg + (1 / 19999) * q3 + (2 / 19999) * high : (0 : ℝ) < 0) :)
                                              exact Classical.byContradiction q5)) (extra g)
    ((license g hg).imp_right (fun h => ⟨rfl,h⟩))
  have v : Tendsto (fun w => w + 2*g) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  filter_upwards [v.eventually b, safe P ι k.base.m _ (exp_pos (-(2*g)))] with w plans floor u _
  obtain ⟨p,t,pc,pg,s,width,r⟩ := plans u
  have tune : p.Tune g A := ⟨by rwa [pc],hg,pg⟩
  have f : Safe P ι p.t.m p.eps w := by rw [t,Plan.eps,pg]; exact floor
  rw [←pg] at width
  simpa only [t] using! Plan.hard tune f r s width

theorem soft (cal : Calibrated P ι) :
    LP.Soft (k.region P ι) k.base.p A := by
  intro g hg W
  have b := k.plans gate c d true (2*g) (by (set_option backward.isDefEq.respectTransparency false in
                                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                             have q5 := fun (q1 : ¬C ≤ 2 * g) => have q3 : ((2 * g) : ℝ) < C := ((not_le.mp q1) :);
                                               (lt_irrefl _ (by linear_combination c + (2 / 19999) * hg + (1 / 19999) * q3 + (2 / 19999) * high : (0 : ℝ) < 0) :)
                                             exact Classical.byContradiction q5)) 0 (.inl ⟨cal,rfl⟩)
  have v : Tendsto (fun w => w - k.base.L * (8*C*g)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  obtain ⟨X,x⟩ := eventually_atTop.mp
    ((eventually_ge_atTop W).and (debit K (exp_pos (-(2*g)))))
  filter_upwards [v.eventually b, safe P ι k.base.m _ (exp_pos (-(2*g))),
    v.eventually (eventually_ge_atTop (X+2*g))] with w plans floor big u hu
  obtain ⟨p,t,pc,pg,s,width,r⟩ := plans u
  have tune : p.Tune g A := ⟨by rwa [pc],hg,pg⟩
  have f : Safe P ι p.t.m p.eps w := by rw [t,Plan.eps,pg]; exact floor
  have q : p.t.q ≤ 2*k.base.p := by
    rw [t]; (set_option backward.isDefEq.respectTransparency false in
             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
             have q3 := LE.le.trans (And.right hu) (by norm_num : (@LE.le ℝ _ 1 2))
             have q4 := And.right (bounds k (And.intro (And.left hu) q3))
             have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
             have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9998)
             have q13 := fun (q1 : ¬Wing.q (wing k u) ≤ 2 * Wing.p k.base) => have q6 : ((Wing.p (wing k u)) : ℝ) ≤ (Wing.p k.base + 16 * k.r) := (q4 :); have q7 : ((Wing.q (wing k u)) : ℝ) ≤ (Wing.p (wing k u)) := ((And.right (rate
               (wing k u))) :); have q8 : ((2 * Wing.p k.base) : ℝ) < (Wing.q (wing k u)) := ((not_le.mp q1) :); have q10 : (k.r : ℝ) ≤ (Wing.p k.base / 10000) := ((And.left (And.right (spread k))) :); have q11 : (0 : ℝ) < k.r := ((And.left
               (spread k)) :); (lt_irrefl _ (by linear_combination q6 + q7 + q8 + 10000 * q10 + 9984 * q11 : (0 : ℝ) < 0) :)
             exact Classical.byContradiction q13)
  obtain ⟨ww,l⟩ := x (p.v-p.g) (le_sub_iff_add_le.mpr (by rw [pg]; exact big.trans width.1))
  simpa only [t] using! Plan.soft_step tune f r s (by rw [t,pc]; exact width) q ww
    (by rw [←pg] at l; exact l)

end Kite
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
