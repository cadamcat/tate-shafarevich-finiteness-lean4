-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.MX.Eval.Gauss
public import OAI.NumberTheory.ShaAV.MX.Eval.Budget
public import OAI.NumberTheory.ShaAV.MX.Path.Arc
public import OAI.NumberTheory.ShaAV.Inf.Group

/-!
# A boundedness condition for arcs

We control the affine coordinates at indices of max-norm residual
coordinate. These indices normalize the coordinates to be at most
one in absolute value at the center. The condition gives a radius
on which this holds throughout, up to a factor 2 in the archimedean
case. The condition does *not* control the normalized projective
coordinates (`coord`) which can have poles on the disc.
-/

public section

namespace SAV.MX

open OAI.NumberTheory.RankCircuits EC

/-- A constant large enough to cover various geometric costs
(by fixed powers). -/
structure Enough (X : AV) (w : World) (K : ℝ) : Prop where
  base : baseSlack X w ≤ K
  dup (i) : w.loss (X.dup i).support.card ≤ K
  add (i j) : w.loss (X.addPoly i j).support.card ≤ K

lemma enough_exists (X : AV) : ∃ s : Slack, ∀ w, Enough X w (s w) := by
  obtain ⟨d,hd⟩ := Slack.uniform fun i => Slack.arch (X.dup i).support.card
  obtain ⟨a,ha⟩ := Slack.uniform fun p : X.ι × X.ι =>
    Slack.arch (X.addPoly p.1 p.2).support.card
  refine ⟨baseSlack X ⊔ d ⊔ a, fun w => ?_⟩
  rw [Slack.sup_apply, Slack.sup_apply]
  exact ⟨(le_max_left ..).trans (le_max_left ..),
    fun i => le_max_of_le_left (le_max_of_le_right ((Slack.loss_le_arch ..).trans (hd i w))),
    fun i j => le_max_of_le_right ((Slack.loss_le_arch ..).trans (ha (i,j) w))⟩

variable {X : AV} {σ τ : Type*} {w : World} {K R S : ℝ}

namespace Enough

lemma mono (h : Enough X w K) (hle : K ≤ S) : Enough X w S :=
  ⟨h.base.trans hle, fun i => (h.dup i).trans hle, fun i j => (h.add i j).trans hle⟩

lemma one (h : Enough X w K) : 1 ≤ K := (Slack.one_le ..).trans h.base

lemma pos (h : Enough X w K) : 0 < K := one_pos.trans_le h.one

lemma slack (h : Enough X w K) : X.slack w ≤ K := (slack_le_base ..).trans h.base

lemma loss (h : Enough X w K) : w.loss 2 ≤ K := (two_le_base ..).trans h.base

lemma card (h : Enough X w K) : w.loss (Fintype.card X.ι) ≤ K :=
  (card_le_base ..).trans h.base

end Enough

variable {t : X.Arc σ}

lemma aff_cc_le {i} (hi : X.Peak w t.base i) (j) :
    w.v (MvPowerSeries.constantCoeff (t.aff i j)) ≤ 1 := by
  rw [← Aug.res_series, t.res_aff, PV.aff]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := DFunLike.coe (World.v w) (X.coord t.base j / X.coord t.base i)
   let q3 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log (Tropic.Step.one Mist.kit))
   let q4 := DFunLike.coe (World.v w) (X.coord t.base i)
   let q5 := PV.size X.toPV w t.base
   let q6 : ℝ := Tropic.Op.inv Mist.kit q4
   let q7 := DFunLike.coe (World.v w) (X.coord t.base j)
   let q8 : ℝ := Tropic.Op.div Mist.kit q7 q4
   have q9 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h =>
                                              Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h => Real.log q6))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h =>
     Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 7 (fun h => Real.log q7) fun h => Tropic.Op.add Mist.kit (Real.log q7) (Real.log q6))) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7)
     (Real.log q6)) (Real.log q8)) (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q5)))) }) 3 (Real.log q4) 25 rfl rfl
   have q10 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h =>
                                               Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h => Real.log q6))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h =>
     Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 7 (fun h => Real.log q7) fun h => Tropic.Op.add Mist.kit (Real.log q7) (Real.log q6))) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7)
     (Real.log q6)) (Real.log q8)) (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q5)))) }) 4 (Real.log q5) 25 rfl rfl
   have q11 := Tropic.Lin.req _ _ _ _ q9 _ _ q10 (Mist.Rule.eq_log _ _ (PV.Peak.eq hi))
   have q12 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 5 _ 25 rfl rfl) _ _ q9 _ _ (@Tropic.spot_intro _ _ 6 _ 25 rfl rfl) (@Mist.Rule.log_inv q4))
   have q13 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h =>
                                               Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h => Real.log q6))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h =>
     Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 7 (fun h => Real.log q7) fun h => Tropic.Op.add Mist.kit (Real.log q7) (Real.log q6))) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7)
     (Real.log q6)) (Real.log q8)) (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q5)))) }) 0 q3 25 rfl rfl
   have q14 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h =>
                                               Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h => Real.log q6))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h =>
     Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 7 (fun h => Real.log q7) fun h => Tropic.Op.add Mist.kit (Real.log q7) (Real.log q6))) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7)
     (Real.log q6)) (Real.log q8)) (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q5)))) }) 1 (Real.log (Tropic.Step.one Mist.kit)) 25 rfl rfl
   have q15 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h =>
                                               Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h => Real.log q6))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h =>
     Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 7 (fun h => Real.log q7) fun h => Tropic.Op.add Mist.kit (Real.log q7) (Real.log q6))) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7)
     (Real.log q6)) (Real.log q8)) (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q5)))) }) 2 (Real.log q2) 25 rfl rfl
   have q16 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log (Tropic.Step.one Mist.kit))
   have q17 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 q16)
   have q18 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzPlus _ _ _ q11 _ q12)
   have q19 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h =>
                                               Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h => Real.log q6))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h =>
     Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 7 (fun h => Real.log q7) fun h => Tropic.Op.add Mist.kit (Real.log q7) (Real.log q6))) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7)
     (Real.log q6)) (Real.log q8)) (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q5)))) }) 7 (Real.log q7) 25 rfl rfl
   have q20 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h =>
                                               Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h => Real.log q6))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h =>
     Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 7 (fun h => Real.log q7) fun h => Tropic.Op.add Mist.kit (Real.log q7) (Real.log q6))) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7)
     (Real.log q6)) (Real.log q8)) (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q5)))) }) 5 (Real.log q6) 25 rfl rfl
   have q21 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h =>
                                               Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h => Real.log q6))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h =>
     Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 7 (fun h => Real.log q7) fun h => Tropic.Op.add Mist.kit (Real.log q7) (Real.log q6))) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7)
     (Real.log q6)) (Real.log q8)) (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q5)))) }) 8 (Tropic.Op.add Mist.kit (Real.log q7) (Real.log q6)) 25 rfl rfl
   have q22 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q7) (Real.log q6))
   have q23 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 9 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ _ 10 _ 25 rfl rfl) _ _ q21 (@Tropic.Op.subRow _ _ _))
   have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q19 _ _ q20 _ _ q21 q22) _ q23
   have q25 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ _ _ _ q15 _ _ (@Tropic.spot_intro _ _ 10 _ 25 rfl rfl) (@Mist.Rule.eq_log q2 q8 (@Mist.Abs.div _ _ _ _ _)))
   have q26 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h =>
                                               Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h => Real.log q6))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h =>
     Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 7 (fun h => Real.log q7) fun h => Tropic.Op.add Mist.kit (Real.log q7) (Real.log q6))) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7)
     (Real.log q6)) (Real.log q8)) (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q5)))) }) 11 (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q5)) 25 rfl rfl
   have q27 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log q5)
   have q28 := Tropic.Lin.rzPlus _ _ _ q25 _ (Tropic.Lin.radd _ _ _ _ q26 _ _ q10 _ _ q19 q27)
   have q29 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q28)
   have q30 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
   have q31 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h =>
                                               Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h => Real.log q6))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h =>
     Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 7 (fun h => Real.log q7) fun h => Tropic.Op.add Mist.kit (Real.log q7) (Real.log q6))) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7)
     (Real.log q6)) (Real.log q8)) (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q5)))) }) 6 (Tropic.Step.zero Mist.kit) 25 rfl rfl
   have q32 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q29) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q31 q30)
   let q35 : ℝ := Tropic.Op.sub Mist.kit q2 (Tropic.Step.one Mist.kit)
   have q36 := Tropic.Op.leSub Mist.kit q2 (Tropic.Step.one Mist.kit)
   have q39 := @Mist.Abs.div ℂ Complex.instField (World.v w) (X.coord t.base j) (X.coord t.base i)
   have q40 := Tropic.Step.inv_good Mist.kit q4 q6 rfl true false
   have q42 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q5)) (Tropic.Op.leSub Mist.kit q7 q5) (@And.left _ _ (@PV.le_size' _ w _ j))
   have q43 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (X.coord t.base j)
   have q45 := fun (q41 : ¬Tropic.Good Mist.kit true false q5) => Mist.Rule.bridge_np q7 q5 true q42 q41 (And.left q43)
   have q46 := @Iff.mpr (Tropic.Good Mist.kit true false q4) (Tropic.Good Mist.kit true false q5) (Mist.Rule.eq_sign _ _ false (PV.Peak.eq hi)) (Classical.byContradiction q45)
   have q52 := Tropic.Step.inv_good Mist.kit q4 q6 rfl true true
   have q53 := Tropic.Step.inv_good Mist.kit q4 q6 rfl false false
   have q62 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h =>
                                               Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h => Real.log q6))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h =>
     Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 7 (fun h => Real.log q7) fun h => Tropic.Op.add Mist.kit (Real.log q7) (Real.log q6))) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7)
     (Real.log q6)) (Real.log q8)) (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q5)))) }) 9 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7) (Real.log q6))
     (Real.log q8)) 25 rfl rfl
   have q70 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one
   have q76 := fun (q1 : ¬q2 ≤ 1) => have q38 := (fun (q34 : ¬Tropic.Good Mist.kit true false q35) => have q37 := (@Iff.mpr (q2 ≤ 1) (Tropic.Good Mist.kit true true q35) q36 (Tropic.Step.sign_cover _ _ q34) :); (q1 q37 :) :);
     have q50 := (fun (q33 : Tropic.Good Mist.kit false false q7) => have q47 := (Tropic.Step.prod_sign _ _ _ q8 (Tropic.Op.divRow Mist.kit q7 q4) _ _ (Tropic.Step.of_zero Mist.kit q7 true q33) (Iff.mpr q40 q46) :); have q48 := (@Iff.mpr
     (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q8) (Mist.Rule.eq_sign _ _ true q39) q47 :); (Mist.Rule.bridge_np q2 (Tropic.Step.one Mist.kit) false (Classical.byContradiction q38)
     (Tropic.Step.pos_one Mist.kit) q48 :) :); have q58 := (fun (q51 : Tropic.Good Mist.kit false false q6) => have q54 := (Tropic.Step.of_zero Mist.kit q4 true (Iff.mp q53 q51) :); have q55 := (Tropic.Step.prod_sign Mist.kit q7 q6 q8
     (Tropic.Op.divRow Mist.kit q7 q4) false true (And.left q43) (Iff.mpr q52 q54) :); have q56 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q8) (Mist.Rule.eq_sign _ _ true q39) q55 :);
     (Mist.Rule.bridge_np q2 (Tropic.Step.one Mist.kit) false (Classical.byContradiction q38) (Tropic.Step.pos_one Mist.kit) q56 :) :); have q59 := (Tropic.Step.prod_nz Mist.kit q7 q6 q8 (Tropic.Op.divRow Mist.kit q7 q4) q50 q58 :);
     have q60 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q7 q4) q59 :); have q61 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7) (Real.log q6)) (Real.log q8)) false q60 :);
     have q67 := (fun (q63 : Tropic.Good Mist.kit true true q7) => have q64 := (Tropic.Step.prod_sign _ _ _ q8 (Tropic.Op.divRow Mist.kit q7 q4) _ _ q63 (Iff.mpr q40 q46) :); have q65 := (@Iff.mpr (Tropic.Good Mist.kit true true q2)
     (Tropic.Good Mist.kit true true q8) (Mist.Rule.eq_sign _ _ true q39) q64 :); (Mist.Rule.bridge_np q2 (Tropic.Step.one Mist.kit) false (Classical.byContradiction q38) (Tropic.Step.pos_one Mist.kit) q65 :) :);
     have q68 := (Tropic.Lin.ofGood _ _ true q3 true _ _ q26 (Mist.Rule.bridge_lr q7 q5 false q42 q67) :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q62 q61) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 11))) q68 :); have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q14 q70) _ q69 :); have q73 := (fun (q72 : Tropic.Good Mist.kit true true q35) => q1
     (@Iff.mpr _ _ q36 q72) :); have q74 := (Mist.Rule.bridge_s q2 (Tropic.Step.one Mist.kit) false q73 (Tropic.Step.pos_one Mist.kit) :);
     (Tropic.Lin.finish Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h => Real.log q2))
                                      (Tropic.fork Mist.kit 3 (fun h => Real.log q4) (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h => Real.log q6))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Step.zero Mist.kit)
        (Tropic.fork Mist.kit 7 (fun h => Real.log q7) fun h => Tropic.Op.add Mist.kit (Real.log q7) (Real.log q6))) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7) (Real.log q6))
        (Real.log q8)) (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q5)))) }) true q3 true (Tropic.Pack.spot (Nat.pow 25 0)) (@Tropic.spot_intro _ _ 0 _ 25 rfl rfl)
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5))
        (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 5)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 25 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q71) 0 (@Tropic.checked _ _ _ 25 rfl rfl) q74 :)
   exact Classical.byContradiction q76)

/-- Control in affine charts at residual peaks. -/
structure PeakBound (w : World) (R : ℝ) (t : X.Arc σ) : Prop where
  one : 1 ≤ R
  bound {i} : X.Peak w t.base i → ∀ j, Control w R (t.aff i j) (w.loss 2)

namespace PeakBound

lemma pos (h : PeakBound w R t) : 0 < R := one_pos.trans_le h.one

lemma relax (h : PeakBound w R t) (hle : R ≤ S) : PeakBound w S t :=
  ⟨h.one.trans hle, fun hi j => (h.bound hi j).relax h.pos hle⟩

lemma lift (w : World) (x : X) (hR : 1 ≤ R) : PeakBound w R (X.lift x : X.Arc σ) := by
  refine ⟨hR, fun {i} hi j => ?_⟩
  have hc := aff_cc_le hi j
  rw [PV.lift, PV.Inf.map_aff] at hc ⊢
  rw [Algebra.ofId_apply, MvPowerSeries.algebraMap_apply] at hc ⊢
  rw [MvPowerSeries.constantCoeff_C] at hc
  exact (w.gauss_C _ _).mono (by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 := DFunLike.coe (World.v w) (DFunLike.coe (algebraMap ℂ ℂ) (PV.Inf.aff (PV.liftComplex X.toPV x) i j))
                                  have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                  let q4 := World.loss w 2
                                  let q6 : ℝ := Tropic.Op.sub Mist.kit q2 q4
                                  let q9 : ℝ := Tropic.Step.one Mist.kit
                                  have q17 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 q9)
                                  let q18 := Real.log q4
                                  let q19 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) q18
                                  let q20 : ℝ := Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 q9)
                                  let q21 : (Tropic.Basis Mist.kit) := { base := 9610692967, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q19) (Tropic.fork Mist.kit 1 (fun h => q18) fun h =>
                                                                           Real.log q2)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q9)) fun h => Real.log q9)
                                                                           (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit q18 (Real.log q9)) fun h => Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))))) (Tropic.fork Mist.kit 9
                                    (Tropic.fork Mist.kit 7 (fun h => Real.log (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 8 (fun h => Mist.Rule.scale 69314 q9) fun h => q9)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => q20)
                                    fun h => Mist.Rule.scale 69315 q9) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 q9)) fun h =>
                                    Tropic.Op.sub Mist.kit q18 (Real.log (Mist.Rule.nat 2))))) }
                                  have q22 := Tropic.spot_intro Mist.kit q21 10 q20 9610692967 rfl rfl
                                  have q23 := Tropic.spot_intro Mist.kit q21 8 (Mist.Rule.scale 69314 q9) 9610692967 rfl rfl
                                  have q24 := Tropic.spot_intro Mist.kit q21 6 (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) 9610692967 rfl rfl
                                  have q25 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q22 _ _ q23 _ _ q24 q17)
                                  have q26 := Tropic.spot_intro Mist.kit q21 9 q9 9610692967 rfl rfl
                                  have q27 := Tropic.Lin.rscale _ _ _ _ q23 _ _ q26 _ _ (Mist.Rule.scale_row q9 69314)
                                  have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q27 69315) _ (Tropic.Lin.rzTimes _ _ _ q25 69315)
                                  have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 6 _ 9610692967 rfl rfl) _ _ (@Tropic.spot_intro _ _ 7 _ 9610692967 rfl rfl) 1 100000
                                    (@Mist.Rule.scale_row _ 100000))) _ q28
                                  have q30 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q21 _ (@Tropic.Lin.rscale _ q21 _ _ (@Tropic.spot_intro _ q21 11 _ 9610692967 rfl rfl) q9 _ q26 1 69315 (@Mist.Rule.scale_row q9 69315))) 69314
                                  have q31 := Tropic.spot_intro Mist.kit q21 11 (Mist.Rule.scale 69315 q9) 9610692967 rfl rfl
                                  have q32 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 q9)
                                  have q33 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q21 12 _ 9610692967 rfl rfl) _ _ q31 _ _ q24 q32
                                  have q34 := Tropic.Lin.rzPlus _ _ _ q30 _ (Tropic.Lin.rzTimes _ _ _ q33 69314)
                                  have q35 := Tropic.spot_intro Mist.kit q21 7 (Real.log (Mist.Rule.nat 2)) 9610692967 rfl rfl
                                  have q36 := Tropic.spot_intro Mist.kit q21 1 q18 9610692967 rfl rfl
                                  have q37 := Tropic.Op.subRow Mist.kit q18 (Real.log (Mist.Rule.nat 2))
                                  have q38 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q21 13 _ 9610692967 rfl rfl) _ _ q35 _ _ q36 q37
                                  have q39 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q38) 100000
                                  have q40 := Tropic.spot_intro Mist.kit q21 4 (Real.log q9) 9610692967 rfl rfl
                                  have q41 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q21 5 _ 9610692967 rfl rfl) _ _ q40 _ _ q36 (Tropic.Op.subRow Mist.kit q18 (Real.log q9))
                                  have q42 := Tropic.Lin.rzPlus _ _ _ q39 _ (Tropic.Lin.rzTimes _ _ _ q41 100000)
                                  have q43 := Tropic.Lin.rzPlus _ _ _ q29 _ (Tropic.Lin.rzPlus _ _ _ q34 _ q42)
                                  have q44 := Tropic.Step.of_zero Mist.kit (Real.log q9) true Real.log_one
                                  have q45 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 4))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q40 q44) 100000
                                  have q46 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q43) _ q45
                                  have q47 := Tropic.Lin.ofGood _ _ true q20 true _ _ (@Tropic.spot_intro _ q21 12 _ 9610692967 rfl rfl) (@Tropic.Step.sign_cover _ _ Mist.Rule.log_two_upper)
                                  have q48 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 12))) q47 69314
                                  have q50 := Tropic.spot_intro Mist.kit q21 0 q19 9610692967 rfl rfl
                                  have q51 := Tropic.spot_intro Mist.kit q21 2 (Real.log q2) 9610692967 rfl rfl
                                  have q52 := Tropic.Lin.radd _ _ _ _ q50 _ _ q36 _ _ q51 (Tropic.Op.subRow Mist.kit (Real.log q2) q18)
                                  have q53 := Tropic.spot_intro Mist.kit q21 3 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q9)) 9610692967 rfl rfl
                                  have q54 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q9)
                                  have q55 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q53 _ _ q40 _ _ q51 q54) _ (Tropic.Lin.rzNeg _ _ _ q41)
                                  have q56 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q52) _ q55
                                  have q57 := @Iff.mp (q2 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q9)) (Tropic.Op.leSub Mist.kit q2 q9) hc
                                  have q94 := fun (q92 : ¬Tropic.Good Mist.kit true false q9) => Mist.Rule.bridge_np q2 q9 true q57 q92 (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
                                  have q97 := fun (q1 : ¬q2 ≤ q4) => have q8 := (fun (q5 : Tropic.Good Mist.kit true true q6) => have q7 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q6) (Tropic.Op.leSub Mist.kit q2 q4) q5 :);
                                    (q1 q7 :) :); have q15 := (fun (q13 : ¬Tropic.Good Mist.kit true false q6) => have q14 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q6) (Tropic.Op.leSub Mist.kit q2 q4)
                                    (Tropic.Step.sign_cover _ _ q13) :); (q1 q14 :) :); have q85 := (fun (q16 : ¬Tropic.Good Mist.kit true true q2) => have q58 := (Tropic.Lin.ofGood _ _ true q19 true _ _ q53
                                    (Mist.Rule.bridge_lr q2 q9 false q57 q16) :); have q67 := (fun (q49 : ¬(q4 = 2 ∧ ¬Mist.Ultra (World.v w))) => have q59 := (Mist.Rule.bridge_eq _ _ (@Iff.mp _ _ (Tropic.Op.eqSub Mist.kit q4 q9)
                                    (@And.left _ _ (@Tropic.Op.orElim _ _ (World.loss_cases w 2) q49))) :); have q60 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q18 (Real.log q9)) false q59 :);
                                    have q61 := (Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro _ q21 5 _ 9610692967 rfl rfl) q60 :); have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 9610692967 3))) q58 (Tropic.Pack.spot (Nat.pow 9610692967 5)) q61 :); have q63 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q56) _ q62 :);
                                    have q64 := (Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (Tropic.Op.eqSub Mist.kit q4 q9) (@And.left _ _ (@Tropic.Op.orElim _ _ (World.loss_cases w 2) q49))) :);
                                    have q65 := (Mist.Rule.bridge_np q4 q9 false q64 (Tropic.Step.pos_one Mist.kit) :); (Tropic.Lin.finish Mist.kit q21 true q19 true (Tropic.Pack.spot (Nat.pow 9610692967 0)) q50 (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 0)) (Tropic.Pack.spot (Nat.pow 9610692967 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 9610692967 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 3)) (Tropic.Pack.spot (Nat.pow 9610692967 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 9610692967 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 5)) (Tropic.Pack.spot (Nat.pow 9610692967 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 9610692967 1))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 3))) (Tropic.Pack.spot (Nat.pow 9610692967 5)))) q63 0 (@Tropic.checked _ q21 _ 9610692967 rfl rfl)
                                    (Mist.Rule.bridge_s q2 q4 false q8 q65) :) :); have q68 := (@Iff.mp (q4 = 2) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q4 (Mist.Rule.nat 2))) (Tropic.Op.eqSub Mist.kit q4
                                    (Mist.Rule.nat 2)) (And.left (Classical.byContradiction q67)) :); have q69 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q18 (Real.log (Mist.Rule.nat 2))) false
                                    (Mist.Rule.bridge_eq _ _ q68) :); have q70 := (Tropic.Lin.ofGood _ _ _ q20 _ _ _ (@Tropic.spot_intro _ q21 13 _ 9610692967 rfl rfl) q69 :); have q71 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
                                    (Nat.pow 9610692967 13)) q70 100000 :); have q77 := (Mist.Rule.bridge_np q4 (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q68) (Mist.Rule.pos_nat 0) :); have q79 := (fun
                                    (q72 : Tropic.Good Mist.kit true false (Tropic.Op.sub Mist.kit q4 q9)) => have q73 := (Mist.Rule.bridge_l q4 q9 false q72 (Tropic.Step.pos_one Mist.kit) :);
                                    have q74 := (Tropic.Lin.ofGood _ _ true q19 false _ _ (@Tropic.spot_intro _ q21 5 _ 9610692967 rfl rfl) q73 :); have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 9610692967 3))) q58 (Tropic.Pack.spot (Nat.pow 9610692967 5)) q74 :); have q76 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q56) _ q75 :);
                                    (Tropic.Lin.finish Mist.kit q21 true q19 true (Tropic.Pack.spot (Nat.pow 9610692967 0)) q50 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 9610692967 0)) (Tropic.Pack.spot (Nat.pow 9610692967 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 9610692967 3)) (Tropic.Pack.spot (Nat.pow 9610692967 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 9610692967 5)) (Tropic.Pack.spot (Nat.pow 9610692967 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 1))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 9610692967 3))) (Tropic.Pack.spot (Nat.pow 9610692967 5)))) q76 0 (@Tropic.checked _ q21 _ 9610692967 rfl rfl) (Mist.Rule.bridge_s q2 q4 false q8 q77) :) :);
                                    have q80 := (Mist.Rule.bridge_lr q4 q9 false (Tropic.Step.sign_cover _ _ q79) q77 :); have q81 := (Tropic.Lin.ofGood _ _ true q20 true _ _ (@Tropic.spot_intro _ q21 5 _ 9610692967 rfl rfl) q80 :);
                                    have q82 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 5))) q81 100000 :); have q83 := (Tropic.Lin.plus _ _ _ _ _ q48 _ (Tropic.Lin.plus _ _ _ _ _ q71 _ q82) :);
                                    (Tropic.Lin.finish Mist.kit q21 true q20 true (Tropic.Pack.spot (Nat.pow 9610692967 10)) (@Tropic.spot_intro _ _ 10 _ 9610692967 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                    (Nat.pow 9610692967 7)) 100000)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                    (Tropic.Pack.spot (Nat.pow 9610692967 9)) 69314))) 69315) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 10)) (Tropic.Pack.spot
                                    (Nat.pow 9610692967 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 6))))) 69315))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 9)) 69315)))) 69314) (Tropic.Pack.times (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 12)) (Tropic.Pack.spot (Nat.pow 9610692967 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 6)))) 69314)) (Tropic.Pack.plus
                                    (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 13)) (Tropic.Pack.spot (Nat.pow 9610692967 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 9610692967 1))))) 100000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 5)) (Tropic.Pack.spot (Nat.pow 9610692967 4))) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 9610692967 1)))) 100000)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 4))) 100000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 9610692967 12))) 69314) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 13)) 100000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 9610692967 5))) 100000)))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q83) 69314 (@Tropic.checked _ q21 _ 9610692967 rfl rfl) Mist.Rule.log_two_lower :) :); have q87 := (fun
                                    (q12 : ¬Tropic.Good Mist.kit true true q4) => Mist.Rule.bridge_np q2 q4 false (Classical.byContradiction q15) q12 (Classical.byContradiction q85) :); have q89 := (fun (q10 : q4 = 2 ∧ ¬Mist.Ultra
                                    (World.v w)) => have q11 := (@Iff.mp (q4 = 2) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q4 (Mist.Rule.nat 2))) (Tropic.Op.eqSub Mist.kit q4 (Mist.Rule.nat 2)) (And.left q10) :);
                                    (Mist.Rule.bridge_np q4 (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q11) (Mist.Rule.pos_nat 0) (Classical.byContradiction q87) :) :); have q90 := (And.left (Tropic.Op.orElim _ _
                                    (World.loss_cases w 2) q89) :); have q91 := (@Iff.mp (q4 = 1) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q4 q9)) (Tropic.Op.eqSub Mist.kit q4 q9) q90 :);
                                    have q95 := (Mist.Rule.bridge_nn q4 q9 false (Tropic.Step.of_zero _ _ false q91) (Classical.byContradiction q94) :); (Mist.Rule.bridge_pn q2 q4 false q8 q95 (Classical.byContradiction q85) :)
                                  exact Classical.byContradiction q97))

lemma zero (w : World) (hR : 1 ≤ R) : PeakBound w R (0 : X.Arc σ) :=
  lift w 0 hR

variable [Finite σ]

lemma rename [Finite τ] (h : PeakBound w R t) (f : σ → τ) :
    PeakBound w R (t.rename f) :=
  ⟨h.one, fun hi j => by rw [t.rename_aff]; exact (h.bound hi j).rename h.pos f⟩

lemma of_coord (h : ∀ i, Control w R (t.coord i) K)
    (hR : 1 ≤ R) (hK : Enough X w K) : PeakBound w (R * K^6) t := by
  refine ⟨by (set_option backward.isDefEq.respectTransparency false in
              let q2 : ℝ := Tropic.Op.pow Mist.kit K 6
              let q3 : ℝ := Tropic.Op.mul Mist.kit R q2
              let q4 : ℝ := Tropic.Step.one Mist.kit
              let q5 : ℝ := Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q3)
              have q6 := Tropic.spot_intro Mist.kit ({ base := 53, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log R)
                                                         (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q2))
                                                         (Real.log q3)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log q3) fun h => q5) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) (Tropic.fork Mist.kit 8 (fun h =>
                Tropic.Op.sub Mist.kit (Real.log q4) (Real.log R)) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log K)))) }) 2 (Real.log R) 53 rfl rfl
              have q7 := Tropic.spot_intro Mist.kit ({ base := 53, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log R)
                                                         (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q2))
                                                         (Real.log q3)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log q3) fun h => q5) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) (Tropic.fork Mist.kit 8 (fun h =>
                Tropic.Op.sub Mist.kit (Real.log q4) (Real.log R)) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log K)))) }) 0 (Real.log q2) 53 rfl rfl
              have q8 := Tropic.spot_intro Mist.kit ({ base := 53, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log R)
                                                         (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q2))
                                                         (Real.log q3)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log q3) fun h => q5) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) (Tropic.fork Mist.kit 8 (fun h =>
                Tropic.Op.sub Mist.kit (Real.log q4) (Real.log R)) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log K)))) }) 3 (Tropic.Op.add Mist.kit (Real.log R) (Real.log q2)) 53 rfl rfl
              have q9 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log R) (Real.log q2))
              have q10 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 q9)
              have q11 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q2)) (Real.log q3)
              have q12 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 4 _ 53 rfl rfl) _ _ (@Tropic.spot_intro _ _ 5 _ 53 rfl rfl) _ _ q8 q11
              have q13 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 53 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 53 rfl rfl) 1 6 (@Mist.Rule.log_pow K 6)) _ (Tropic.Lin.rzPlus _ _ _ q10 _ q12)
              have q14 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log R)
              have q15 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 8 _ 53 rfl rfl) _ _ q6 _ _ (@Tropic.spot_intro _ _ 7 _ 53 rfl rfl) q14
              have q16 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log K)
              have q17 := Tropic.spot_intro Mist.kit ({ base := 53, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log R)
                                                          (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q2))
                                                          (Real.log q3)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log q3) fun h => q5) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) (Tropic.fork Mist.kit 8 (fun h =>
                Tropic.Op.sub Mist.kit (Real.log q4) (Real.log R)) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log K)))) }) 9 (Tropic.Op.sub Mist.kit (Real.log q4) (Real.log K)) 53 rfl rfl
              have q18 := Tropic.spot_intro Mist.kit ({ base := 53, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log R)
                                                          (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q2))
                                                          (Real.log q3)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log q3) fun h => q5) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) (Tropic.fork Mist.kit 8 (fun h =>
                Tropic.Op.sub Mist.kit (Real.log q4) (Real.log R)) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log K)))) }) 1 (Real.log K) 53 rfl rfl
              have q19 := Tropic.spot_intro Mist.kit ({ base := 53, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log R)
                                                          (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q2))
                                                          (Real.log q3)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log q3) fun h => q5) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) (Tropic.fork Mist.kit 8 (fun h =>
                Tropic.Op.sub Mist.kit (Real.log q4) (Real.log R)) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log K)))) }) 7 (Real.log q4) 53 rfl rfl
              have q20 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.radd _ _ _ _ q17 _ _ q18 _ _ q19 q16) 6
              have q21 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log q3)
              have q22 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 6 q5 53 rfl rfl) _ _ (@Tropic.spot_intro _ _ 5 _ 53 rfl rfl) _ _ q19 q21
              have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q22) _ (Tropic.Lin.rzPlus _ _ _ q15 _ q20)
              have q24 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q13 _ q23)
              have q26 := @Iff.mp (1 ≤ R) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 R)) (Tropic.Op.leSub Mist.kit q4 R) hR
              have q28 := fun (q25 : Tropic.Good Mist.kit false false R) => have q27 := (Mist.Rule.bridge_nn q4 R true q26 (Tropic.Step.of_zero Mist.kit R true q25) :); (Tropic.Step.pos_one _ q27 :)
              have q31 := @Iff.mp (1 ≤ K) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 K)) (Tropic.Op.leSub Mist.kit q4 K) (Enough.one hK)
              have q33 := fun (q29 : Tropic.Good Mist.kit false false q2) => have q30 := (@Iff.mp (Tropic.Good Mist.kit false false q2) (Tropic.Good Mist.kit false false K) (Tropic.Step.pow_zero_link Mist.kit K q2 5 rfl) q29 :);
                have q32 := (Mist.Rule.bridge_nn q4 K true q31 (Tropic.Step.of_zero Mist.kit K true q30) :); (Tropic.Step.pos_one _ q32 :)
              have q34 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz Mist.kit R q2 q3 rfl q28 q33)
              have q35 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q2)) (Real.log q3)) true q34
              have q36 := Tropic.spot_intro Mist.kit ({ base := 53, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log R)
                                                          (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q2))
                                                          (Real.log q3)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log q3) fun h => q5) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) (Tropic.fork Mist.kit 8 (fun h =>
                Tropic.Op.sub Mist.kit (Real.log q4) (Real.log R)) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log K)))) }) 4 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q2)) (Real.log q3)) 53 rfl rfl
              have q37 := Tropic.Lin.plus _ _ _ _ _ q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 4))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q36 q35)
              have q38 := Mist.Rule.bridge_lr q4 K false q31 (Tropic.Step.pos_one Mist.kit)
              have q39 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 9))) (Tropic.Lin.ofGood _ _ true q5 true _ _ q17 q38) 6
              have q40 := Mist.Rule.bridge_lr q4 R false q26 (Tropic.Step.pos_one Mist.kit)
              have q41 := Tropic.spot_intro Mist.kit ({ base := 53, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log R)
                                                          (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q2))
                                                          (Real.log q3)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log q3) fun h => q5) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) (Tropic.fork Mist.kit 8 (fun h =>
                Tropic.Op.sub Mist.kit (Real.log q4) (Real.log R)) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log K)))) }) 8 (Tropic.Op.sub Mist.kit (Real.log q4) (Real.log R)) 53 rfl rfl
              have q42 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 8))) (Tropic.Lin.ofGood _ _ true q5 true _ _ q41 q40) _ q39
              have q43 := Tropic.Step.of_zero Mist.kit (Real.log q4) false Real.log_one
              have q44 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 53 7)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q19 q43) 6
              have q45 := Tropic.Lin.plus _ _ _ _ _ q37 _ (Tropic.Lin.plus _ _ _ _ _ q44 _ q42)
              have q52 := fun (q50 : ¬Tropic.Good Mist.kit true false R) => have q51 := (Mist.Rule.bridge_nn q4 R true q26 (Tropic.Step.sign_cover _ _ q50) :); (Tropic.Step.pos_one _ q51 :)
              have q53 := Tropic.Step.prod_sign Mist.kit R q2 q3 (@Eq.refl ℝ q3) false false (Classical.byContradiction q52) (Tropic.Step.pow_even Mist.kit K q2 3 rfl)
              have q55 := fun (q49 : Tropic.Good Mist.kit true true q3) => Tropic.Step.prod_nz Mist.kit R q2 q3 rfl q28 q33 (Tropic.Step.sign_zero _ _ q53 q49)
              have q57 := fun (q1 : (¬1 ≤ R * K ^ 6 :)) => have q48 := (fun (q46 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q3)) => have q47 := (@Iff.mpr (1 ≤ R * K ^ 6 :) (Tropic.Good Mist.kit true true
                (Tropic.Op.sub Mist.kit q4 q3)) (Tropic.Op.leSub Mist.kit q4 q3) q46 :); (q1 q47 :) :);
                (Tropic.Lin.finish Mist.kit ({ base := 53, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log R)
                                                 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q2)) (Real.log q3))))
                                                 (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log q3) fun h => q5) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
                   (Real.log q4) (Real.log R)) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log K)))) }) true q5 true (Tropic.Pack.spot (Nat.pow 53 6)) (@Tropic.spot_intro _ _ 6 _ 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 53 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 53 1)) 6))) (Tropic.Pack.plus (Tropic.Pack.swap
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 2)) (Tropic.Pack.spot (Nat.pow 53 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 53 4)) (Tropic.Pack.spot (Nat.pow 53 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 6))
                   (Tropic.Pack.spot (Nat.pow 53 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 8)) (Tropic.Pack.spot (Nat.pow 53 2)))
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 7)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 9)) (Tropic.Pack.spot (Nat.pow 53 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 53 7)))) 6)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 4)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 53 7)) 6) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 53 8))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 9))) 6)))) q45 0 (@Tropic.checked _ _ _ 53 rfl rfl) (Mist.Rule.bridge_s q4 q3 false q48 q55) :)
              exact Classical.byContradiction q57), fun {i} hi j => ?_⟩
  refine (h j).ratio (h i) (one_pos.trans_le hR) hK.one (le_refl 1) ?_
    (t.aff_mul_coord hi.ne j) (aff_cc_le hi j) (by (set_option backward.isDefEq.respectTransparency false in
                                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                    let q3 := World.loss w 2
                                                    let q5 : ℝ := Tropic.Op.pow Mist.kit q3 2
                                                    let q6 : ℝ := Tropic.Op.mul Mist.kit q5 K
                                                    let q7 : ℝ := Tropic.Step.one Mist.kit
                                                    let q8 : ℝ := Tropic.Op.mul Mist.kit q6 q7
                                                    let q9 : ℝ := Tropic.Op.pow Mist.kit q8 2
                                                    let q10 : ℝ := Tropic.Op.mul Mist.kit R q9
                                                    let q11 : ℝ := Tropic.Op.pow Mist.kit K 6
                                                    let q12 : ℝ := Tropic.Op.mul Mist.kit R q11
                                                    have q16 := @Iff.mp (1 ≤ R) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 R)) (Tropic.Op.leSub Mist.kit q7 R) hR
                                                    have q18 := fun (q15 : ¬Tropic.Good Mist.kit true false R) => have q17 := (Mist.Rule.bridge_nn q7 R true q16 (Tropic.Step.sign_cover _ _ q15) :); (Tropic.Step.pos_one _ q17 :)
                                                    have q19 := Tropic.Step.prod_sign Mist.kit R q11 q12 (@Eq.refl ℝ q12) false false (Classical.byContradiction q18) (Tropic.Step.pow_even Mist.kit K q11 3 rfl)
                                                    have q20 := Tropic.Step.pow_zero_link Mist.kit q8 q9 1 (@Eq.refl ℝ q9)
                                                    let q24 := Real.log q6
                                                    let q25 := Real.log q10
                                                    let q26 : ℝ := Tropic.Op.sub Mist.kit q25 (Real.log q12)
                                                    have q27 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h =>
                                                                                                Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log K) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log K))
                                                                                                fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log K)) q24))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5
                                                                                                (fun h => q24) fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit q24 (Real.log q7)) (Tropic.fork Mist.kit 8
                                                                                                (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q24 (Real.log q7)) (Real.log q8)) fun h => Real.log q8)))) (Tropic.fork Mist.kit 14
                                                      (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q9) fun h => Real.log R) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q9))
                                                      (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q9)) q25) fun h => q25))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15
                                                      (fun h => Real.log q11) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q11)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R)
                                                      (Real.log q11)) (Real.log q12))) (Tropic.fork Mist.kit 18 (fun h => Real.log q12) (Tropic.fork Mist.kit 19 (fun h => q26) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                                      (Real.log K))))) }) 0 (Real.log q5) 81 rfl rfl
                                                    have q28 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h =>
                                                                                                Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log K) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log K))
                                                                                                fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log K)) q24))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5
                                                                                                (fun h => q24) fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit q24 (Real.log q7)) (Tropic.fork Mist.kit 8
                                                                                                (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q24 (Real.log q7)) (Real.log q8)) fun h => Real.log q8)))) (Tropic.fork Mist.kit 14
                                                      (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q9) fun h => Real.log R) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q9))
                                                      (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q9)) q25) fun h => q25))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15
                                                      (fun h => Real.log q11) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q11)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R)
                                                      (Real.log q11)) (Real.log q12))) (Tropic.fork Mist.kit 18 (fun h => Real.log q12) (Tropic.fork Mist.kit 19 (fun h => q26) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                                      (Real.log K))))) }) 1 (Real.log q3) 81 rfl rfl
                                                    have q29 := Tropic.Lin.rscale _ _ _ _ q27 _ _ q28 _ _ (Mist.Rule.log_pow q3 2)
                                                    have q30 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q29) 2
                                                    have q31 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h =>
                                                                                                Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log K) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log K))
                                                                                                fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log K)) q24))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5
                                                                                                (fun h => q24) fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit q24 (Real.log q7)) (Tropic.fork Mist.kit 8
                                                                                                (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q24 (Real.log q7)) (Real.log q8)) fun h => Real.log q8)))) (Tropic.fork Mist.kit 14
                                                      (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q9) fun h => Real.log R) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q9))
                                                      (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q9)) q25) fun h => q25))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15
                                                      (fun h => Real.log q11) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q11)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R)
                                                      (Real.log q11)) (Real.log q12))) (Tropic.fork Mist.kit 18 (fun h => Real.log q12) (Tropic.fork Mist.kit 19 (fun h => q26) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                                      (Real.log K))))) }) 4 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log K)) q24) 81 rfl rfl
                                                    have q32 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h =>
                                                                                                Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log K) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log K))
                                                                                                fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log K)) q24))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5
                                                                                                (fun h => q24) fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit q24 (Real.log q7)) (Tropic.fork Mist.kit 8
                                                                                                (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q24 (Real.log q7)) (Real.log q8)) fun h => Real.log q8)))) (Tropic.fork Mist.kit 14
                                                      (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q9) fun h => Real.log R) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q9))
                                                      (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q9)) q25) fun h => q25))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15
                                                      (fun h => Real.log q11) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q11)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R)
                                                      (Real.log q11)) (Real.log q12))) (Tropic.fork Mist.kit 18 (fun h => Real.log q12) (Tropic.fork Mist.kit 19 (fun h => q26) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                                      (Real.log K))))) }) 5 q24 81 rfl rfl
                                                    have q33 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h =>
                                                                                                Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log K) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log K))
                                                                                                fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log K)) q24))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5
                                                                                                (fun h => q24) fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit q24 (Real.log q7)) (Tropic.fork Mist.kit 8
                                                                                                (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q24 (Real.log q7)) (Real.log q8)) fun h => Real.log q8)))) (Tropic.fork Mist.kit 14
                                                      (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q9) fun h => Real.log R) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q9))
                                                      (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q9)) q25) fun h => q25))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15
                                                      (fun h => Real.log q11) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q11)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R)
                                                      (Real.log q11)) (Real.log q12))) (Tropic.fork Mist.kit 18 (fun h => Real.log q12) (Tropic.fork Mist.kit 19 (fun h => q26) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                                      (Real.log K))))) }) 3 (Tropic.Op.add Mist.kit (Real.log q5) (Real.log K)) 81 rfl rfl
                                                    have q34 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log K)) q24
                                                    have q35 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q31 _ _ q32 _ _ q33 q34)
                                                    have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.radd _ _ _ _ q27 _ _ (@Tropic.spot_intro _ _ 2 _ 81 rfl rfl) _ _
                                                      (@Tropic.spot_intro _ _ 3 _ 81 rfl rfl) rfl) 2) _ (Tropic.Lin.rzTimes _ _ _ q35 2)
                                                    have q37 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h =>
                                                                                                Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log K) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log K))
                                                                                                fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log K)) q24))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5
                                                                                                (fun h => q24) fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit q24 (Real.log q7)) (Tropic.fork Mist.kit 8
                                                                                                (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q24 (Real.log q7)) (Real.log q8)) fun h => Real.log q8)))) (Tropic.fork Mist.kit 14
                                                      (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q9) fun h => Real.log R) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q9))
                                                      (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q9)) q25) fun h => q25))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15
                                                      (fun h => Real.log q11) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q11)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R)
                                                      (Real.log q11)) (Real.log q12))) (Tropic.fork Mist.kit 18 (fun h => Real.log q12) (Tropic.fork Mist.kit 19 (fun h => q26) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                                      (Real.log K))))) }) 8 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q24 (Real.log q7)) (Real.log q8)) 81 rfl rfl
                                                    have q38 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h =>
                                                                                                Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log K) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log K))
                                                                                                fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log K)) q24))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5
                                                                                                (fun h => q24) fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit q24 (Real.log q7)) (Tropic.fork Mist.kit 8
                                                                                                (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q24 (Real.log q7)) (Real.log q8)) fun h => Real.log q8)))) (Tropic.fork Mist.kit 14
                                                      (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q9) fun h => Real.log R) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q9))
                                                      (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q9)) q25) fun h => q25))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15
                                                      (fun h => Real.log q11) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q11)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R)
                                                      (Real.log q11)) (Real.log q12))) (Tropic.fork Mist.kit 18 (fun h => Real.log q12) (Tropic.fork Mist.kit 19 (fun h => q26) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                                      (Real.log K))))) }) 9 (Real.log q8) 81 rfl rfl
                                                    have q39 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h =>
                                                                                                Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log K) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log K))
                                                                                                fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log K)) q24))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5
                                                                                                (fun h => q24) fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit q24 (Real.log q7)) (Tropic.fork Mist.kit 8
                                                                                                (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q24 (Real.log q7)) (Real.log q8)) fun h => Real.log q8)))) (Tropic.fork Mist.kit 14
                                                      (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q9) fun h => Real.log R) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q9))
                                                      (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q9)) q25) fun h => q25))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15
                                                      (fun h => Real.log q11) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q11)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R)
                                                      (Real.log q11)) (Real.log q12))) (Tropic.fork Mist.kit 18 (fun h => Real.log q12) (Tropic.fork Mist.kit 19 (fun h => q26) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                                      (Real.log K))))) }) 7 (Tropic.Op.add Mist.kit q24 (Real.log q7)) 81 rfl rfl
                                                    have q40 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q24 (Real.log q7)) (Real.log q8)
                                                    have q41 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q37 _ _ q38 _ _ q39 q40)
                                                    have q42 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q41 2) _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 10 _ 81 rfl rfl) _ _ q38 1 2
                                                      (@Mist.Rule.log_pow q8 2)))
                                                    have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.radd _ _ q24 _ q32 _ _ (@Tropic.spot_intro _ _ 6 _ 81 rfl rfl) _ _
                                                      (@Tropic.spot_intro _ _ 7 _ 81 rfl rfl) rfl) 2) _ q42
                                                    have q44 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q30 _ q36) _ q43
                                                    have q45 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h =>
                                                                                                Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log K) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log K))
                                                                                                fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log K)) q24))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5
                                                                                                (fun h => q24) fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit q24 (Real.log q7)) (Tropic.fork Mist.kit 8
                                                                                                (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q24 (Real.log q7)) (Real.log q8)) fun h => Real.log q8)))) (Tropic.fork Mist.kit 14
                                                      (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q9) fun h => Real.log R) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q9))
                                                      (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q9)) q25) fun h => q25))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15
                                                      (fun h => Real.log q11) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q11)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R)
                                                      (Real.log q11)) (Real.log q12))) (Tropic.fork Mist.kit 18 (fun h => Real.log q12) (Tropic.fork Mist.kit 19 (fun h => q26) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                                      (Real.log K))))) }) 13 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q9)) q25) 81 rfl rfl
                                                    have q46 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h =>
                                                                                                Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log K) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log K))
                                                                                                fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log K)) q24))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5
                                                                                                (fun h => q24) fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit q24 (Real.log q7)) (Tropic.fork Mist.kit 8
                                                                                                (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q24 (Real.log q7)) (Real.log q8)) fun h => Real.log q8)))) (Tropic.fork Mist.kit 14
                                                      (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q9) fun h => Real.log R) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q9))
                                                      (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q9)) q25) fun h => q25))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15
                                                      (fun h => Real.log q11) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q11)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R)
                                                      (Real.log q11)) (Real.log q12))) (Tropic.fork Mist.kit 18 (fun h => Real.log q12) (Tropic.fork Mist.kit 19 (fun h => q26) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                                      (Real.log K))))) }) 14 q25 81 rfl rfl
                                                    have q47 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h =>
                                                                                                Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log K) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log K))
                                                                                                fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log K)) q24))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5
                                                                                                (fun h => q24) fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit q24 (Real.log q7)) (Tropic.fork Mist.kit 8
                                                                                                (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q24 (Real.log q7)) (Real.log q8)) fun h => Real.log q8)))) (Tropic.fork Mist.kit 14
                                                      (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q9) fun h => Real.log R) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q9))
                                                      (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q9)) q25) fun h => q25))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15
                                                      (fun h => Real.log q11) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q11)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R)
                                                      (Real.log q11)) (Real.log q12))) (Tropic.fork Mist.kit 18 (fun h => Real.log q12) (Tropic.fork Mist.kit 19 (fun h => q26) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                                      (Real.log K))))) }) 12 (Tropic.Op.add Mist.kit (Real.log R) (Real.log q9)) 81 rfl rfl
                                                    have q48 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q9)) q25
                                                    have q49 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q45 _ _ q46 _ _ q47 q48)
                                                    have q50 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h =>
                                                                                                Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log K) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log K))
                                                                                                fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log K)) q24))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5
                                                                                                (fun h => q24) fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit q24 (Real.log q7)) (Tropic.fork Mist.kit 8
                                                                                                (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q24 (Real.log q7)) (Real.log q8)) fun h => Real.log q8)))) (Tropic.fork Mist.kit 14
                                                      (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q9) fun h => Real.log R) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q9))
                                                      (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q9)) q25) fun h => q25))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15
                                                      (fun h => Real.log q11) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q11)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R)
                                                      (Real.log q11)) (Real.log q12))) (Tropic.fork Mist.kit 18 (fun h => Real.log q12) (Tropic.fork Mist.kit 19 (fun h => q26) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                                      (Real.log K))))) }) 15 (Real.log q11) 81 rfl rfl
                                                    have q51 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h =>
                                                                                                Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log K) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log K))
                                                                                                fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log K)) q24))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5
                                                                                                (fun h => q24) fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit q24 (Real.log q7)) (Tropic.fork Mist.kit 8
                                                                                                (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q24 (Real.log q7)) (Real.log q8)) fun h => Real.log q8)))) (Tropic.fork Mist.kit 14
                                                      (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q9) fun h => Real.log R) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q9))
                                                      (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q9)) q25) fun h => q25))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15
                                                      (fun h => Real.log q11) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q11)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R)
                                                      (Real.log q11)) (Real.log q12))) (Tropic.fork Mist.kit 18 (fun h => Real.log q12) (Tropic.fork Mist.kit 19 (fun h => q26) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                                      (Real.log K))))) }) 2 (Real.log K) 81 rfl rfl
                                                    have q52 := Tropic.Lin.rscale _ _ _ _ q50 _ _ q51 _ _ (Mist.Rule.log_pow K 6)
                                                    have q53 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 11 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ _ 10 _ 81 rfl rfl) _ _
                                                      (@Tropic.spot_intro _ _ 12 _ 81 rfl rfl) rfl) _ (Tropic.Lin.rzPlus _ _ _ q49 _ q52)
                                                    have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 11 _ 81 rfl rfl) _ _ q50 _ _ (@Tropic.spot_intro _ _ 16 _ 81 rfl rfl) rfl)) _
                                                      (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 17 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ _ 18 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ _ 16 _ 81 rfl rfl) (@Tropic.Op.subRow _ _ _))
                                                    have q55 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 19 q26 81 rfl rfl) _ _ (@Tropic.spot_intro _ _ 18 _ 81 rfl rfl) _ _ q46 (Tropic.Op.subRow Mist.kit q25 (Real.log q12))
                                                    have q56 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log K)
                                                    have q57 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 20 _ 81 rfl rfl) _ _ q51 _ _ q28 q56
                                                    have q58 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q55) _ (Tropic.Lin.rzTimes _ _ _ q57 4)
                                                    have q59 := Tropic.Lin.rzPlus _ _ _ q53 _ (Tropic.Lin.rzPlus _ _ _ q54 _ q58)
                                                    have q60 := Tropic.Lin.ofZero _ _ true q26 _ (Tropic.Lin.rzPlus _ _ _ q44 _ q59)
                                                    have q68 := Tropic.Step.of_zero Mist.kit (Real.log q7) true Real.log_one
                                                    have q69 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h =>
                                                                                                Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log K) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log K))
                                                                                                fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log K)) q24))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5
                                                                                                (fun h => q24) fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit q24 (Real.log q7)) (Tropic.fork Mist.kit 8
                                                                                                (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q24 (Real.log q7)) (Real.log q8)) fun h => Real.log q8)))) (Tropic.fork Mist.kit 14
                                                      (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q9) fun h => Real.log R) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q9))
                                                      (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q9)) q25) fun h => q25))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15
                                                      (fun h => Real.log q11) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q11)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R)
                                                      (Real.log q11)) (Real.log q12))) (Tropic.fork Mist.kit 18 (fun h => Real.log q12) (Tropic.fork Mist.kit 19 (fun h => q26) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                                      (Real.log K))))) }) 6 (Real.log q7) 81 rfl rfl
                                                    have q70 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 6))) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q69 q68) 2
                                                    have q95 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h =>
                                                                                                Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log K) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log K))
                                                                                                fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log K)) q24))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5
                                                                                                (fun h => q24) fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit q24 (Real.log q7)) (Tropic.fork Mist.kit 8
                                                                                                (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q24 (Real.log q7)) (Real.log q8)) fun h => Real.log q8)))) (Tropic.fork Mist.kit 14
                                                      (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q9) fun h => Real.log R) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q9))
                                                      (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q9)) q25) fun h => q25))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15
                                                      (fun h => Real.log q11) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q11)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R)
                                                      (Real.log q11)) (Real.log q12))) (Tropic.fork Mist.kit 18 (fun h => Real.log q12) (Tropic.fork Mist.kit 19 (fun h => q26) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                                      (Real.log K))))) }) 17 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q11)) (Real.log q12)) 81 rfl rfl
                                                    have q96 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 K)) (Tropic.Op.leSub Mist.kit q3 K) (Enough.loss hK)
                                                    have q97 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h =>
                                                                                                Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log K) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log K))
                                                                                                fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log K)) q24))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5
                                                                                                (fun h => q24) fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit q24 (Real.log q7)) (Tropic.fork Mist.kit 8
                                                                                                (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q24 (Real.log q7)) (Real.log q8)) fun h => Real.log q8)))) (Tropic.fork Mist.kit 14
                                                      (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q9) fun h => Real.log R) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q9))
                                                      (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q9)) q25) fun h => q25))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15
                                                      (fun h => Real.log q11) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q11)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R)
                                                      (Real.log q11)) (Real.log q12))) (Tropic.fork Mist.kit 18 (fun h => Real.log q12) (Tropic.fork Mist.kit 19 (fun h => q26) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                                      (Real.log K))))) }) 20 (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)) 81 rfl rfl
                                                    have q113 := fun (q111 : ¬Tropic.Good Mist.kit true false q7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q111)
                                                    have q121 := fun (q1 : (¬R * (q3 ^ 2 * K * 1) ^ 2 ≤ R * K ^ 6 :)) => have q14 := (fun (q4 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q12)) => have q13 := (@Iff.mpr
                                                      (R * (q3 ^ 2 * K * 1) ^ 2 ≤ R * K ^ 6 :) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q12)) (Tropic.Op.leSub Mist.kit q10 q12) q4 :); (q1 q13 :) :); have q65 := (fun
                                                      (q61 : Tropic.Good Mist.kit false false q6) => have q62 := (Tropic.Step.prod_left Mist.kit q6 q7 q8 (@Eq.refl ℝ q8) q61 :); have q63 := (@Iff.mpr (Tropic.Good Mist.kit false false q9)
                                                      (Tropic.Good Mist.kit false false q8) q20 q62 :); have q64 := (Tropic.Step.prod_sign _ _ _ q10 rfl _ _ (Classical.byContradiction q18) (Tropic.Step.of_zero Mist.kit q9 true q63) :);
                                                      (Mist.Rule.bridge_pn q10 q12 false q14 q19 q64 :) :); have q66 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log K)) q24) false
                                                      (Mist.Rule.log_mul _ _ _ rfl q65) :); have q67 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 81 4)) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q31 q66) 2 :);
                                                      have q71 := (Tropic.Lin.plus _ _ _ _ _ q60 _ (Tropic.Lin.plus _ _ _ _ _ q67 _ q70) :); have q75 := (fun (q72 : Tropic.Good Mist.kit false false q8) => have q73 := (@Iff.mpr
                                                      (Tropic.Good Mist.kit false false q9) (Tropic.Good Mist.kit false false q8) q20 q72 :); have q74 := (Tropic.Step.prod_sign _ _ _ q10 rfl _ _ (Classical.byContradiction q18)
                                                      (Tropic.Step.of_zero Mist.kit q9 true q73) :); (Mist.Rule.bridge_pn q10 q12 false q14 q19 q74 :) :); have q76 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit
                                                      (Tropic.Op.add Mist.kit q24 (Real.log q7)) (Real.log q8)) false (Mist.Rule.log_mul _ _ _ rfl q75) :); have q77 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 81 8))
                                                      (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q37 q76) 2 :); have q80 := (fun (q78 : Tropic.Good Mist.kit false false q10) => Mist.Rule.bridge_pn q10 q12 false q14 q19
                                                      (Tropic.Step.of_zero Mist.kit q10 true q78) :); have q81 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q9)) q25) false
                                                      (Mist.Rule.log_mul _ _ _ rfl q80) :); have q82 := (Tropic.Lin.plus _ _ _ _ _ q77 (Tropic.Pack.spot (Nat.pow 81 13)) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q45 q81) :); have q85 := (fun
                                                      (q83 : Tropic.Good Mist.kit false false R) => have q84 := (Tropic.Step.of_zero Mist.kit q10 true (Tropic.Step.prod_left Mist.kit R q9 q10 rfl q83) :);
                                                      (Mist.Rule.bridge_pn q10 q12 false q14 q19 q84 :) :); have q92 := (fun (q86 : Tropic.Good Mist.kit false false q11) => have q87 := (@Iff.mp (Tropic.Good Mist.kit false false q11)
                                                      (Tropic.Good Mist.kit false false K) (Tropic.Step.pow_zero_link Mist.kit K q11 5 rfl) q86 :); have q88 := (Tropic.Step.prod_right Mist.kit q5 K q6 (@Eq.refl ℝ q6) q87 :);
                                                      have q89 := (Tropic.Step.prod_left Mist.kit q6 q7 q8 (@Eq.refl ℝ q8) q88 :); have q90 := (@Iff.mpr (Tropic.Good Mist.kit false false q9) (Tropic.Good Mist.kit false false q8) q20 q89 :);
                                                      have q91 := (Tropic.Step.prod_sign _ _ _ q10 rfl _ _ (Classical.byContradiction q18) (Tropic.Step.of_zero Mist.kit q9 true q90) :); (Mist.Rule.bridge_pn q10 q12 false q14 q19 q91 :) :);
                                                      have q93 := (Tropic.Step.prod_nz Mist.kit R q11 q12 rfl q85 q92 :); have q94 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q11))
                                                      (Real.log q12)) true (Mist.Rule.log_mul _ _ _ rfl q93) :); have q104 := (fun (q102 : Tropic.Good Mist.kit true true q12) => Tropic.Step.prod_nz Mist.kit R q11 q12 rfl q85 q92
                                                      (Tropic.Step.sign_zero _ _ q19 q102) :); have q106 := (fun (q23 : ¬Tropic.Good Mist.kit true true q3) => have q98 := (Tropic.Lin.ofGood _ _ true q26 true _ _ q97
                                                      (Mist.Rule.bridge_lr q3 K false q96 q23) :); have q99 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 20))) q98 4 :); have q100 := (Tropic.Lin.plus _ _ _ _
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 17))) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q95 q94) _ q99 :); have q101 := (Tropic.Lin.plus _ _ _ _ _ q71 _
                                                      (Tropic.Lin.plus _ _ _ _ _ q82 _ q100) :); (Tropic.Lin.finish Mist.kit
                                                      ({ base := 81, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2
                                                           (fun h => Real.log K) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log K)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5)
                                                           (Real.log K)) q24))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q24) fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit q24 (Real.log q7))
                                                           (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q24 (Real.log q7)) (Real.log q8)) fun h => Real.log q8)))) (Tropic.fork Mist.kit 14
                                                      (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q9) fun h => Real.log R) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q9))
                                                      (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q9)) q25) fun h => q25))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15
                                                      (fun h => Real.log q11) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q11)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R)
                                                      (Real.log q11)) (Real.log q12))) (Tropic.fork Mist.kit 18 (fun h => Real.log q12) (Tropic.fork Mist.kit 19 (fun h => q26) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                                      (Real.log K))))) }) true q26 true (Tropic.Pack.spot (Nat.pow 81 19)) (@Tropic.spot_intro _ _ 19 _ 81 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 81 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                      (Nat.pow 81 1)) 2)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 0)) (Tropic.Pack.spot (Nat.pow 81 2))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 81 3)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 4)) (Tropic.Pack.spot (Nat.pow 81 5)))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 3))))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 5)) (Tropic.Pack.spot
                                                      (Nat.pow 81 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 7)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                      (Nat.pow 81 8)) (Tropic.Pack.spot (Nat.pow 81 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 7))))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                      (Nat.pow 81 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 81 9)) 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.spot (Nat.pow 81 11)) (Tropic.Pack.spot (Nat.pow 81 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 13)) (Tropic.Pack.spot (Nat.pow 81 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 12))))) (Tropic.Pack.plus (Tropic.Pack.times
                                                      (Tropic.Pack.spot (Nat.pow 81 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 81 2)) 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 11)) (Tropic.Pack.spot (Nat.pow 81 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 16))))) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 17)) (Tropic.Pack.spot (Nat.pow 81 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 16))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 19)) (Tropic.Pack.spot (Nat.pow 81 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 14))))) (Tropic.Pack.times
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 20)) (Tropic.Pack.spot (Nat.pow 81 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 1)))) 4))))) (Tropic.Pack.plus
                                                      (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 81 4)) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 6))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 81 8)) 2) (Tropic.Pack.spot (Nat.pow 81 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 17))) (Tropic.Pack.times
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 20))) 4)))) q101 0 (@Tropic.checked _ _ _ 81 rfl rfl) (Mist.Rule.bridge_s q10 q12 false q14 q104) :) :); have q108 := (fun
                                                      (q21 : q3 = 2 ∧ ¬Mist.Ultra (World.v w)) => have q22 := (@Iff.mp (q3 = 2) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 (Mist.Rule.nat 2))) (Tropic.Op.eqSub Mist.kit q3
                                                      (Mist.Rule.nat 2)) (And.left q21) :); (Mist.Rule.bridge_np q3 (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q22) (Mist.Rule.pos_nat 0) (Classical.byContradiction q106) :) :);
                                                      have q109 := (And.left (Tropic.Op.orElim _ _ (World.loss_cases w 2) q108) :); have q110 := (@Iff.mp (q3 = 1) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 q7))
                                                      (Tropic.Op.eqSub Mist.kit q3 q7) q109 :); have q114 := (Mist.Rule.bridge_nn q3 q7 false (Tropic.Step.of_zero _ _ false q110) (Classical.byContradiction q113) :);
                                                      have q115 := (Tropic.Step.sign_zero Mist.kit q3 q114 (Classical.byContradiction q106) :); have q116 := (@Iff.mpr (Tropic.Good Mist.kit false false q5)
                                                      (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q5 1 rfl) q115 :); have q117 := (Tropic.Step.prod_left Mist.kit q5 K q6 (@Eq.refl ℝ q6) q116 :);
                                                      have q118 := (Tropic.Step.prod_left Mist.kit q6 q7 q8 (@Eq.refl ℝ q8) q117 :); have q119 := (@Iff.mpr (Tropic.Good Mist.kit false false q9)
                                                      (Tropic.Good Mist.kit false false q8) q20 q118 :); have q120 := (Tropic.Step.prod_sign _ _ _ q10 rfl _ _ (Classical.byContradiction q18) (Tropic.Step.of_zero Mist.kit q9 true q119) :);
                                                      (Mist.Rule.bridge_pn q10 q12 false q14 q19 q120 :)
                                                    exact Classical.byContradiction q121))
  rw [inv_one, t.constantCoeff_coord, hi.eq]
  exact X.one_le_size w _

end PeakBound

end SAV.MX
