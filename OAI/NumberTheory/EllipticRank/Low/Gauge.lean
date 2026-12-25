-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Low.Auction

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable
namespace Booth

variable (b : Booth) {a c : b.W}

theorem offered (u : b.C.Zone a) {v : b.C.Zone a} {x} (h : b.Bid v x) :
    b.ht u ≤ x + b.τ * rink u v :=
  let ⟨_,cheap,e,s⟩ := h
  (b.ht_le u cheap e).trans (add_le_add (Tune.clip_le_of (b.total_nonneg _) s) le_rfl)

theorem below (u : b.C.Zone a) : b.ht u < b.limit a := by
  have bot : b.Bid (⊥ : b.C.Zone a) 0 := ⟨_,b.s.spool.cheap_bot,Screens.bot, by
    rw [total_bot]; exact b.t.zero⟩
  apply (b.offered u bot).trans_lt
  rw [zero_add,rink,Zone.leak_bot,Zone.bot_leak,add_zero]
  exact (mul_le_mul_of_nonneg_left (Zone.dim_mono (Spool.roof_all u))
    b.τ_nonneg).trans_lt (lt_add_of_pos_right _ zero_lt_one)

abbrev pool : Pool b.bar b.τ b.pct where
  Bid := b.Bid
  ht := b.ht
  legal_ht := b.legal_ht
  lip_nn := b.τ_nonneg
  pct_nn := b.pct_nonneg
  minimum u :=
    let ⟨V,v,cheap,e,w⟩ := b.sold u
    have h : b.cost V < b.limit _ :=
      (le_add_of_nonneg_right (mul_nonneg b.τ_nonneg (rink_nonneg u v))).trans_lt
        (w.ge.trans_lt (b.below u))
    ⟨v, b.cost V, ⟨V,cheap,e,Tune.clip_span (b.total_nonneg _) h⟩,w⟩
  offered := b.offered
  nonneg := b.bid_nonneg
  prod := b.bid_prod
  grade := b.bid_grade

abbrev gauge : QGauge b.L b.P b.labels b.d b.reel.sig :=
  b.pool.gauge (max b.pct (b.L.res b.L.v)⁻¹) (le_max_left ..) (by
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) b.τ_nonneg)
    rw [τ,mul_comm (factor _),← mul_assoc,inv_mul_cancel₀ b.v_pos.ne',one_mul])

theorem ht_vs (U : Film b.cold a) (hU : b.s.spool.Cheap U)
    {u : b.C.Zone a} (e : Screens U u) :
    (b.gauge.ht u).val ≤ₐ[b.L.v] (b.total U / b.t.unit).val := by
  have h := b.ht_le u hU e
  rw [ask,rink_self,mul_zero,add_zero] at h
  exact le_trans' h (Tune.clip_le (b.total_nonneg _))
where
  le_trans' {x y : b.L.R} {z : ℝˢ} (h : x ≤ y)
      (k : y.val ≤ₐ[b.L.v] z) : x.val ≤ₐ[b.L.v] z := by (set_option backward.isDefEq.respectTransparency false in
                                                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                         let q5 := max (Scale.R.val x - z) 0
                                                         let q6 := Tropic.Step.zero q4
                                                         let q7 := Tropic.Op.sub q4 q5 q6
                                                         let q8 : (Tropic.Basis q4) := { base := 25, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => max (Scale.R.val y - z) 0) (Tropic.fork q4 1 (fun h =>
                                                                                           Tropic.Step.one q4) fun h => q5)) (Tropic.fork q4 3 (fun h => q7) (Tropic.fork q4 4 (fun h => Scale.R.val x - z) fun h => z))) (Tropic.fork q4 8
                                                           (Tropic.fork q4 6 (fun h => Scale.R.val x) (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 q5 (Scale.R.val x - z)) fun h => q6)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h =>
                                                           Tropic.Op.sub q4 (Scale.R.val x) (Scale.R.val y)) fun h => Scale.R.val y) (Tropic.fork q4 11 (fun h => Scale.R.val y - z) fun h => Tropic.Op.sub q4 (max (Scale.R.val y - z) 0)
                                                           (Scale.R.val y - z)))) }
                                                         have q9 := Tropic.spot_intro q4 q8 7 (Tropic.Op.sub q4 q5 (Scale.R.val x - z)) 25 rfl rfl
                                                         have q10 := Tropic.spot_intro q4 q8 4 (Scale.R.val x - z) 25 rfl rfl
                                                         have q11 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ (Tropic.spot_intro q4 q8 2 q5 25 rfl rfl) (Tropic.Op.subRow q4 q5 (Scale.R.val x - z))
                                                         have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 3 q7 25 rfl rfl) _ _ (Tropic.spot_intro q4 q8 8 q6 25 rfl rfl) _ _ (Tropic.spot_intro q4 q8 2 q5 25 rfl rfl)
                                                           (Tropic.Op.subRow q4 q5 q6)
                                                         have q13 := Tropic.Lin.rzPlus _ _ _ q11 _ (Tropic.Lin.rzNeg _ _ _ q12)
                                                         have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 4 _ 25 rfl rfl) z _ (@Tropic.spot_intro q4 _ 5 z 25 rfl rfl) _ _
                                                           (@Tropic.spot_intro q4 _ 6 _ 25 rfl rfl) (@Tropic.Op.subRow q4 _ z))) _ q13
                                                         have q15 := Tropic.spot_intro q4 q8 9 (Tropic.Op.sub q4 (Scale.R.val x) (Scale.R.val y)) 25 rfl rfl
                                                         have q16 := Tropic.spot_intro q4 q8 10 (Scale.R.val y) 25 rfl rfl
                                                         have q17 := Tropic.spot_intro q4 q8 6 (Scale.R.val x) 25 rfl rfl
                                                         have q18 := Tropic.Op.subRow q4 (Scale.R.val x) (Scale.R.val y)
                                                         have q19 := Tropic.spot_intro q4 q8 11 (Scale.R.val y - z) 25 rfl rfl
                                                         have q20 := Tropic.Lin.radd _ _ _ _ q19 _ _ (Tropic.spot_intro q4 q8 5 z 25 rfl rfl) _ _ q16 (Tropic.Op.subRow q4 (Scale.R.val y) z)
                                                         have q21 := Tropic.Lin.rzPlus _ _ _ q20 _ (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 _ _ (@Tropic.spot_intro q4 q8 12 _ 25 rfl rfl) _ _ q19 _ _
                                                           (@Tropic.spot_intro q4 q8 0 _ 25 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
                                                         have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q17 q18) _ q21
                                                         have q23 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q22)
                                                         have q24 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q6)
                                                         have q25 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q4 q8 8 q6 25 rfl rfl) q24
                                                         let q28 := Tropic.Step.two q4
                                                         have q31 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v b.L) (Tropic.Step.one q4) (max (Scale.R.val y - z) 0)) (@Iff.refl _) k
                                                         have q33 := Tropic.Lin.ofGood _ _ false q5 false _ _ (Tropic.spot_intro q4 q8 8 q6 25 rfl rfl) rfl
                                                         have q37 := Tropic.checked q4 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot
                                                           (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.swap
                                                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 2)) 1))) 25 rfl rfl
                                                         have q44 := Tropic.Op.leSub q4 (Scale.R.val x) (Scale.R.val y)
                                                         have q45 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Scale.R.val x) (Scale.R.val y))) q44 (Iff.mp (@RTrop.le b.L x y) h)
                                                         have q46 := Tropic.spot_intro q4 q8 0 (max (Scale.R.val y - z) 0) 25 rfl rfl
                                                         have q47 := Tropic.Lin.ofGood _ _ true q7 false _ _ (@Tropic.spot_intro q4 q8 12 _ 25 rfl rfl) (Tropic.Op.maxX q4 (Scale.R.val y - z) q6)
                                                         have q59 := Tropic.spot_intro q4 q8 1 (Tropic.Step.one q4) 25 rfl rfl
                                                         have q62 := Tropic.checked q4 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3))
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))))) 25 rfl rfl
                                                         have q64 := fun (q1 : ¬AlmostLE (Scale.v b.L) (Scale.R.val x) z) => have q30 := (fun (q29 : ¬Tropic.Cmp q4 (Scale.v b.L) (Tropic.Step.one q4) q5) => q1 (@Iff.mpr _ _
                                                           (@Iff.refl _) q29) :); have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q31) :); have q39 := (fun
                                                           (q27 : ¬Tropic.Cmp q4 q28 q5 q7) => have q34 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q8 3 q7 25 rfl rfl) q27 :); have q35 := (Tropic.Lin.plus _ _ _ _
                                                           (Tropic.Pack.spot (Nat.pow 25 8)) q33 (Tropic.Pack.spot (Nat.pow 25 3)) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q8 _ q5 _
                                                           (Tropic.Lin.rzNeg _ _ _ q12)) _ q35 :); (Tropic.Lin.finish q4 q8 false q5 false (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q4 q8 2 q5 25 rfl rfl) (Tropic.Pack.plus
                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))))
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 3)))) q36 0 q37 q32 :) :); have q41 := (fun (q26 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 q5
                                                           (Scale.R.val x - z))) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) q32 (Tropic.Op.maxComp q4 (Scale.R.val x - z) q6 q26) :);
                                                           have q42 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q41) :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 8)) q25 (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q9 q42) :); have q54 := (fun (q51 : Tropic.Good q4 true true q7) => have q52 := (Tropic.Step.sign_zero _ q7
                                                           (Tropic.Op.maxY q4 (Scale.R.val x - z) q6) q51 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) q32 q52 :) :); have q56 := (fun (q2 : ¬Tropic.Promo q4 true q7 (max
                                                           (Scale.R.val y - z) 0)) => have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q46 q2) (Tropic.Pack.spot
                                                           (Nat.pow 25 12)) q47 :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q15 q45) _ q48 :);
                                                           have q50 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q23 _ q43) _ q49 :); (Tropic.Lin.finish q4 q8 true q7 true (Tropic.Pack.spot (Nat.pow 25 3))
                                                           (@Tropic.spot_intro q4 _ 3 q7 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8))
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 25 0))) (Tropic.Pack.spot (Nat.pow 25 12))))) q50 0 (@Tropic.checked q4 q8 _ 25 rfl rfl) q54 :) :); have q57 := (Tropic.Step.promo_cmp _ _ _ _
                                                           (Classical.byContradiction q56) :); have q58 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) q32 :); have q60 := (Tropic.Mag.weak _ _ _ _ _ _ q59 _ _
                                                           (Tropic.spot_intro q4 q8 2 q5 25 rfl rfl) (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q31) (Tropic.Mag.rootMark q4 (Scale.v b.L)) :);
                                                           have q61 := (Tropic.Mag.plus _ _ _ _ q60 _ (@Tropic.Mag.plus q4 q8 _ _ (@Tropic.Mag.weak q4 q8 _ q28 q5 _ (Tropic.spot_intro q4 q8 2 q5 25 rfl rfl) q7 _
                                                           (Tropic.spot_intro q4 q8 3 q7 25 rfl rfl) (Classical.byContradiction q39) q32 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q8 _ q28 q7 _
                                                           (Tropic.spot_intro q4 q8 3 q7 25 rfl rfl) _ _ q46 q57 q58 (@Tropic.Mag.twoMark q4 _))) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ q59 q31
                                                           (Tropic.Step.cmp_link _ q28 _ _ q57 q58) _ q61 q62 :); (Tropic.Mag.finish _ _ q63 :)
                                                         exact Classical.byContradiction q64)

end Booth
