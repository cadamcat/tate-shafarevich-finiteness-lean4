-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.Seed.Inner.Patch
import OAI.NumberTheory.ShaAV.Seed.Inner.Analytic
import OAI.NumberTheory.ShaAV.Mark.JetAnalytic
import OAI.NumberTheory.ShaAV.Mark.Transverse
import OAI.NumberTheory.ShaAV.Metric.Chord

/-!
# Stable inner patch on the variety

Using translated discs and the canonical metric we move to the unit
polydisc and apply the analytic patch argument there. To check
transversality at zeros, use the quantitative lower bound implicit
in that argument; it would be violated along any nonzero tangent
direction in the kernel.
-/

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace SAV.Inner

open Mark

variable [NNData] [MetricKit] [SmoothKit]

section Geometry

variable {X : AV} [X.Standard] [X.Algebraic] {w : World} [Mist.Ultra w.v]
  {L : ℕ} {f : Fin X.g → X → ℂ} {c : ℂ}

/-- A linear lower bound near a zero guarantees transversality.
Indeed, if a tangent direction is killed then along that direction
we'd have a quadratic upper bound. -/
private lemma transverse_of_lower
    (hd : X.param.Disc w 1) (hs : X.slack w = 1)
    (hf : ∀ i, f i ∈ X.forms L) (hb : ∀ i y, X.fee 1 L w (f i) y ≤ 1)
    (hc : 0 < w.v c) (hc' : w.v c < 1)
    {x} (hx : x ∈ zeros f)
    (lower : ∀ y : X, 0 < X.chord w y x → X.chord w y x < w.v c →
      ∃ i, w.v c * X.chord w y x ≤ X.fee 1 L w (f i) y) :
    X.TransverseAt x L f := by
  obtain ⟨j, hj⟩ := X.exists_peak w x
  refine (jet_transverse_iff hf hj.ne hx).mpr ?_
  intro h hz
  by_contra hn
  have : Nonempty (Fin X.g) := (Function.ne_iff.mp hn).nonempty
  obtain ⟨k, hk⟩ := w.exists_eq_sup h
  let t := (c ^ 2 / h k) • h
  have hr : w.sup t = w.v c ^ 2 := by
    rw [World.sup_smul, map_div₀, map_pow, hk, div_mul_cancel₀ _ (w.sup_pos.mpr hn).ne']
  have ht0 : 0 < w.sup t := hr.symm ▸ pow_pos hc 2
  have ht : w.sup t < w.v c := by rw [hr]; (set_option backward.isDefEq.respectTransparency false in
                                            let q2 := DFunLike.coe (World.v w) c
                                            let q3 := Real.log q2
                                            let q4 : ℝ := Tropic.Op.pow Mist.kit q2 2
                                            let q5 := Real.log q4
                                            let q6 : ℝ := Tropic.Step.one Mist.kit
                                            let q7 : ℝ := Tropic.Op.sub Mist.kit (Real.log q6) q3
                                            let q8 : (Tropic.Basis Mist.kit) := { base := 13, env := Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => q3) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.sub Mist.kit q3 q5)
                                              (Tropic.fork Mist.kit 3 (fun h => q7) fun h => Real.log q6)) }
                                            have q9 := Tropic.spot_intro Mist.kit q8 2 (Tropic.Op.sub Mist.kit q3 q5) 13 rfl rfl
                                            have q10 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro Mist.kit q8 0 q5 13 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q8 1 q3 13 rfl rfl) (Tropic.Op.subRow Mist.kit q3 q5)
                                            have q11 := Tropic.spot_intro Mist.kit q8 4 (Real.log q6) 13 rfl rfl
                                            have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q8 3 q7 13 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q8 1 q3 13 rfl rfl) _ _ q11 (Tropic.Op.subRow Mist.kit (Real.log q6) q3)
                                            have q13 := Tropic.Lin.rzNeg Mist.kit q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 13 4)))) q12
                                            have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) 1 2
                                              (@Mist.Rule.log_pow q2 2))) _ (Tropic.Lin.rzPlus _ _ _ q10 _ q13)
                                            have q19 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q2
                                            have q20 := @Iff.mp (0 < q2) (¬Tropic.Good Mist.kit true true q2) q19 hc
                                            have q22 := Tropic.Step.of_zero Mist.kit (Real.log q6) true Real.log_one
                                            have q23 := Tropic.Lin.ofGood Mist.kit q8 true q7 true (Real.log q6) (Tropic.Pack.spot (Nat.pow 13 4)) q11 q22
                                            have q29 := fun (q26 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q2)) => have q27 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q2))
                                              (Tropic.Op.leSub Mist.kit q6 q2) q26 :); (@Iff.mp (q2 < 1) _ (Tropic.Op.ltNot Mist.kit q2 q6) hc' q27 :)
                                            have q31 := fun (q1 : (¬q2 ^ 2 < q2 :)) => have q17 := (fun (q15 : ¬Tropic.Op.le Mist.kit q2 q4) => q1 (Iff.mpr (Tropic.Op.ltNot Mist.kit q4 q2) q15) :); have q18 := (@Iff.mp _
                                              (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q4)) (Tropic.Op.leSub Mist.kit q2 q4) (Classical.byContradiction q17) :); have q21 := (Tropic.Lin.ofGood _ _ true q7 true _ _ q9
                                              (Mist.Rule.bridge_lr q2 q4 false q18 q20) :); have q24 := (Tropic.Lin.plus Mist.kit q8 true q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) q21 (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 13 4))) q23 :); have q25 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q14) _ q24 :);
                                              (Tropic.Lin.finish Mist.kit q8 true q7 true (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro _ _ 3 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) q25 0 (@Tropic.checked _ q8 _ 13 rfl rfl) (Mist.Rule.bridge_s q6 q2 false q29 q20) :)
                                            exact Classical.byContradiction q31)
  have ht' := ht.trans hc'
  have he := hd.add_chord_zero x ht'
  obtain ⟨i, hl⟩ := lower _ (he.symm ▸ ht0) (he.trans_lt ht)
  rw [he, fee_local hd hs hj ht'] at hl
  have upper := sums_slope (jet_hasSeries hd hj (hf i) t
    (fun a => (w.le_sup t a).trans_lt ht')) (jet_coeff_le hd hs hj (hf i) (hb i)) ht'.le
  rw [jet_const, hx i, zero_div, slope_smul, hz, mul_zero, add_zero, sub_zero] at upper
  exact (sq _ |>.trans_lt (mul_lt_mul_of_pos_right ht ht0)).not_ge (hl.trans upper)

private lemma patch_results {z : X} {j : X.ι}
    (hd : X.param.Disc w 1) (hs : X.slack w = 1) (hj : X.Peak w z j)
    (hf : ∀ i, f i ∈ X.forms L) (hb : ∀ i y, X.fee 1 L w (f i) y ≤ 1)
    {n : Fin X.g → ℕ} {ρ : Fin X.g → ℝ} (hc' : w.v c < 1)
    (P : Patch w n c ρ (fun i => localFn X w z j L (f i))) :
    Results X w z n ρ L f := by
  obtain ⟨B, H⟩ := P.near
  let chart t := z + X.param.disc w t
  let coord x := X.param.eval (x-z)
  have left {t} (ht : w.sup t < 1) : coord (chart t) = t := by
    unfold coord chart; rw [add_sub_cancel_left, hd.eval ht]
  have inv {x} (hx : X.chord w x z < 1) : w.sup (coord x) < 1 ∧ chart (coord x) = x := by
    obtain ⟨t, ht, rfl⟩ := hd.add_surj (hx.trans_eq (one_pow _).symm)
    rw [left ht]; exact ⟨ht, rfl⟩
  have zero {t} (ht : w.sup t < 1) :
      (∀ i, localFn X w z j L (f i) t = 0) ↔ chart t ∈ zeros f := by
    simp only [localFn, div_eq_zero_iff, pow_ne_zero _ (hd.add_ne hj ht), or_false]
    rfl
  have root {x} (h0 : x ∈ zeros f) (hx : X.chord w x z < 1) :
      coord x ∈ w.cdisc ρ ∧ ∀ i, localFn X w z j L (f i) (coord x) = 0 := by
    obtain ⟨ht, he⟩ := inv hx
    have hz := (zero ht).mpr (he.symm ▸ h0)
    exact ⟨P.all_in (fun a => (w.le_sup (coord x) a).trans_lt ht) hz, hz⟩
  refine ⟨?_, fun h0 hx => H.radius (root h0 hx).1 (root h0 hx).2, ?_, ?_⟩
  · refine (Set.BijOn.ncard_eq (f := coord) ?_).trans H.count
    refine ⟨fun x hx => root hx.1 hx.2, fun x hx y hy he =>
      (inv hx.2).2.symm.trans ((congrArg chart he).trans (inv hy.2).2), ?_⟩
    rintro t ⟨ht, hz⟩
    have ht' := w.sup_lt one_pos (fun i => (ht i).trans_lt (P.inside i))
    exact ⟨chart t, ⟨(zero ht').mp hz, (hd.add_chord_zero z ht').trans_lt ht'⟩, left ht'⟩
  · intro x h0 hx
    apply transverse_of_lower hd hs hf hb H.cpos hc' h0
    intro y hy0 hy
    have hz := (X.chord_triangle_ultra w y x z).trans_lt (max_lt (hy.trans hc') hx)
    have he : X.chord w y x = w.sup (coord y - coord x) :=
      (congrArg₂ _ (inv hz).2.symm (inv hx).2.symm).trans
        (hd.add_chord_eq z (inv hz).1 (inv hx).1)
    have near i : w.v (coord y i - coord x i) < ρ i := by
      refine (w.le_sup (coord y - coord x) i).trans_lt ((he.symm.trans_lt hy).trans_le ?_)
      rw [← H.scale i]
      exact pow_le_of_le_one (H.pos i).le (P.inside i).le (H.positive i).ne'
    have : Nonempty (Fin X.g) :=
      (Function.ne_iff.mp (w.sup_pos.mp (hy0.trans_eq he))).nonempty
    obtain ⟨k, hk⟩ := w.exists_eq_sup (coord y - coord x)
    obtain ⟨i, hi⟩ := H.lower (root h0 hx).1 (root h0 hx).2 near k
    rw [← fee_local hd hs hj (inv hz).1,
      show z + X.param.disc w (coord y) = y from (inv hz).2] at hi
    refine ⟨i, ?_⟩
    rw [he, ← hk]
    exact hi.trans (mul_le_of_le_one_left (X.fee_nonneg ..) (P.inside k).le)
  · intro x y hx0 hx hy0 hy near
    suffices coord x = coord y from
      (inv hx).2.symm.trans ((congrArg chart this).trans (inv hy).2)
    funext k
    obtain ⟨i, hi⟩ := H.lower (root hy0 hy).1 (root hy0 hy).2 near k
    rw [(root hx0 hx).2, map_zero, mul_zero] at hi
    apply sub_eq_zero.mp
    apply w.v.eq_zero.mp
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ _ _ _ _
     let q2 := DFunLike.coe (World.v w) (coord x k - coord y k)
     let q5 := DFunLike.coe (World.v w) c
     have q6 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q5
     have q8 := fun (q4 : Tropic.Good Mist.kit false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good Mist.kit true true q5) q6 (NearDiagonal.cpos H) (Tropic.Step.of_zero Mist.kit q5 true q4)
     have q9 := Tropic.Step.prod_sign Mist.kit q5 q2 (Tropic.Op.mul Mist.kit q5 q2) rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ c)) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
     have q11 := fun (q3 : ¬Tropic.Good Mist.kit false false q2) => Tropic.Step.prod_nz Mist.kit q5 q2 (Tropic.Op.mul Mist.kit q5 q2) (@Eq.refl ℝ (Tropic.Op.mul Mist.kit q5 q2)) q8 q3 (Tropic.Step.sign_zero _ _ q9 hi)
     have q12 := fun (q1 : ¬q2 = 0) => q1 (Classical.byContradiction q11)
     exact Classical.byContradiction q12)

end Geometry

/-- Geometric inner-patch criterion with prescribed jets. -/
public theorem patchKit : PatchKit where
  patch := by
    intro X _ _ w _ z j hd hs hj n c ρ hn hu hc hc' hp scale N hN hw L f t hf ht jets hb B hB approx
    refine patch_results hd hs hj hf hb hc'
      (patch_of_jets hn hu hc hc' hp scale hN hw
        (fun i => jet_hasSeries hd hj (hf i))
        (fun i => jet_hasSeries hd hj (ht i)) jets ?_ hB ?_)
    · intro i x hx
      rw [← fee_local hd hs hj (w.sup_lt one_pos hx)]
      exact hb i _
    · intro i x hx
      have hr a : ρ a < 1 :=
        lt_of_not_ge fun h => hc'.not_ge ((one_le_pow₀ h).trans_eq (scale a))
      have h := approx i x hx
      rw [fee_local hd hs hj (w.sup_lt one_pos (fun a => (hx a).trans (hr a))),
        localFn, Pi.sub_apply, sub_div] at h
      exact h

end SAV.Inner
