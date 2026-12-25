-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Square.Stamp
public import OAI.NumberTheory.RankCircuits.Igneous.Giant

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous
open Igneous NSA Growth ScaleSeq Square


/-- λ of the anchor palette. -/
abbrev wickRatio : ℝˢ := (Q 10000000)⁻¹

def stampBlank (a l t : ℝ) : Stamp :=
  if h : 0 < a ∧ 0 < l ∧ l ≤ 1/2 ∧ 0 < t then
    ⟨⟨a,Real.exp l * a,h.1, by
      simpa using mul_lt_mul_of_pos_right (Real.one_lt_exp_iff.mpr h.2.1) h.1⟩,
      t, h.2.2.2, show Real.exp l * a ≤ _ from by
      refine mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr h.2.2.1).trans ?_) h.1.le
      rw [← Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<2)]
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]⟩
  else default

/-- A slot with parameters (left endpoint, log length, thickness).
Junk outside intended range. -/
def stampSlot (a l t : ℝˢ) : Slot := Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) × ℝ) (fun ρ => Stamp) (fun ρ => stampBlank (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
  ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty a) l) t) (fixed Stamp) (by
                                         (set_option backward.isDefEq.respectTransparency false in
                                          have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 a q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ q2
                                            (@Transfer.Prog.models_empty q1) q3 :); have q14 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 l q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ l _ q4 q8 q5 :);
                                            have q12 := (fun (q6 : ShelfModel.Sample → ℝ) (q7 : Rep q1 t q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ t _ q6 q9 q7 :); have q11 := (Transfer.Prog.fits _ (fun ρ =>
                                            Stamp) (fun ρ => stampBlank ρ.1.1.2 ρ.1.2 ρ.2) _ (fixed Stamp) _ q10 (@Transfer.tr_std q1 Type Stamp) :); (Transfer.doneBase q1 _ q11 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                            (@Transfer.tr_std q1 Type ℝ) q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q16 :)
                                          exact Transfer.doneClose _ _ q18))

theorem stampSlot_eq {a l t : ℝˢ} (h : 0 < a ∧ 0 < l ∧ l ≤ 1/2 ∧ 0 < t) :
    (stampSlot a l t).a = a ∧ (stampSlot a l t).ell = l ∧ (stampSlot a l t).t = t := by
  unfold stampSlot
  (suffices q0 : ∀ {a l t : ℝ}, OfNat.ofNat (nat_lit 0) < a ∧ OfNat.ofNat (nat_lit 0) < l ∧ l ≤ OfNat.ofNat (nat_lit 1) / Nat.cast (nat_lit 2) ∧ OfNat.ofNat (nat_lit 0) < t → (stampBlank a l t).a = a ∧ Band.ell
     (stampBlank a l t).toBand = l ∧ (stampBlank a l t).t = t from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed ℝ
      have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q14 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 1 2
      let q25 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q4 Transfer.Prog.empty a) l) t
      have q43 := fun (q26 : ShelfModel.Stage) => have q41 := (fun (q27 : ShelfModel.Sample → ℝ) (q28 : Rep q26 a q27) => have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q27 (@Transfer.Prog.models_empty q26) q28 :);
        have q39 := (fun (q29 : ShelfModel.Sample → ℝ) (q30 : Rep q26 l q29) => have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ l _ q29 q33 q30 :); have q37 := (fun (q31 : ShelfModel.Sample → ℝ) (q32 : Rep q26 t q31) =>
        have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ t _ q31 q34 q32 :); have q36 := (Transfer.Prog.fits _ (fun ρ => Stamp) (fun ρ => stampBlank ρ.1.1.2 ρ.1.2 ρ.2) _ (fixed Stamp) _ q35 (@Transfer.tr_std q26 Type Stamp) :);
        (Transfer.doneBase q26 _ q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type ℝ) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type ℝ) q39 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type ℝ) q41 :)
      have q44 := Transfer.doneClose _ _ q43
      let q45 := Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) × ℝ) (fun ρ => Stamp) (fun ρ => stampBlank ρ.1.1.2 ρ.1.2 ρ.2) q25 (fixed Stamp) q44
      let q46 := Slot.I q45
      have q70 := fun (q1 : ShelfModel.Stage) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ q14 _
        (@Transfer.Prog.models_push q1 _ _ q4 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ _)) (@Transfer.tr_std q1 ℝ _)) :); have q68 := (fun
        (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 a q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q2 q9 q3 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q10 :); have q66 := (fun
        (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q1 l q5) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ l _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (1 / 2) _
        (fun i => 1 / Nat.cast 2) q12 q15 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q16 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ l _ q5 q9 q6 :); have q21 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.1.2 < ρ.2) _ _ q20 :); have q64 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q1 t q7) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ t _ q7 q9 q8 :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 < ρ.2) _ _ q18 :); have q22 := (Transfer.tr_and _ _ _ _ q21 (Transfer.tr_and _ _ _ _ q17 q19) :); have q62 := (fun (q23 : Reidx q1) (q24 : ∀ (i : ShelfModel.Sample), 0 < q2 (q23.run i) ∧ 0 < q5 (q23.run i) ∧ q5
        (q23.run i) ≤ 1 / Nat.cast 2 ∧ 0 < q7 (q23.run i)) => have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ (fun i => q2 (q23.run i)) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx q3 q23) :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ l _ (fun i => q5 (q23.run i)) q47 (Rep.reidx q6 q23) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ t _ (fun i => q7 (q23.run i)) q48 (Rep.reidx q8 q23) :);
        have q50 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ q45 _ (fun i => stampBlank (q2 (q23.run i)) (q5 (q23.run i)) (q7 (q23.run i))) (@Transfer.Prog.models_empty q23.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q44 _ q49) :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 q45) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ q46 _ (fun i => (stampBlank (q2
        (q23.run i)) (q5 (q23.run i)) (q7 (q23.run i))).toBand) (@Transfer.Prog.models_empty q23.stage) q51 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 q46) _ q52 :); have q54 := (Transfer.tr_eq _ _
        (Slot.a q45) _ _ _ q53 (Rep.reidx q3 q23) :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.ell._proof_1 q46) _ q52 :); have q56 := (Transfer.tr_eq _ _ (Slot.ell q45) _ _ _ q55 (Rep.reidx q6 q23) :);
        have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 q45) _ q50 :); have q58 := (Transfer.tr_eq _ _ (Slot.t q45) _ _ _ q57 (Rep.reidx q8 q23) :); have q59 := (Transfer.tr_and _ _ _ _ q54
        (Transfer.tr_and _ _ _ _ q56 q58) :); have q61 := (Transfer.finish _ _ q59 (fun (q60 : ShelfModel.Sample) => q0 (q24 q60)) :); (Transfer.doneBase q23.stage _ q61 :) :); (Transfer.dischargeProof _ _ _ h _
        (Transfer.tr_and _ _ _ _ q11 q22) q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q66 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q68 :)
      exact Transfer.doneClose _ _ q70); clear a l t h; intro a l t h)
  push_cast at h
  rw [stampBlank, dif_pos h]
  refine ⟨rfl,?_,rfl⟩
  change Real.log (Real.exp l * a / a) = l
  rw [mul_div_cancel_right₀ _ h.1.ne', Real.log_exp]

/-- The VF high slot (main station). -/
def hiSlot := stampSlot anchorFreq (Q 3000000)⁻¹ (hsqrt wickRatio)

theorem hiSlot_eq :
    hiSlot.I.a = anchorFreq ∧ hiSlot.I.ell = (Q 3000000)⁻¹ ∧ hiSlot.t = hsqrt wickRatio :=
  stampSlot_eq (by (set_option backward.isDefEq.respectTransparency false in
                    let q2 := Q 3000000
                    let q3 := q2⁻¹
                    have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q5 := hsqrt wickRatio
                    have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                    let q8 := Q 10000000
                    let q9 := q8⁻¹
                    let q10 := q5 ^ 2
                    let q11 := Tropic.Step.one q7
                    let q12 := Tropic.Op.sub q7 q3 (1 / 2)
                    let q13 : (Tropic.Basis q7) := { base := 19, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Tropic.Op.sub q7 (max wickRatio 0) q9) fun h => q9) (Tropic.fork q7 2 (fun h => max wickRatio 0)
                                                       (Tropic.fork q7 3 (fun h => Tropic.Op.sub q7 q10 (max wickRatio 0)) fun h => q10))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => Tropic.Op.inv q7 2) (Tropic.fork q7 6 (fun h => q11)
                      fun h => 1 / 2)) (Tropic.fork q7 8 (fun h => q12) (Tropic.fork q7 9 (fun h => q3) fun h => q2))) }
                    have q14 := Tropic.spot_intro q7 q13 0 (Tropic.Op.sub q7 (max wickRatio 0) q9) 19 rfl rfl
                    have q15 := Tropic.spot_intro q7 q13 2 (max wickRatio 0) 19 rfl rfl
                    have q16 := Tropic.Lin.radd _ _ _ _ q14 _ _ (Tropic.spot_intro q7 q13 1 q9 19 rfl rfl) _ _ q15 (Tropic.Op.subRow q7 (max wickRatio 0) q9)
                    have q17 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 q13 _ _ (@Tropic.spot_intro q7 q13 3 _ 19 rfl rfl) _ _ q15 q10 _ (@Tropic.spot_intro q7 q13 4 q10 19 rfl rfl) (@Tropic.Op.subRow q7 q10 _))
                    have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q17
                    let q20 := Tropic.Step.zero q7
                    have q21 := @Iff.mpr (0 < anchorFreq) (¬Tropic.Good q7 true true (Q 2000000)) (Tropic.Op.ltNot q7 q20 (Q 2000000)) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q20 (Q 2000000)) (@And.left _ _ (@Q_large _)))
                    have q24 := fun (q22 : Tropic.Good q7 true true q3) => @Iff.mp (0 < q2) (¬Tropic.Good q7 true true q2) (Tropic.Op.ltNot q7 q20 q2) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q2 q3 rfl _ _) q22)
                    have q25 := @Iff.mpr (0 < q3) (¬Tropic.Good q7 true true q3) (Tropic.Op.ltNot q7 q20 q3) q24
                    have q27 := Tropic.spot_intro q7 q13 5 (Tropic.Op.inv q7 2) 19 rfl rfl
                    have q28 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
                    have q29 := Tropic.Lin.rscale _ _ _ _ q27 _ _ (Tropic.spot_intro q7 q13 6 q11 19 rfl rfl) _ _ q28
                    have q30 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q7 q11 2) (Tropic.Op.oneRow q7)
                    have q31 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q13 7 (1 / 2) 19 rfl rfl) _ _ q27 _ _ q30
                    have q32 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 q12 _ (@Tropic.spot_intro q7 q13 8 q12 19 rfl rfl) _ _ (Tropic.spot_intro q7 q13 7 (1 / 2) 19 rfl rfl) q3 _
                      (@Tropic.spot_intro q7 q13 9 q3 19 rfl rfl) (@Tropic.Op.subRow q7 q3 _))) 2
                    have q33 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q31 2) _ q32
                    have q34 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q33)
                    have q38 := fun (q36 : Tropic.Good q7 false false q11) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q36)
                    have q39 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q13 6 q11 19 rfl rfl)
                    have q40 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Q 2000000) _ q39) 2
                    have q41 := @Nat.le_of_ble_eq_true (Nat.succ 2000000) 3000000 rfl
                    have q42 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 2000000) q2 q11) (@Iff.refl _) (Q_gap q41)
                    have q43 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q13 10 q2 19 rfl rfl) _ _ (Tropic.spot_intro q7 q13 9 q3 19 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q42)
                    have q44 := Tropic.Mag.ofUnit _ _ (Q 2000000) _ (Tropic.Mag.negUnit _ _ _ q43)
                    have q47 := Tropic.checked q7 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                      (Nat.pow 19 6)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 19 6))))))) 19 rfl rfl
                    have q49 := fun (q35 : Tropic.Cmp q7 (Tropic.Step.two q7) q11 q3) => have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q13 6 q11 19 rfl rfl) _ _ (Tropic.spot_intro q7 q13 9 q3 19 rfl rfl) q35 q38
                      (Tropic.Mag.twoMark q7 (Q 2000000)) :); have q46 := (Tropic.Mag.plus _ _ _ _ q40 _ (Tropic.Mag.plus _ _ _ _ q44 _ q45) :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q13 6 q11 19 rfl rfl) _ _
                      (Tropic.spot_intro q7 q13 10 q2 19 rfl rfl) q42 q38 _ q46 q47 :); (Tropic.Mag.finish _ _ q48 :)
                    have q50 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q13 9 q3 19 rfl rfl) q49
                    have q51 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q50 2
                    have q56 := fun (q26 : ¬Tropic.Promo q7 false q11 q12) => have q52 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q13 8 q12 19 rfl rfl) q26 :); have q53 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
                      (Nat.pow 19 8)) q52 2 :); have q54 := (Tropic.Lin.plus _ _ _ _ _ q34 _ (Tropic.Lin.plus _ _ _ _ _ q51 _ q53) :);
                      (Tropic.Lin.finish q7 q13 true q11 true (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.spot_intro q7 q13 6 q11 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                         (Nat.pow 19 5)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 6)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 7)) 1)
                         (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 5)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot
                         (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) 2) (Tropic.Pack.times (Tropic.Pack.spot
                         (Nat.pow 19 8)) 2))) q54 0 (@Tropic.checked q7 q13 _ 19 rfl rfl) (Tropic.Step.pos_one q7) :)
                    have q57 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q56)
                    have q58 := @Iff.mpr _ (Tropic.Good q7 true true q12) (Tropic.Op.leSub q7 q3 (1 / 2)) (Tropic.Step.sign_cover _ _ q57)
                    have q66 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q10 _) (@And.right _ _ (@trop_hsqrt _)))
                    have q67 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q7 q13 3 _ 19 rfl rfl) q66
                    have q68 := Tropic.Lin.ofGood _ _ true q9 false _ _ q14 (Tropic.Op.maxX q7 q9 q20)
                    have q69 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 0)) q68 (Tropic.Pack.spot (Nat.pow 19 3)) q67
                    have q72 := fun (q70 : Tropic.Good q7 true true q9) => @Iff.mp (0 < q8) (¬Tropic.Good q7 true true q8) (Tropic.Op.ltNot q7 q20 q8) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q8 q9 rfl _ _) q70)
                    have q74 := fun (q1 : ¬(0 < anchorFreq ∧ 0 < q3 ∧ q3 ≤ 1 / 2 ∧ 0 < q5)) => have q61 := (fun (q19 : ¬Tropic.Good q7 true true q5) => have q59 := (@Iff.mpr (0 < q5) (¬Tropic.Good q7 true true q5)
                      (Tropic.Op.ltNot q7 q20 q5) q19 :); have q60 := (And.intro q21 (And.intro q25 (And.intro q58 q59)) :); (q1 q60 :) :); have q62 := (Tropic.Step.sign_zero q7 q5 (@And.left _ _ (@trop_hsqrt _))
                      (Classical.byContradiction q61) :); have q63 := (@Iff.mpr (Tropic.Good q7 false false q10) (Tropic.Good q7 false false q5) (Tropic.Step.pow_zero_link q7 q5 q10 1 rfl) q62 :);
                      have q64 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q7 q13 4 q10 19 rfl rfl) (Tropic.Step.of_zero q7 q10 true q63) :); have q65 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q18)
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q64 :); (Tropic.Lin.finish q7 q13 true q9 true (Tropic.Pack.spot (Nat.pow 19 1)) (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1)))
                                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3))
                                                                                      (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))
                                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Lin.plus _ _ _ _ _ q65 _ q69) 0
                                                                                      (@Tropic.checked q7 q13 _ 19 rfl rfl) q72 :)
                    exact Classical.byContradiction q74))


theorem good_hi : hiSlot.Good (QS 10000000) := by (set_option backward.isDefEq.respectTransparency false in
                                                   let q2 := Q 3000000
                                                   let q3 := q2⁻¹
                                                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                   let q6 := HB.ell (Slot.I hiSlot)
                                                   let q7 := Tropic.Step.one q5
                                                   let q8 := (Slot.ell hiSlot)⁻¹
                                                   let q9 := Q 10000000
                                                   let q10 := Slot.t hiSlot
                                                   let q11 := q10⁻¹
                                                   let q12 := hsqrt wickRatio
                                                   let q13 := q12 ^ 2
                                                   let q14 := q9⁻¹
                                                   let q15 := Tropic.Step.zero q5
                                                   let q16 := Tropic.Op.sub q5 (max wickRatio 0) q15
                                                   let q17 := Tropic.Op.sub q5 (max wickRatio 0) q14
                                                   let q18 := HB.a (Slot.I hiSlot)
                                                   let q19 := Q 2000000
                                                   let q20 := (Slot.a hiSlot)⁻¹
                                                   let q21 : (Tropic.Basis q5) := { base := 25, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q6 q3) (Tropic.fork q5 1 (fun h => q3)
                                                                                      fun h => q6)) (Tropic.fork q5 3 (fun h => q7) (Tropic.fork q5 4 (fun h => q8) fun h => q2))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h =>
                                                                                      Tropic.Step.cost q5 q2) (Tropic.fork q5 7 (fun h => q9) fun h => q10)) (Tropic.fork q5 9 (fun h => q11) (Tropic.fork q5 10 (fun h => q12) fun h => q13))))
                                                                                      (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q14) (Tropic.fork q5 13 (fun h => Tropic.Op.sub q5 q10 q12) fun h => q16))
                                                     (Tropic.fork q5 15 (fun h => q17) (Tropic.fork q5 16 (fun h => max wickRatio 0) fun h => q15))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => Tropic.Op.sub q5 q13 (max wickRatio 0))
                                                     (Tropic.fork q5 19 (fun h => Tropic.Op.sub q5 q18 q19) fun h => q19)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => q18) fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 23 (fun h =>
                                                     Tropic.Step.cost q5 q19) fun h => q20)))) }
                                                   have q22 := Tropic.spot_intro q5 q21 0 (Tropic.Op.sub q5 q6 q3) 25 rfl rfl
                                                   have q23 := Tropic.Lin.radd _ _ _ _ q22 _ _ (Tropic.spot_intro q5 q21 1 q3 25 rfl rfl) _ _ (Tropic.spot_intro q5 q21 2 q6 25 rfl rfl) (Tropic.Op.subRow q5 q6 q3)
                                                   have q24 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzNeg _ _ _ q23)
                                                   let q26 := Tropic.Step.two q5
                                                   let q28 := Scale.v (QS 10000000)
                                                   have q30 := @Nat.le_of_ble_eq_true (Nat.succ 3000000) 10000000 rfl
                                                   have q31 := @Iff.mp _ (¬Tropic.Cmp q5 q2 q9 q7) (@Iff.refl _) (Q_gap q30)
                                                   have q32 := Tropic.Step.cmp_link q5 q28 q9 q7 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q31)
                                                   have q33 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q21 23 _ 25 rfl rfl) (@Tropic.Mag.rightMark q5 _ q28 q19 (@Tropic.Mag.leftMark q5 _ _ q2 (@Tropic.Mag.rootMark q5 _)))
                                                   have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q21 _ _ (@Tropic.Mag.ofOne q5 q21 _ (Tropic.spot_intro q5 q21 3 q7 25 rfl rfl))) _ q33
                                                   have q37 := fun (q35 : Tropic.Good q5 false false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q5 true true q19) (Tropic.Op.ltNot q5 q15 q19) (@And.left _ _ (@Q_large _))
                                                     (Tropic.Step.of_zero q5 q19 true q35)
                                                   have q38 := Tropic.spot_intro q5 q21 23 (Tropic.Step.cost q5 q19) 25 rfl rfl
                                                   have q39 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q28 q19) q2)
                                                   have q40 := Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q5 q21 20 q19 25 rfl rfl) _ _ q38 (Tropic.Step.cost_lb q5 q19) q37 q39
                                                   have q43 := Tropic.spot_intro q5 q21 19 (Tropic.Op.sub q5 q18 q19) 25 rfl rfl
                                                   have q44 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q18 q19) (@And.left _ _ hiSlot_eq))
                                                   have q48 := fun (q41 : ¬Tropic.Cmp q5 q26 q18 q19) => have q42 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q21 20 q19 25 rfl rfl) q41 :);
                                                     have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 20))) q42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 19)))
                                                     (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q43 q44) :); have q46 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q21 _ q18 _ (@Tropic.Lin.radd q5 q21 _ _
                                                     (@Tropic.spot_intro q5 q21 19 _ 25 rfl rfl) q19 _ (Tropic.spot_intro q5 q21 20 q19 25 rfl rfl) q18 _ (Tropic.spot_intro q5 q21 21 q18 25 rfl rfl)
                                                     (@Tropic.Op.subRow q5 q18 q19))) _ q45 :); (Tropic.Lin.finish q5 q21 true q18 true (Tropic.Pack.spot (Nat.pow 25 21)) (Tropic.spot_intro q5 q21 21 q18 25 rfl rfl) (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 19)) (Tropic.Pack.spot (Nat.pow 25 20))) (Tropic.Pack.swap
                                                                                                   (Tropic.Pack.spot (Nat.pow 25 21)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 20))) (Tropic.Pack.swap
                                                                                                   (Tropic.Pack.spot (Nat.pow 25 19))))) q46 0 (@Tropic.checked q5 q21 _ 25 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 q15 q18)
                                                     (@HB.a_pos _)) :)
                                                   have q53 := fun (q49 : Tropic.Good q5 false false q18) => have q50 := (Iff.mpr (Tropic.Step.inv_good q5 q18 q20 rfl false false) q49 :); have q51 := (Iff.mp
                                                     (Tropic.Step.inv_good q5 q18 q20 rfl true true) (Tropic.Step.of_zero q5 q20 true q50) :);
                                                     (@Iff.mp (0 < q18) (¬Tropic.Good q5 true true q18) (Tropic.Op.ltNot q5 q15 q18) (HB.a_pos (Slot.I hiSlot)) q51 :)
                                                   have q54 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 21 q18 25 rfl rfl) _ _ (Tropic.spot_intro q5 q21 20 q19 25 rfl rfl) (Classical.byContradiction q48) q53 q39
                                                   have q55 := Tropic.Mag.plus _ _ _ _ q34 _ (Tropic.Mag.plus _ _ _ _ q40 _ q54)
                                                   have q57 := @Nat.le_of_ble_eq_true (Nat.succ 2000000) 3000000 rfl
                                                   have q58 := @Iff.mp _ (¬Tropic.Cmp q5 q19 q2 q7) (@Iff.refl _) (Q_gap q57)
                                                   have q59 := Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q5 q21 5 q2 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 6 _ 25 rfl rfl) (Tropic.Step.cost_lb q5 q2)
                                                     (Tropic.Step.cmp_z _ _ _ _ q58) q39
                                                   have q60 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q21 _ q2 _ (@Tropic.spot_intro q5 q21 6 _ 25 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q2 (@Tropic.Mag.rootMark q5 _))) _ q59
                                                   have q61 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q21 _ _ (@Tropic.Mag.ofOne q5 q21 _ (Tropic.spot_intro q5 q21 3 q7 25 rfl rfl))) _ q60
                                                   have q62 := Tropic.checked q5 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 25 5))))))) 25 rfl rfl
                                                   have q63 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 3 q7 25 rfl rfl) _ _ (Tropic.spot_intro q5 q21 5 q2 25 rfl rfl) q58 q32 _ q61 q62
                                                   have q65 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q21 3 q7 25 rfl rfl)
                                                   have q66 := Tropic.Mag.ofUnit _ _ q26 _ (Tropic.Mag.negUnit _ _ _ q65)
                                                   have q72 := @Iff.mp _ (¬Tropic.Cmp q5 q26 q9 q7) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                   have q73 := Tropic.checked q5 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 22))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 22)) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 25 7))))))) 25 rfl rfl
                                                   have q75 := fun (q64 : Tropic.Cmp q5 q26 (Tropic.Step.cost q5 q9) q7) => have q67 := (Tropic.Mag.plus _ _ _ _ q66 _ (@Tropic.Mag.weak q5 q21 q26 q26 _ _
                                                     (@Tropic.spot_intro q5 q21 22 _ 25 rfl rfl) q7 _ (Tropic.spot_intro q5 q21 3 q7 25 rfl rfl) q64 (@Tropic.Step.cmp_link q5 q26 q9 _ (@Tropic.Step.cost_lb q5 q9)
                                                     (Tropic.Step.cmp_z _ _ _ _ q31)) (@Tropic.Mag.rootMark q5 q26)) :); have q68 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 q21 22 _ 25 rfl rfl) _ q67
                                                     (@Tropic.checked q5 q21 _ 25 rfl rfl) :); have q69 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q21 22 _ 25 rfl rfl) q68 :); have q70 := (Tropic.Mag.plus _ _ _ _ q69 _
                                                     (@Tropic.Mag.weak q5 q21 q26 q26 q9 _ (Tropic.spot_intro q5 q21 7 q9 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 22 _ 25 rfl rfl) (@Tropic.Step.cost_lb q5 q9)
                                                     (Tropic.Step.cmp_z _ _ _ _ q31) (@Tropic.Mag.rootMark q5 q26)) :); have q71 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q26 _ q65) _ q70 :);
                                                     have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 3 q7 25 rfl rfl) _ _ (Tropic.spot_intro q5 q21 7 q9 25 rfl rfl) q72 q32 _ q71 q73 :); (Tropic.Mag.finish _ _ q74 :)
                                                   have q76 := Tropic.Mag.weak _ _ _ q26 _ _ (@Tropic.spot_intro q5 q21 22 _ 25 rfl rfl) _ _ (Tropic.spot_intro q5 q21 7 q9 25 rfl rfl) (Tropic.Step.cost_ub _ _ q75)
                                                     (@Tropic.Step.cmp_link q5 q26 q9 _ (@Tropic.Step.cost_lb q5 q9) (Tropic.Step.cmp_z _ _ _ _ q31)) q39
                                                   have q77 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 7 q9 25 rfl rfl) _ _ (Tropic.spot_intro q5 q21 3 q7 25 rfl rfl) (@And.right _ _ (@QS_cmp _))
                                                     (Tropic.Step.cmp_z _ _ _ _ q31) (@Tropic.Mag.leftMark q5 _ q28 q19 (@Tropic.Mag.leftMark q5 _ _ q2 (@Tropic.Mag.rootMark q5 _)))
                                                   have q78 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q21 _ _ (@Tropic.Mag.negUnit q5 q21 _ (@Tropic.Mag.ofOne q5 q21 _ (Tropic.spot_intro q5 q21 3 q7 25 rfl rfl)))) _
                                                     (Tropic.Mag.plus _ _ _ _ q76 _ q77)
                                                   have q79 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 q21 22 _ 25 rfl rfl) _ q78 (@Tropic.checked q5 q21 _ 25 rfl rfl)
                                                   have q80 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q21 22 _ 25 rfl rfl) q79
                                                   have q81 := Tropic.Mag.plus _ _ _ _ q80 _ (@Tropic.Mag.weak q5 q21 _ q26 q9 _ (Tropic.spot_intro q5 q21 7 q9 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 22 _ 25 rfl rfl)
                                                     (@Tropic.Step.cost_lb q5 q9) (Tropic.Step.cmp_z _ _ _ _ q31) q39)
                                                   have q82 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q21 _ _ (@Tropic.Mag.ofOne q5 q21 _ (Tropic.spot_intro q5 q21 3 q7 25 rfl rfl))) _ q81
                                                   have q83 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 3 q7 25 rfl rfl) _ _ (Tropic.spot_intro q5 q21 7 q9 25 rfl rfl) q31 q32 _ q82 q73
                                                   have q85 := fun (q29 : ¬Tropic.Cmp q5 q28 q18 q7) => have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 3 q7 25 rfl rfl) _ _
                                                     (Tropic.spot_intro q5 q21 21 q18 25 rfl rfl) q29 q32 _ q55 (@Tropic.checked q5 q21 _ 25 rfl rfl) :); have q84 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q56 q63) q83 :);
                                                     (Tropic.Mag.finish _ _ q84 :)
                                                   have q87 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q28 _ q65) 2
                                                   have q88 := Tropic.Mag.plus _ _ _ _ q87 _ (@Tropic.Mag.ofUnit q5 q21 q28 _ (@Tropic.Mag.negUnit q5 q21 _ (@Tropic.Mag.ofInv q5 q21 q18 _ (Tropic.spot_intro q5 q21 21 q18 25 rfl rfl) q20 _
                                                     (Tropic.spot_intro q5 q21 24 q20 25 rfl rfl) rfl q53)))
                                                   have q89 := Tropic.Mag.strong _ _ q28 _ _ _ (Tropic.spot_intro q5 q21 3 q7 25 rfl rfl) _ _ (Tropic.spot_intro q5 q21 20 q19 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                     (@Q_large _))) q32
                                                   have q91 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzNeg q5 q21 _ (@Tropic.Lin.radd q5 q21 _ _ q43 q19 _ (Tropic.spot_intro q5 q21 20 q19 25 rfl rfl) q18 _
                                                     (Tropic.spot_intro q5 q21 21 q18 25 rfl rfl) (@Tropic.Op.subRow q5 q18 q19)))
                                                   have q93 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q18 q19) (@And.left _ _ hiSlot_eq))
                                                   have q96 := fun (q90 : ¬Tropic.Cmp q5 q26 q19 q18) => have q92 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q21 21 q18 25 rfl rfl) q90 :);
                                                     have q94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 21))) q92 (Tropic.Pack.spot (Nat.pow 25 19)) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q43 q93) :);
                                                     (Tropic.Lin.finish q5 q21 true q19 true (Tropic.Pack.spot (Nat.pow 25 20)) (Tropic.spot_intro q5 q21 20 q19 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 19)) (Tropic.Pack.spot (Nat.pow 25 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 21))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 25 21))) (Tropic.Pack.spot (Nat.pow 25 19)))) (Tropic.Lin.plus _ _ _ _ _ q91 _ q94) 0 (@Tropic.checked q5 q21 _ 25 rfl rfl) (@Iff.mp _ _
                                                     (Tropic.Op.ltNot q5 q15 q19) (@And.left _ _ (@Q_large _))) :)
                                                   have q97 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 20 q19 25 rfl rfl) _ _ (Tropic.spot_intro q5 q21 21 q18 25 rfl rfl) (Classical.byContradiction q96) q37
                                                     (Tropic.Mag.twoMark q5 q28)
                                                   have q98 := Tropic.Mag.plus _ _ _ _ q88 _ (Tropic.Mag.plus _ _ _ _ q89 _ q97)
                                                   have q100 := fun (q86 : ¬Tropic.Cmp q5 q28 q20 q7) => have q99 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 3 q7 25 rfl rfl) _ _
                                                     (Tropic.spot_intro q5 q21 24 q20 25 rfl rfl) q86 q32 _ q98 (@Tropic.checked q5 q21 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q99 :)
                                                   have q102 := Tropic.Mag.scaleLB _ _ q28 _ _ (@Tropic.spot_intro q5 q21 22 _ 25 rfl rfl)
                                                   have q103 := Tropic.Mag.plus _ _ _ _ q102 _ (@Tropic.Mag.weak q5 q21 q28 q26 _ _ (@Tropic.spot_intro q5 q21 22 _ 25 rfl rfl) q9 _ (Tropic.spot_intro q5 q21 7 q9 25 rfl rfl)
                                                     (Tropic.Step.cost_ub _ _ q75) (@Tropic.Step.cmp_link q5 q26 q9 _ (@Tropic.Step.cost_lb q5 q9) (Tropic.Step.cmp_z _ _ _ _ q31)) (Tropic.Mag.twoMark q5 q28))
                                                   have q107 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q10 q12) (@And.right _ _ (@And.right _ _ hiSlot_eq)))
                                                   have q108 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q5 q21 13 _ 25 rfl rfl) q107
                                                   have q112 := fun (q105 : ¬Tropic.Cmp q5 q26 q10 q12) => have q106 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q21 10 q12 25 rfl rfl) q105 :);
                                                     have q109 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) q106 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))) q108 :);
                                                     have q110 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q21 _ q10 _ (@Tropic.Lin.radd q5 q21 _ _ (@Tropic.spot_intro q5 q21 13 _ 25 rfl rfl) q12 _
                                                     (Tropic.spot_intro q5 q21 10 q12 25 rfl rfl) q10 _ (Tropic.spot_intro q5 q21 8 q10 25 rfl rfl) (@Tropic.Op.subRow q5 q10 q12))) _ q109 :);
                                                     (Tropic.Lin.finish q5 q21 true q10 true (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.spot_intro q5 q21 8 q10 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))))) q110 0 (@Tropic.checked q5 q21 _ 25 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 q15 q10) (@Slot.t_pos _)) :)
                                                   have q117 := fun (q113 : Tropic.Good q5 false false q10) => have q114 := (Iff.mpr (Tropic.Step.inv_good q5 q10 q11 rfl false false) q113 :); have q115 := (Iff.mp
                                                     (Tropic.Step.inv_good q5 q10 q11 rfl true true) (Tropic.Step.of_zero q5 q11 true q114) :);
                                                     (@Iff.mp (0 < q10) (¬Tropic.Good q5 true true q10) (Tropic.Op.ltNot q5 q15 q10) (Slot.t_pos hiSlot) q115 :)
                                                   have q118 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q112) q117
                                                   have q119 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q21 10 q12 25 rfl rfl) _ _ (Tropic.spot_intro q5 q21 11 q13 25 rfl rfl) _ rfl q118
                                                   have q120 := Tropic.Mag.ofUnit _ _ q28 _ (Tropic.Mag.negUnit _ _ _ q119)
                                                   have q121 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q5 q21 7 q9 25 rfl rfl) _ _ (Tropic.spot_intro q5 q21 12 q14 25 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q31)
                                                   have q122 := Tropic.Mag.ofUnit _ _ q28 _ (Tropic.Mag.negUnit _ _ _ q121)
                                                   have q124 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzPlus q5 q21 _ (@Tropic.Lin.radd q5 q21 q17 _ (@Tropic.spot_intro q5 q21 15 q17 25 rfl rfl) q14 _
                                                     (Tropic.spot_intro q5 q21 12 q14 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 16 _ 25 rfl rfl) (@Tropic.Op.subRow q5 _ q14)) _ (@Tropic.Lin.radd q5 q21 _ _
                                                     (@Tropic.spot_intro q5 q21 18 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 16 _ 25 rfl rfl) q13 _ (Tropic.spot_intro q5 q21 11 q13 25 rfl rfl) (@Tropic.Op.subRow q5 q13 _)))
                                                   have q130 := fun (q128 : Tropic.Good q5 false false q13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q112) q117 (@Iff.mp _ _
                                                     (@Tropic.Step.pow_zero_link q5 q12 q13 1 rfl) q128)
                                                   have q133 := Tropic.spot_intro q5 q21 16 (max wickRatio 0) 25 rfl rfl
                                                   have q134 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q21 14 q16 25 rfl rfl) _ _ (Tropic.spot_intro q5 q21 17 q15 25 rfl rfl) _ _ q133 (Tropic.Op.subRow q5 (max wickRatio 0) q15)
                                                   have q135 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q21 _ (@Tropic.Lin.radd q5 q21 q17 _ (Tropic.spot_intro q5 q21 15 q17 25 rfl rfl) q14 _
                                                     (Tropic.spot_intro q5 q21 12 q14 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 16 _ 25 rfl rfl) (@Tropic.Op.subRow q5 _ q14))) _ q134
                                                   have q136 := Tropic.Step.of_zero _ _ true (@Eq.refl (Obj.El (fixed ℝ)) q15)
                                                   have q137 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q5 q21 17 q15 25 rfl rfl) q136
                                                   have q138 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q135) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 17))) q137
                                                   have q139 := Tropic.Lin.ofGood _ _ true q14 false _ _ (Tropic.spot_intro q5 q21 15 q17 25 rfl rfl) (Tropic.Op.maxX q5 q14 q15)
                                                   have q144 := fun (q142 : Tropic.Good q5 true true q14) => @Iff.mp (0 < q9) (¬Tropic.Good q5 true true q9) (Tropic.Op.ltNot q5 q15 q9) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _
                                                     (@Tropic.Step.inv_good q5 q9 q14 rfl _ _) q142)
                                                   have q146 := fun (q132 : ¬Tropic.Cmp q5 q26 q14 q16) => have q140 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q21 14 q16 25 rfl rfl) q132 :);
                                                     have q141 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 15)) q139 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14))) q140 :);
                                                     (Tropic.Lin.finish q5 q21 true q14 true (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.spot_intro q5 q21 12 q14 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 15)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16)))))
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.Pack.spot (Nat.pow 25 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16))))) (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 25 17)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14)))))
                                                        (Tropic.Lin.plus _ _ _ _ _ q138 _ q141) 0 (@Tropic.checked q5 q21 _ 25 rfl rfl) q144 :)
                                                   have q149 := fun (q147 : Tropic.Good q5 false false q14) => Tropic.Step.cmp_z _ _ _ _ q31 (@Iff.mp _ _ (@Tropic.Step.inv_good q5 q9 q14 rfl _ _) q147)
                                                   have q151 := fun (q131 : ¬Tropic.Good q5 false false q17) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q146) q149 (Tropic.Op.maxComp q5 q14 q15 q131)
                                                   have q153 := fun (q127 : Tropic.Cmp q5 q26 q13 q17) => Tropic.Step.cmp_link _ _ _ _ q127 q130 (Classical.byContradiction q151)
                                                   have q154 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q21 15 q17 25 rfl rfl) q153
                                                   have q155 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q13 _) (@And.right _ _ (@trop_hsqrt _)))
                                                   have q156 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q5 q21 18 _ 25 rfl rfl) q155
                                                   have q157 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 15))) q154 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 18))) q156
                                                   have q160 := fun (q158 : Tropic.Good q5 true true q13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q112) q117 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 q12 q13 1 rfl)
                                                     (@Tropic.Step.sign_zero q5 q13 (@Tropic.Step.pow_even q5 q12 q13 1 rfl) q158))
                                                   have q162 := fun (q123 : ¬Tropic.Cmp q5 q26 q13 q14) => have q125 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q21 12 q14 25 rfl rfl) q123 :);
                                                     have q126 := (Tropic.Lin.plus _ _ _ _ _ q124 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) q125 :);
                                                     (Tropic.Lin.finish q5 q21 true q13 true (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.spot_intro q5 q21 11 q13 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 15)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16)))) (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 18)) (Tropic.Pack.spot (Nat.pow 25 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 25 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 18)))))
                                                        (Tropic.Lin.plus _ _ _ _ _ q126 _ q157) 0 (@Tropic.checked q5 q21 _ 25 rfl rfl) q160 :)
                                                   have q163 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 11 q13 25 rfl rfl) _ _ (Tropic.spot_intro q5 q21 12 q14 25 rfl rfl) (Classical.byContradiction q162) q130
                                                     (Tropic.Mag.twoMark q5 q28)
                                                   have q164 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q21 q28 _ (@Tropic.Mag.weak q5 q21 q28 q26 q10 _ (Tropic.spot_intro q5 q21 8 q10 25 rfl rfl) q12 _
                                                     (Tropic.spot_intro q5 q21 10 q12 25 rfl rfl) (Classical.byContradiction q112) q117 (Tropic.Mag.twoMark q5 q28)) 2) _ q163
                                                   have q165 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q120 _ q122) _ q164
                                                   have q167 := fun (q101 : ¬Tropic.Cmp q5 q28 q10 q7) => have q104 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q21 q28 _ q87 _ (@Tropic.Mag.strong q5 q21 q28 q28 q7 _
                                                     (Tropic.spot_intro q5 q21 3 q7 25 rfl rfl) q10 _ (Tropic.spot_intro q5 q21 8 q10 25 rfl rfl) q101 q32)) _ q103 :); have q166 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                     (Tropic.spot_intro q5 q21 3 q7 25 rfl rfl) _ _ (Tropic.spot_intro q5 q21 8 q10 25 rfl rfl) q101 q32 _ (Tropic.Mag.plus _ _ _ _ q104 _ q165) (@Tropic.checked q5 q21 _ 25 rfl rfl) :);
                                                     (Tropic.Mag.finish _ _ q166 :)
                                                   have q168 := @And.intro (Scale.Mod (QS 10000000) q20) (Scale.Mod (QS 10000000) q10) (Classical.byContradiction q100) (Classical.byContradiction q167)
                                                   have q169 := @And.intro (Scale.Mod (QS 10000000) (Slot.a hiSlot)) _ (Classical.byContradiction q85) q168
                                                   have q171 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q5 q21 q28 _ (@Tropic.Mag.negUnit q5 q21 _ (@Tropic.Mag.ofInv q5 q21 q10 _ (Tropic.spot_intro q5 q21 8 q10 25 rfl rfl) q11 _
                                                     (Tropic.spot_intro q5 q21 9 q11 25 rfl rfl) rfl q117))) 2
                                                   have q172 := Tropic.Mag.ofUnit _ _ q28 _ q65
                                                   have q174 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 7 q9 25 rfl rfl) _ _ (Tropic.spot_intro q5 q21 3 q7 25 rfl rfl) (@And.right _ _ (@QS_cmp _))
                                                     (Tropic.Step.cmp_z _ _ _ _ q31) (Tropic.Mag.rootMark q5 q28)
                                                   have q176 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 12 q14 25 rfl rfl) _ _ (Tropic.spot_intro q5 q21 14 q16 25 rfl rfl) (Classical.byContradiction q146) q149
                                                     (Tropic.Mag.twoMark q5 q28)
                                                   have q178 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q21 _ q134) _ (@Tropic.Lin.rzNeg q5 q21 _ (@Tropic.Lin.radd q5 q21 _ _ (@Tropic.spot_intro q5 q21 18 _ 25 rfl rfl) _ _ q133 q13 _
                                                     (Tropic.spot_intro q5 q21 11 q13 25 rfl rfl) (@Tropic.Op.subRow q5 q13 _)))
                                                   have q179 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q15)
                                                   have q180 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q5 q21 17 q15 25 rfl rfl) q179
                                                   have q181 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q178) (Tropic.Pack.spot (Nat.pow 25 17)) q180
                                                   have q183 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q13 _) (@And.right _ _ (@trop_hsqrt _)))
                                                   have q184 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q5 q21 18 _ 25 rfl rfl) q183
                                                   have q189 := fun (q186 : Tropic.Good q5 true true q16) => have q187 := (Tropic.Step.sign_zero _ q16 (Tropic.Op.maxY q5 q14 q15) q186 :);
                                                     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q146) q149 q187 :)
                                                   have q191 := fun (q177 : ¬Tropic.Cmp q5 q26 q16 q13) => have q182 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q21 11 q13 25 rfl rfl) q177 :);
                                                     have q185 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) q182 (Tropic.Pack.spot (Nat.pow 25 18)) q184 :);
                                                     (Tropic.Lin.finish q5 q21 true q16 true (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.spot_intro q5 q21 14 q16 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.Pack.spot (Nat.pow 25 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16)))))
                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 18)) (Tropic.Pack.spot (Nat.pow 25 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))))
                                                        (Tropic.Pack.spot (Nat.pow 25 17))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.spot (Nat.pow 25 18))))
                                                        (Tropic.Lin.plus _ _ _ _ _ q181 _ q185) 0 (@Tropic.checked q5 q21 _ 25 rfl rfl) q189 :)
                                                   have q192 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q146) q149
                                                   have q193 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 14 q16 25 rfl rfl) _ _ (Tropic.spot_intro q5 q21 11 q13 25 rfl rfl) (Classical.byContradiction q191) q192
                                                     (Tropic.Mag.twoMark q5 q28)
                                                   have q195 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzNeg q5 q21 _ (@Tropic.Lin.radd q5 q21 _ _ (@Tropic.spot_intro q5 q21 13 _ 25 rfl rfl) q12 _
                                                     (Tropic.spot_intro q5 q21 10 q12 25 rfl rfl) q10 _ (Tropic.spot_intro q5 q21 8 q10 25 rfl rfl) (@Tropic.Op.subRow q5 q10 q12)))
                                                   have q197 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q10 q12) (@And.right _ _ (@And.right _ _ hiSlot_eq)))
                                                   have q198 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q5 q21 13 _ 25 rfl rfl) q197
                                                   have q203 := fun (q200 : Tropic.Good q5 true true q12) => have q201 := (Tropic.Step.sign_zero q5 q12 (@And.left _ _ (@trop_hsqrt _)) q200 :);
                                                     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q112) q117 q201 :)
                                                   have q205 := fun (q194 : ¬Tropic.Cmp q5 q26 q12 q10) => have q196 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q21 8 q10 25 rfl rfl) q194 :);
                                                     have q199 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) q196 (Tropic.Pack.spot (Nat.pow 25 13)) q198 :);
                                                     (Tropic.Lin.finish q5 q21 true q12 true (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.spot_intro q5 q21 10 q12 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.spot (Nat.pow 25 13)))) (Tropic.Lin.plus _ _ _ _ _ q195 _ q199) 0 (@Tropic.checked q5 q21 _ 25 rfl rfl) q203 :)
                                                   have q206 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 10 q12 25 rfl rfl) _ _ (Tropic.spot_intro q5 q21 8 q10 25 rfl rfl) (Classical.byContradiction q205) q118
                                                     (Tropic.Mag.twoMark q5 q28)
                                                   have q207 := Tropic.Mag.plus _ _ _ _ q193 _ (Tropic.Mag.times _ _ _ _ q206 2)
                                                   have q208 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q21 q28 _ (@Tropic.Mag.ofUnit q5 q21 q28 _ q119) _ (@Tropic.Mag.ofUnit q5 q21 q28 _ q121)) _ (Tropic.Mag.plus _ _ _ _ q176 _ q207)
                                                   have q210 := fun (q170 : ¬Tropic.Cmp q5 q28 q11 q7) => have q173 := (Tropic.Mag.strong _ _ q28 _ _ _ (Tropic.spot_intro q5 q21 3 q7 25 rfl rfl) _ _
                                                     (Tropic.spot_intro q5 q21 9 q11 25 rfl rfl) q170 q32 :); have q175 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q172 _ q171) _ (Tropic.Mag.plus _ _ _ _ q173 _ q174) :);
                                                     have q209 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 3 q7 25 rfl rfl) _ _ (Tropic.spot_intro q5 q21 9 q11 25 rfl rfl) q170 q32 _ (Tropic.Mag.plus _ _ _ _ q175 _ q208)
                                                     (@Tropic.checked q5 q21 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q209 :)
                                                   have q218 := fun (q214 : Tropic.Good q5 false false q6) => have q215 := (Iff.mpr (Tropic.Step.inv_good q5 q6 q8 rfl false false) q214 :); have q216 := (Iff.mp
                                                     (Tropic.Step.inv_good q5 q6 q8 rfl true true) (Tropic.Step.of_zero q5 q8 true q215) :);
                                                     (@Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q15 q6) (HB.ell_pos (Slot.I hiSlot)) q216 :)
                                                   have q219 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q5 q21 2 q6 25 rfl rfl) _ _ (Tropic.spot_intro q5 q21 4 q8 25 rfl rfl) rfl q218
                                                   let q220 := Tropic.Mag.join q5 q28 q2
                                                   have q221 := Tropic.Mag.ofUnit _ _ q220 _ (Tropic.Mag.negUnit _ _ _ q219)
                                                   have q222 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q5 q21 5 q2 25 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q3 25 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q58)
                                                   have q223 := Tropic.Mag.plus _ _ _ _ q221 _ (Tropic.Mag.ofUnit _ _ q220 _ q222)
                                                   have q224 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q21 _ _ q65) _ q223
                                                   have q225 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q220)
                                                   have q226 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q21 6 _ 25 rfl rfl) q225
                                                   have q229 := fun (q227 : Tropic.Good q5 false false q3) => Tropic.Step.cmp_z _ _ _ _ q58 (@Iff.mp _ _ (@Tropic.Step.inv_good q5 q2 q3 rfl _ _) q227)
                                                   have q234 := Tropic.Mag.ofUnit _ _ q220 _ (Tropic.Mag.negUnit _ _ _ q65)
                                                   have q235 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q5 q21 8 q10 25 rfl rfl) _ _ (Tropic.spot_intro q5 q21 9 q11 25 rfl rfl) rfl q117
                                                   have q236 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q220 _ q235) 2
                                                   have q239 := fun (q237 : Tropic.Good q5 false false q11) => @Iff.mp (0 < q10) (¬Tropic.Good q5 true true q10) (Tropic.Op.ltNot q5 q15 q10) (Slot.t_pos hiSlot) (@Iff.mp _ _
                                                     (Tropic.Step.inv_good q5 q10 q11 rfl true true) (@Tropic.Step.of_zero q5 q11 _ q237))
                                                   have q240 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q220)
                                                   have q241 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 9 q11 25 rfl rfl) _ _ (Tropic.spot_intro q5 q21 3 q7 25 rfl rfl) (Classical.byContradiction q210) q239 q240
                                                   have q242 := Tropic.Mag.plus _ _ _ _ q236 _ (Tropic.Mag.times _ _ _ _ q241 2)
                                                   have q243 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q21 q220 _ (@Tropic.Mag.ofUnit q5 q21 q220 _ (Tropic.Mag.negUnit _ _ _ q119)) _ (@Tropic.Mag.ofUnit q5 q21 q220 _
                                                     (Tropic.Mag.negUnit _ _ _ q121))) _ (@Tropic.Mag.plus q5 q21 q220 _ (@Tropic.Mag.times q5 q21 q220 _ (@Tropic.Mag.weak q5 q21 q220 q26 q10 _
                                                     (Tropic.spot_intro q5 q21 8 q10 25 rfl rfl) q12 _ (Tropic.spot_intro q5 q21 10 q12 25 rfl rfl) (Classical.byContradiction q112) q117 (Tropic.Mag.twoMark q5 q220)) 2) _
                                                     (@Tropic.Mag.weak q5 q21 q220 q26 q13 _ (Tropic.spot_intro q5 q21 11 q13 25 rfl rfl) q14 _ (Tropic.spot_intro q5 q21 12 q14 25 rfl rfl) (Classical.byContradiction q162) q130
                                                     (Tropic.Mag.twoMark q5 q220)))
                                                   have q244 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q234 _ q242) _ q243
                                                   have q245 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 3 q7 25 rfl rfl) _ _ (Tropic.spot_intro q5 q21 7 q9 25 rfl rfl) q31 q32 _ q244 (@Tropic.checked q5 q21 _ 25 rfl rfl)
                                                   have q249 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q6 q3) (@And.left _ _ (@And.right _ _ hiSlot_eq)))
                                                   have q253 := fun (q251 : Tropic.Good q5 true true q3) => @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 q15 q2) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _
                                                     (@Tropic.Step.inv_good q5 q2 q3 rfl _ _) q251)
                                                   have q255 := fun (q1 : ¬Slot.Good (QS 10000000) hiSlot) => have q213 := (fun (q27 : Tropic.Cmp q5 q28 q8 q7) => have q211 := (@And.intro (Scale.Mod (QS 10000000) q11) (Scale.Mod
                                                     (QS 10000000) q8) (Classical.byContradiction q210) q27 :); have q212 := (@And.intro (Slot.Mod (QS 10000000) hiSlot) _ q169 q211 :); (q1 q212 :) :); have q247 := (fun
                                                     (q25 : Tropic.Cmp q5 q26 q3 q6) => have q230 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 1 q3 25 rfl rfl) _ _ (Tropic.spot_intro q5 q21 2 q6 25 rfl rfl) q25 q229
                                                     (Tropic.Mag.twoMark q5 q220) :); have q231 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q21 q220 q26 q2 _ (Tropic.spot_intro q5 q21 5 q2 25 rfl rfl) _ _
                                                     (@Tropic.spot_intro q5 q21 6 _ 25 rfl rfl) (Tropic.Step.cost_lb q5 q2) (Tropic.Step.cmp_z _ _ _ _ q58) (@Tropic.Mag.twoMark q5 q220)) _ q230 :);
                                                     have q232 := (Tropic.Mag.plus _ _ _ _ q224 _ (Tropic.Mag.plus _ _ _ _ q226 _ q231) :); have q233 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 3 q7 25 rfl rfl) _ _
                                                     (Tropic.spot_intro q5 q21 4 q8 25 rfl rfl) q213 q32 _ q232 (@Tropic.checked q5 q21 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q233 q245) :) :);
                                                     have q248 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q21 2 q6 25 rfl rfl) q247 :); have q250 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 25 2))) q248 (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q22 q249) :);
                                                     (Tropic.Lin.finish q5 q21 true q3 true (Tropic.Pack.spot (Nat.pow 25 1)) (@Tropic.spot_intro _ _ 1 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 25 2))) (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q250) 0 (@Tropic.checked q5 q21 _ 25 rfl rfl) q253 :)
                                                   exact Classical.byContradiction q255)

end OAI.NumberTheory.RankCircuits.Igneous
