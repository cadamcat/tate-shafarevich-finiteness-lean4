-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
-- OAI.NumberTheory.EllipticRank: added Horizon trigger.
public import OAI.NumberTheory.RankCircuits.ScaleSeq

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA Growth ScaleSeq

def powerN (i e : ℕ) : ℕˢ := QN i ^ e

theorem powerN_cast (i e : ℕ) :
    (powerN i e : ℝˢ) = Q i ^ e := by
  unfold powerN Q
  (suffices q0 : ∀ (capture : ℕ), Nat.cast (capture ^ e) = HPow.hPow (α := ℝ) (Nat.cast capture) e from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := QN i
      have q5 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow e q4
      have q9 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow e (hnatCast q4)
      have q17 := fun (q1 : ShelfModel.Stage) => have q15 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q4 ^ e) _ (fun i => q2 i ^ e) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q6) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast (q4 ^ e)) _ q7 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q6 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
        (hnatCast q4) _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.tr_eq _ _ (hnatCast (q4 ^ e)) _ _ _ q8 (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q11) :); have q14 := (Transfer.finish _ _ q12
        (fun (q13 : ShelfModel.Sample) => q0 (q2 q13)) :); (Transfer.doneBase q1 _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q15 :)
      exact Transfer.doneClose _ _ q17); intro capture)
  norm_cast

theorem powerN_pos (i e : ℕ) : 0 < powerN i e := by
  unfold powerN
  exact pow_pos (QN_pos i) _

/-- Basic width unit, Q 0. -/
abbrev U : ℝˢ := Q 0
abbrev UN : ℕˢ := QN 0
theorem UN_cast : (UN : ℝˢ) = U := QN_cast _

/-- Ramp width. -/
abbrev W : ℝˢ := U ^ 1024
abbrev WN : ℕˢ := powerN 0 1024
theorem WN_cast : (WN : ℝˢ) = W := powerN_cast ..

/-- Initial ZOOM radius. -/
abbrev T : ℝˢ := U ^ 922
abbrev TN : ℕˢ := powerN 0 922
theorem TN_cast : (TN : ℝˢ) = T := powerN_cast ..

/-- Deck depth. -/
abbrev J : ℝˢ := Q 200
abbrev JN : ℕˢ := QN 200
theorem JN_cast : (JN : ℝˢ) = J := QN_cast ..

/-- Row reserve per group. -/
abbrev copies : ℝˢ := Q 450
abbrev copiesN : ℕˢ := QN 450
theorem copiesN_cast : (copiesN : ℝˢ) = copies := QN_cast ..

/-- Basic marker dimension. -/
abbrev m : ℝˢ := Q 500 ^ 1000
abbrev mN : ℕˢ := powerN 500 1000
theorem mN_cast : (mN : ℝˢ) = m := powerN_cast ..

/-- Mask budget scale. -/
abbrev breadth : ℝˢ := Q 500 ^ 5
abbrev breadthN : ℕˢ := powerN 500 5
theorem breadthN_cast : (breadthN : ℝˢ) = breadth := powerN_cast ..

/-- Signal buffer in ramp/MS marker shear. -/
abbrev noiseCut : ℝˢ := Q 0 ^ 10
abbrev noiseCutN : ℕˢ := powerN 0 10
theorem noiseCutN_cast : (noiseCutN : ℝˢ) = noiseCut := powerN_cast ..

/-- Bound for scores of seeds/ignitions. -/
abbrev seedCap : ℝˢ := Q 1000
abbrev seedCapN : ℕˢ := QN 1000
theorem seedCapN_cast : (seedCapN : ℝˢ) = seedCap := QN_cast ..

/-- Carrier bit-length in main slots (n). -/
abbrev pencilWidth : ℝˢ := Q 1000000000
abbrev pencilWidthN : ℕˢ := QN 1000000000
theorem pencilWidthN_cast : (pencilWidthN : ℝˢ) = pencilWidth := QN_cast ..

/-- Frame-entry allowance. -/
abbrev frameCap : ℝˢ := Q 700

/-- Long clock range allowance. -/
abbrev clockCap : ℝˢ := W ^ 4

/-- High frequency reference. -/
abbrev anchorFreq : ℝˢ := Q 2000000

/-- Anchor operational precision scale. -/
abbrev gS : Scale := QS 1000000

theorem bigExp {x : ℝˢ} (p : 0 < x) (h : 1 ≺ x) :
    0 < hexp x ∧ 1 ≺ₐ[x] hexp x :=
  ⟨by (suffices q0 : ∀ {x : ℝ}, 0 < Real.exp x from (by
          set_option backward.isDefEq.respectTransparency false in
          have q13 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q11 := (fun
            (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
            (hexp._proof_1 x) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hexp x) _ (fun i => Real.exp (q2 i)) q4 q6 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :);
            have q10 := (Transfer.finish _ _ q8 (fun (q9 : ShelfModel.Sample) => @q0 (q2 q9)) :); (Transfer.doneBase q1 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q11 :)
          exact Transfer.doneClose _ _ q13); clear x p h; intro x); exact Real.exp_pos _, hexp_fast _ p h⟩

theorem expGap {x y : ℝˢ} (h : x ≺ y) (p : 0 < y) (b : 1 ≺ y) :
    1 ≺ₐ[hexp x] hexp y := by
  by_cases e : 2 ≤ hexp x
  · exact hexp_gap x y e p h
  · have : 0 < hexp x := by (suffices q0 : ∀ {x : ℝ}, 0 < Real.exp x from (by
                                set_option backward.isDefEq.respectTransparency false in
                                have q13 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q11 := (fun
                                  (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                  have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 x) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hexp x) _ (fun i => Real.exp (q2 i)) q4 q6 :);
                                  have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q10 := (Transfer.finish _ _ q8 (fun (q9 : ShelfModel.Sample) => @q0 (q2 q9)) :); (Transfer.doneBase q1 _ q10 :) :);
                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q11 :)
                                exact Transfer.doneClose _ _ q13); clear x h e; intro x); exact Real.exp_pos _
    (set_option backward.isDefEq.respectTransparency false in
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     let q5 := Tropic.Step.one q4
     let q8 := Tropic.Step.zero q4
     have q10 := fun (q7 : Tropic.Good q4 false false (hexp y)) => @Iff.mp (0 < hexp y) (¬Tropic.Good q4 true true (hexp y)) (Tropic.Op.ltNot q4 q8 (hexp y)) (And.left (bigExp p b)) (Tropic.Step.of_zero q4 (hexp y) true q7)
     let q12 := Tropic.Step.cost q4 (hexp x)
     have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q14 := Tropic.Op.sub q4 2 (hexp x)
     let q15 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q12) (Tropic.fork q4 1 (fun h => q5) fun h => hexp x)) (Tropic.fork q4 3 (fun h => hexp y) (Tropic.fork q4 4 (fun h => 2) fun h => q14)) }
     have q16 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl)
     have q17 := Tropic.Mag.ofUnit _ _ y _ (Tropic.Mag.negUnit _ _ _ q16)
     let q19 := Tropic.Step.two q4
     have q22 := fun (q20 : Tropic.Good q4 false false (hexp x)) => @Iff.mp (0 < hexp x) (¬Tropic.Good q4 true true (hexp x)) (Tropic.Op.ltNot q4 q8 (hexp x)) this (Tropic.Step.of_zero q4 (hexp x) true q20)
     have q23 := Tropic.Step.cmp_link _ q19 _ _ (Tropic.Step.cost_lb q4 (hexp x)) q22
     have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.rscale q4 q15 _ _ (@Tropic.spot_intro q4 q15 4 _ 11 rfl rfl) q5 _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2))) _
       (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.radd q4 q15 q14 _ (@Tropic.spot_intro q4 q15 5 q14 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 2 (hexp x) 11 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 4 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
     have q36 := fun (q34 : ¬Tropic.Good q4 true false q14) => Iff.mp (Iff.refl (¬2 ≤ hexp x)) e (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ _) (@Tropic.Step.sign_cover q4 q14 q34))
     have q37 := Tropic.Lin.ofGood q4 q15 true (hexp x) false q14 (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.spot_intro q4 q15 5 q14 11 rfl rfl) (Classical.byContradiction q36)
     have q41 := fun (q30 : ¬Tropic.Cmp q4 q19 (hexp x) q5) => have q32 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl) q30 :); have q33 := (Tropic.Lin.times q4 q15 true (hexp x) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 1))) q32 2 :); have q38 := (Tropic.Lin.plus q4 q15 true (hexp x) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) 2) q33 (Tropic.Pack.spot (Nat.pow 11 5)) q37 :);
       have q39 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true (hexp x) _ q31) _ q38 :);
       (Tropic.Lin.finish q4 q15 true (hexp x) true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q4 q15 2 (hexp x) 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
          (Tropic.Pack.spot (Nat.pow 11 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot
          (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) 2) (Tropic.Pack.spot (Nat.pow 11 5)))) q39 0
          (@Tropic.checked q4 q15 _ 11 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q4 q8 (hexp x)) this) :)
     have q42 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 2 (hexp x) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl) (Classical.byContradiction q41) q22 (Tropic.Mag.twoMark q4 y)
     have q47 := fun (q1 : ¬Much (hexp x) 1 (hexp y)) => have q6 := (fun (q2 : ¬Tropic.Cmp q4 (hexp x) (hexp y) q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q2) :); have q11 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q6) q10 :);
       have q28 := (fun (q18 : Tropic.Cmp q4 q19 q12 q5) => have q24 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q12 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl) q18 q23 (Tropic.Mag.twoMark q4 y) :);
       have q25 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q12 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q17 _ q24) (@Tropic.checked q4 q15 _ 11 rfl rfl) :); have q26 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q4 q15 3 (hexp y) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl) (Classical.byContradiction q6) q10 q25 :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl) _ _
       (Tropic.spot_intro q4 q15 3 (hexp y) 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (bigExp p b))) q11 _ q26 (@Tropic.checked q4 q15 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q27 :) :);
       have q29 := (Tropic.Mag.weak q4 q15 y q19 q12 (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.spot_intro q4 q15 0 q12 11 rfl rfl) (hexp x) (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q4 q15 2 (hexp x) 11 rfl rfl)
       (Tropic.Step.cost_ub _ _ q28) q23 (Tropic.Mag.twoMark q4 y) :); have q43 := (Tropic.Mag.plus _ _ _ _ q17 _ (Tropic.Mag.plus _ _ _ _ q29 _ q42) :); have q44 := (Tropic.Mag.forceMark _ _ _ _ _
       (@Tropic.spot_intro q4 _ 0 _ 11 rfl rfl) _ q43 (@Tropic.checked q4 q15 _ 11 rfl rfl) :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 3 (hexp y) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl)
       (Classical.byContradiction q6) q10 q44 :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
       (@bigExp y p b))) q11 _ q45 (@Tropic.checked q4 q15 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q46 :)
     exact Classical.byContradiction q47)

theorem log_gap_lt {x y : ℝˢ} (hx : 0 < x) (hy : 0 < y)
    (h : hlog x ≺ hlog y) (p : 0 < hlog y) (b : 1 ≺ hlog y) :
    1 ≺ₐ[x] y := by
  have a := expGap h p b
  rwa [show hexp (hlog x) = x by (suffices q0 : ∀ {x : ℝ}, 0 < x → Real.exp (Real.log x) = x from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     have q19 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :);
                                       have q17 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                       ρ.1.2 < ρ.2) _ _ q5 :); have q16 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q2
                                       (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 x) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                       (fixed ℝ) _ (hlog x) _ (fun i => Real.log (q2 (q7.run i))) (@Transfer.Prog.models_empty q7.stage) q10 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 (hlog x)) _ q11 :);
                                       have q13 := (Transfer.tr_eq _ _ (hexp (hlog x)) _ _ _ q12 (Rep.reidx q3 q7) :); have q15 := (Transfer.finish _ _ q13 (fun (q14 : ShelfModel.Sample) => q0 (q8 q14)) :);
                                       (Transfer.doneBase q7.stage _ q15 :) :); (Transfer.dischargeProof _ _ _ hx _ q6 q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q17 :)
                                     exact Transfer.doneClose _ _ q19); clear x hx h a; intro x hx); exact Real.exp_log hx,
    show hexp (hlog y) = y by (suffices q0 : ∀ {y : ℝ}, 0 < y → Real.exp (Real.log y) = y from (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  have q19 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q17 := (fun
                                    (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 y q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                    ρ.1.2 < ρ.2) _ _ q5 :); have q16 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ (fun i => q2
                                    (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 y) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                    (fixed ℝ) _ (hlog y) _ (fun i => Real.log (q2 (q7.run i))) (@Transfer.Prog.models_empty q7.stage) q10 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 (hlog y)) _ q11 :);
                                    have q13 := (Transfer.tr_eq _ _ (hexp (hlog y)) _ _ _ q12 (Rep.reidx q3 q7) :); have q15 := (Transfer.finish _ _ q13 (fun (q14 : ShelfModel.Sample) => q0 (q8 q14)) :);
                                    (Transfer.doneBase q7.stage _ q15 :) :); (Transfer.dischargeProof _ _ _ hy _ q6 q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q17 :)
                                  exact Transfer.doneClose _ _ q19); clear y hy h p b a; intro y hy); exact Real.exp_log hy] at a

/-- Ē(i) = exp(U ^ (i+1)). Later sizes grow on the deck-depth base. -/
def expU (i : ℕ) : ℝˢ := hexp (U ^ (i+1))

/-- Ġ(i) = exp(J ^ (i+1)). -/
def expJ (i : ℕ) : ℝˢ := hexp (J ^ (i+1))

private theorem rising (x : ℝˢ) (p : 0 < x) (b : 1 ≺ x) (i : ℕ) :
    x ≤ x^(i+1) :=
  le_self_pow₀ (by (set_option backward.isDefEq.respectTransparency false in
                    have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                    have q4 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) x) (Tropic.fork q3 1 (fun h => x) fun h => Tropic.Step.one q3) }) 0 (Tropic.Op.sub q3
                      (Tropic.Step.one q3) x) 7 rfl rfl
                    have q5 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) x) (Tropic.fork q3 1 (fun h => x) fun h => Tropic.Step.one q3) }) 1 x 7 rfl rfl
                    have q6 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) x) (Tropic.fork q3 1 (fun h => x) fun h => Tropic.Step.one q3) }) 2 (Tropic.Step.one q3) 7 rfl rfl
                    have q7 := Tropic.Lin.radd _ _ _ _ q4 _ _ q5 _ _ q6 (Tropic.Op.subRow q3 (Tropic.Step.one q3) x)
                    have q8 := Tropic.Lin.ofZero _ _ true x _ (Tropic.Lin.rzNeg _ _ _ q7)
                    have q13 := Tropic.Lin.ofSmall _ _ true _ true _ _ q6 (@Iff.mp _ _ (@Iff.refl _) b)
                    have q15 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) x) (Tropic.fork q3 1 (fun h => x) fun h => Tropic.Step.one q3) }) (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) 1))) 7 rfl rfl
                    have q16 := @Iff.mp (0 < x) (¬Tropic.Good q3 true true x) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) x) p
                    have q18 := fun (q1 : ¬1 ≤ x) => have q11 := (fun (q9 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 (Tropic.Step.one q3) x)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ x) (@Tropic.Step.sign_cover q3 _ q9)) :);
                      have q12 := (Tropic.Lin.ofGood _ _ _ x _ _ _ q4 (Classical.byContradiction q11) :); have q14 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q13 (Tropic.Pack.spot (Nat.pow 7 0)) q12 :);
                      (Tropic.Lin.finish q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) x) (Tropic.fork q3 1 (fun h => x) fun h => Tropic.Step.one q3) }) true x true (Tropic.Pack.spot
                         (Nat.pow 7 1)) q5 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))
                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Lin.plus _ _ _ _ _ q8 _ q14) 0 q15 q16 :)
                    exact Classical.byContradiction q18)) (Nat.succ_ne_zero i)

set_option maxHeartbeats 4000000 in
private theorem rise_gap (x : ℝˢ) (p : 0 < x) (b : 1 ≺ x)
    (i j : ℕ) (h : i < j) :
    1 ≺ₐ[hexp (x^(i+1))] hexp (x^(j+1)) := by
  have a : x^(i+1) * x ≤ x^(j+1) :=
    pow_succ x _ ▸ pow_le_pow_right₀ (by (set_option backward.isDefEq.respectTransparency false in
                                          have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                          have q4 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) x) (Tropic.fork q3 1 (fun h => x) fun h => Tropic.Step.one q3) }) 0
                                            (Tropic.Op.sub q3 (Tropic.Step.one q3) x) 7 rfl rfl
                                          have q5 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) x) (Tropic.fork q3 1 (fun h => x) fun h => Tropic.Step.one q3) }) 1 x 7 rfl rfl
                                          have q6 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) x) (Tropic.fork q3 1 (fun h => x) fun h => Tropic.Step.one q3) }) 2
                                            (Tropic.Step.one q3) 7 rfl rfl
                                          have q7 := Tropic.Lin.radd _ _ _ _ q4 _ _ q5 _ _ q6 (Tropic.Op.subRow q3 (Tropic.Step.one q3) x)
                                          have q8 := Tropic.Lin.ofZero _ _ true x _ (Tropic.Lin.rzNeg _ _ _ q7)
                                          have q13 := Tropic.Lin.ofSmall _ _ true _ true _ _ q6 (@Iff.mp _ _ (@Iff.refl _) b)
                                          have q15 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) x) (Tropic.fork q3 1 (fun h => x) fun h => Tropic.Step.one q3) })
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 7 1))) 1))) 7 rfl rfl
                                          have q16 := @Iff.mp (0 < x) (¬Tropic.Good q3 true true x) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) x) p
                                          have q18 := fun (q1 : ¬1 ≤ x) => have q11 := (fun (q9 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 (Tropic.Step.one q3) x)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ x)
                                            (@Tropic.Step.sign_cover q3 _ q9)) :); have q12 := (Tropic.Lin.ofGood _ _ _ x _ _ _ q4 (Classical.byContradiction q11) :); have q14 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 7 2))) q13 (Tropic.Pack.spot (Nat.pow 7 0)) q12 :); (Tropic.Lin.finish q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) x) (Tropic.fork q3 1
                                                                                                            (fun h => x) fun h => Tropic.Step.one q3) }) true x true (Tropic.Pack.spot (Nat.pow 7 1)) q5 (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap
                                                                                                            (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot
                                                                                                            (Nat.pow 7 0)))) (Tropic.Lin.plus _ _ _ _ _ q8 _ q14) 0 q15 q16 :)
                                          exact Classical.byContradiction q18)) (by omega)
  have := rising x p b i
  apply expGap <;> (first
                    | (set_option backward.isDefEq.respectTransparency false in
                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                       let q3 := x ^ (i + 1)
                       let q4 := x ^ (j + 1)
                       have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                       let q8 := Tropic.Step.one q7
                       have q10 := fun (q5 : Tropic.Good q7 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q5)
                       let q12 := Tropic.Step.two q7
                       let q15 := q3 * x
                       let q16 := Tropic.Op.sub q7 q15 q4
                       let q17 := Tropic.Op.sub q7 x q3
                       let q18 : (Tropic.Basis q7) := { base := 11, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q8) (Tropic.fork q7 1 (fun h => x) fun h => q4)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => q3) fun h => q15)
                         (Tropic.fork q7 5 (fun h => q16) fun h => q17)) }
                       have q20 := @Iff.mp _ (Tropic.Good q7 true true q16) (Tropic.Op.leSub q7 q15 q4) a
                       have q21 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q7 q18 5 q16 11 rfl rfl) q20
                       have q27 := @Iff.mp _ (Tropic.Good q7 true true q17) (Tropic.Op.leSub q7 x q3) this
                       have q28 := Tropic.Lin.ofGood _ _ _ x _ _ _ (Tropic.spot_intro q7 q18 6 q17 11 rfl rfl) q27
                       have q32 := fun (q25 : ¬Tropic.Promo q7 true x q3) => have q26 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q18 3 q3 11 rfl rfl) q25 :); have q29 := (Tropic.Lin.plus q7 q18 true x (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 11 3))) q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) q28 :); have q30 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q18 _ x _ (@Tropic.Lin.radd q7 q18 q17 _
                         (@Tropic.spot_intro q7 q18 6 q17 11 rfl rfl) q3 _ (@Tropic.spot_intro q7 q18 3 q3 11 rfl rfl) x _ (Tropic.spot_intro q7 q18 1 x 11 rfl rfl) (@Tropic.Op.subRow q7 x q3))) _ q29 :);
                         (Tropic.Lin.finish q7 q18 true x true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q7 q18 1 x 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6))
                            (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 11 6))))) q30 0 (@Tropic.checked q7 q18 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 _ x) p) :)
                       have q33 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q32)
                       have q34 := @Iff.mp _ (¬Tropic.Cmp q7 q12 x q8) (Iff.refl (¬Grow 2 x 1)) b
                       have q35 := Tropic.Step.cmp_link _ q12 _ _ q33 (Tropic.Step.cmp_z _ _ _ _ q34)
                       have q38 := fun (q36 : ¬Tropic.Good q7 true false q3) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q32) (Tropic.Step.sign_cover _ _ q36)
                       have q41 := fun (q39 : ¬Tropic.Good q7 true false x) => @Iff.mp (0 < x) (¬Tropic.Good q7 true true x) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) x) p (Tropic.Step.sign_cover _ _ q39)
                       have q42 := Tropic.Step.prod_sign q7 q3 x q15 rfl false false (Classical.byContradiction q38) (Classical.byContradiction q41)
                       have q44 := fun (q24 : Tropic.Good q7 true true q15) => Tropic.Step.prod_nz q7 q3 x q15 rfl q35 (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Step.sign_zero _ _ q42 q24)
                       have q46 := fun (q14 : ¬Tropic.Promo q7 true q15 q4) => have q19 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q18 2 q4 11 rfl rfl) q14 :); have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 11 2))) q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q21 :); have q23 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 _ _ q15 _ (@Tropic.Lin.radd q7 _ _ _
                         (@Tropic.spot_intro q7 _ 5 _ 11 rfl rfl) q4 _ (@Tropic.spot_intro q7 _ 2 q4 11 rfl rfl) q15 _ (@Tropic.spot_intro q7 _ 4 q15 11 rfl rfl) (@Tropic.Op.subRow q7 q15 q4))) _ q22 :);
                         (Tropic.Lin.finish q7 q18 true q15 true (Tropic.Pack.spot (Nat.pow 11 4)) (@Tropic.spot_intro q7 _ 4 q15 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5))
                            (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 11 5))))) q23 0 (@Tropic.checked q7 q18 _ 11 rfl rfl) q44 :)
                       have q47 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q46)
                       have q48 := Tropic.Step.prod_nz q7 q3 x q15 rfl q35 (Tropic.Step.cmp_z _ _ _ _ q34)
                       have q51 := Tropic.Mag.ofUnit _ _ q12 _ (@Tropic.Mag.negUnit q7 q18 _ (@Tropic.Mag.ofMul q7 q18 q3 _ (Tropic.spot_intro q7 q18 3 q3 11 rfl rfl) x _ (Tropic.spot_intro q7 q18 1 x 11 rfl rfl) q15 _
                         (@Tropic.spot_intro q7 q18 4 q15 11 rfl rfl) rfl q48))
                       have q52 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q7 q18 4 q15 11 rfl rfl) _ _ (Tropic.spot_intro q7 q18 2 q4 11 rfl rfl) q47 q48 (Tropic.Mag.rootMark q7 q12)
                       have q54 := Tropic.checked q7 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                         (Nat.pow 11 0)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                         (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 11 4))))))) 11 rfl rfl
                       have q56 := fun (q1 : ¬Much 2 q3 q4) => have q13 := (fun (q11 : ¬Tropic.Cmp q7 q12 q4 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q11) :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _
                         (Tropic.spot_intro q7 q18 2 q4 11 rfl rfl) _ _ (Tropic.spot_intro q7 q18 3 q3 11 rfl rfl) (Classical.byContradiction q13) (Tropic.Step.cmp_link _ q12 _ _ q47 q48) (Tropic.Mag.rootMark q7 q12) :);
                         have q50 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 0 q8 11 rfl rfl))) _ q49 :); have q53 := (Tropic.Mag.plus _ _ _ _ q50 _
                         (Tropic.Mag.plus _ _ _ _ q51 _ q52) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q8 11 rfl rfl) _ _ (Tropic.spot_intro q7 q18 1 x 11 rfl rfl) q34 q10 _ q53 q54 :);
                         (Tropic.Mag.finish _ _ q55 :)
                       exact Classical.byContradiction q56)
                    | (set_option backward.isDefEq.respectTransparency false in
                       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                       let q6 := x ^ (i + 1)
                       let q7 := q6 * x
                       let q8 : (Tropic.Basis q4) := { base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q7 (x ^ (j + 1))) (Tropic.fork q4 1 (fun h => x ^ (j + 1)) fun h => q7)) (Tropic.fork q4 3 (fun h =>
                         Tropic.Op.sub q4 x q6) (Tropic.fork q4 4 (fun h => q6) fun h => x)) }
                       have q9 := Tropic.spot_intro q4 q8 1 (x ^ (j + 1)) 7 rfl rfl
                       have q11 := Tropic.spot_intro q4 q8 0 (Tropic.Op.sub q4 q7 (x ^ (j + 1))) 7 rfl rfl
                       have q12 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q7 (x ^ (j + 1)))) (Tropic.Op.leSub q4 q7 (x ^ (j + 1))) a
                       have q14 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.radd q4 q8 _ _ q11 _ _ q9 q7 _ (@Tropic.spot_intro q4 q8 2 q7 7 rfl rfl) (@Tropic.Op.subRow q4 q7 _))
                       have q18 := Tropic.spot_intro q4 q8 3 (Tropic.Op.sub q4 x q6) 7 rfl rfl
                       have q19 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 x q6)) (Tropic.Op.leSub q4 x q6) this
                       have q23 := fun (q16 : ¬Tropic.Promo q4 true x q6) => have q17 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q8 4 q6 7 rfl rfl) q16 :); have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 7 4))) q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ x _ _ _ q18 q19) :); have q21 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q8 _ x _
                         (@Tropic.Lin.radd q4 q8 _ _ (@Tropic.spot_intro q4 q8 3 _ 7 rfl rfl) q6 _ (@Tropic.spot_intro q4 q8 4 q6 7 rfl rfl) x _ (Tropic.spot_intro q4 q8 5 x 7 rfl rfl) (@Tropic.Op.subRow q4 x q6))) _ q20 :);
                         (Tropic.Lin.finish q4 q8 true x true (Tropic.Pack.spot (Nat.pow 7 5)) (Tropic.spot_intro q4 q8 5 x 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot
                            (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q21 0
                            (@Tropic.checked q4 q8 _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ x) p) :)
                       have q24 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q23)
                       have q25 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                       have q26 := @Iff.mp _ (¬Tropic.Cmp q4 (Tropic.Step.two q4) x (Tropic.Step.one q4)) (Iff.refl (¬Grow 2 x 1)) b
                       have q27 := Tropic.Step.cmp_link _ (Tropic.Step.two q4) _ _ q24 (Tropic.Step.cmp_z _ _ _ _ q26)
                       have q30 := fun (q28 : ¬Tropic.Good q4 true false q6) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q23) (Tropic.Step.sign_cover _ _ q28)
                       have q33 := fun (q31 : ¬Tropic.Good q4 true false x) => @Iff.mp (0 < x) (¬Tropic.Good q4 true true x) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) x) p (Tropic.Step.sign_cover _ _ q31)
                       have q34 := Tropic.Step.prod_sign q4 q6 x q7 rfl false false (Classical.byContradiction q30) (Classical.byContradiction q33)
                       have q36 := fun (q15 : Tropic.Good q4 true true q7) => Tropic.Step.prod_nz q4 q6 x q7 rfl q27 (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Step.sign_zero _ _ q34 q15)
                       have q38 := fun (q1 : ¬0 < x ^ (j + 1)) => have q5 := (fun (q2 : ¬Tropic.Good q4 true true (x ^ (j + 1))) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ _) q2) :); have q10 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q9
                         (Classical.byContradiction q5) :); have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q10 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                         (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q11 q12) :); (Tropic.Lin.finish q4 q8 true q7 true (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) (Tropic.Lin.plus _ _ _ _ _ q14 _ q13) 0
                                                                           (@Tropic.checked q4 q8 _ 7 rfl rfl) q36 :)
                       exact Classical.byContradiction q38)
                    | (set_option backward.isDefEq.respectTransparency false in
                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                       let q3 := x ^ (j + 1)
                       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                       let q7 := Tropic.Step.one q6
                       have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                       let q11 := Tropic.Step.two q6
                       let q14 := x ^ (i + 1)
                       let q15 := q14 * x
                       let q16 := Tropic.Op.sub q6 q15 q3
                       let q17 := Tropic.Op.sub q6 x q14
                       let q18 : (Tropic.Basis q6) := { base := 15, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => x) fun h => q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q14) fun h => q15)
                         (Tropic.fork q6 5 (fun h => q16) fun h => q17)) }
                       have q20 := @Iff.mp _ (Tropic.Good q6 true true q16) (Tropic.Op.leSub q6 q15 q3) a
                       have q21 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q6 q18 5 q16 15 rfl rfl) q20
                       have q27 := @Iff.mp _ (Tropic.Good q6 true true q17) (Tropic.Op.leSub q6 x q14) this
                       have q28 := Tropic.Lin.ofGood _ _ _ x _ _ _ (Tropic.spot_intro q6 q18 6 q17 15 rfl rfl) q27
                       have q32 := fun (q25 : ¬Tropic.Promo q6 true x q14) => have q26 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q18 3 q14 15 rfl rfl) q25 :); have q29 := (Tropic.Lin.plus q6 q18 true x (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 15 3))) q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q28 :); have q30 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ x _ (@Tropic.Lin.radd q6 q18 q17 _
                         (@Tropic.spot_intro q6 q18 6 q17 15 rfl rfl) q14 _ (@Tropic.spot_intro q6 q18 3 q14 15 rfl rfl) x _ (Tropic.spot_intro q6 q18 1 x 15 rfl rfl) (@Tropic.Op.subRow q6 x q14))) _ q29 :);
                         (Tropic.Lin.finish q6 q18 true x true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q6 q18 1 x 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6))
                            (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 15 6))))) q30 0 (@Tropic.checked q6 q18 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ x) p) :)
                       have q33 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q32)
                       have q34 := @Iff.mp _ (¬Tropic.Cmp q6 q11 x q7) (Iff.refl (¬Grow 2 x 1)) b
                       have q35 := Tropic.Step.cmp_link _ q11 _ _ q33 (Tropic.Step.cmp_z _ _ _ _ q34)
                       have q38 := fun (q36 : ¬Tropic.Good q6 true false q14) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q32) (Tropic.Step.sign_cover _ _ q36)
                       have q41 := fun (q39 : ¬Tropic.Good q6 true false x) => @Iff.mp (0 < x) (¬Tropic.Good q6 true true x) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) x) p (Tropic.Step.sign_cover _ _ q39)
                       have q42 := Tropic.Step.prod_sign q6 q14 x q15 rfl false false (Classical.byContradiction q38) (Classical.byContradiction q41)
                       have q44 := fun (q24 : Tropic.Good q6 true true q15) => Tropic.Step.prod_nz q6 q14 x q15 rfl q35 (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Step.sign_zero _ _ q42 q24)
                       have q46 := fun (q13 : ¬Tropic.Promo q6 true q15 q3) => have q19 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q18 2 q3 15 rfl rfl) q13 :); have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 15 2))) q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q21 :); have q23 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q15 _ (@Tropic.Lin.radd q6 _ _ _
                         (@Tropic.spot_intro q6 _ 5 _ 15 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 2 q3 15 rfl rfl) q15 _ (@Tropic.spot_intro q6 _ 4 q15 15 rfl rfl) (@Tropic.Op.subRow q6 q15 q3))) _ q22 :);
                         (Tropic.Lin.finish q6 q18 true q15 true (Tropic.Pack.spot (Nat.pow 15 4)) (@Tropic.spot_intro q6 _ 4 q15 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5))
                            (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 15 5))))) q23 0 (@Tropic.checked q6 q18 _ 15 rfl rfl) q44 :)
                       have q47 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q46)
                       have q48 := Tropic.Step.prod_nz q6 q14 x q15 rfl q35 (Tropic.Step.cmp_z _ _ _ _ q34)
                       have q50 := Tropic.Mag.strong _ _ q11 _ _ _ (Tropic.spot_intro q6 q18 0 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 x 15 rfl rfl) q34 q9
                       have q52 := Tropic.Mag.ofUnit _ _ q11 _ (@Tropic.Mag.negUnit q6 q18 _ (@Tropic.Mag.ofMul q6 q18 q14 _ (Tropic.spot_intro q6 q18 3 q14 15 rfl rfl) x _ (Tropic.spot_intro q6 q18 1 x 15 rfl rfl) q15 _
                         (@Tropic.spot_intro q6 q18 4 q15 15 rfl rfl) rfl q48))
                       have q53 := Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.plus q6 q18 q11 _ (@Tropic.Mag.weak q6 q18 q11 q11 x _ (Tropic.spot_intro q6 q18 1 x 15 rfl rfl) q14 _ (Tropic.spot_intro q6 q18 3 q14 15 rfl rfl) q33
                         (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Mag.rootMark q6 q11)) _ (@Tropic.Mag.weak q6 q18 q11 q11 q15 _ (@Tropic.spot_intro q6 q18 4 q15 15 rfl rfl) q3 _ (Tropic.spot_intro q6 q18 2 q3 15 rfl rfl) q47 q48
                         (Tropic.Mag.rootMark q6 q11)))
                       have q54 := Tropic.checked q6 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                         (Nat.pow 15 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 15 0)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 15 4)))))))) 15 rfl rfl
                       have q56 := fun (q1 : ¬Much 2 1 q3) => have q12 := (fun (q10 : ¬Tropic.Cmp q6 q11 q3 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q10) :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _
                         (Tropic.spot_intro q6 q18 2 q3 15 rfl rfl) _ _ (Tropic.spot_intro q6 q18 0 q7 15 rfl rfl) (Classical.byContradiction q12) (Tropic.Step.cmp_link _ q11 _ _ q47 q48) (Tropic.Mag.rootMark q6 q11) :);
                         have q51 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q7 15 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q49 _ q50) :);
                         have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 x 15 rfl rfl) q34 q9 _ (Tropic.Mag.plus _ _ _ _ q51 _ q53) q54 :);
                         (Tropic.Mag.finish _ _ q55 :)
                       exact Classical.byContradiction q56))

theorem expU_gap (i j : ℕ) (h : i < j) :
    1 ≺ₐ[expU i] expU j :=
  rise_gap U (by (set_option backward.isDefEq.respectTransparency false in
                  have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                  have q4 := @Iff.mpr (0 < U) (¬Tropic.Good q3 true true (Q 0)) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) (Q 0)) (@Iff.mp _ _ (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) (Q 0)) (@And.left _ _ (@Q_large _)))
                  exact Classical.byContradiction (fun (q1 : ¬0 < U) => q1 q4))) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                      have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                      let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                      have q5 := @Iff.mpr _ (¬Tropic.Cmp q4 (Tropic.Step.two q4) (Q 0) (Tropic.Step.one q4)) (Iff.refl (¬Grow 2 U 1)) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                                                        (@Q_large _)))
                                                                                      exact Classical.byContradiction (fun (q1 : ¬Much 2 1 U) => q1 q5))) i j h

theorem expJ_gap (i j : ℕ) (h : i < j) :
    1 ≺ₐ[expJ i] expJ j :=
  rise_gap J (by (set_option backward.isDefEq.respectTransparency false in
                  have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                  have q4 := @Iff.mpr (0 < J) (¬Tropic.Good q3 true true (Q 200)) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) (Q 200)) (@Iff.mp _ _ (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) (Q 200)) (@And.left _ _ (@Q_large _)))
                  exact Classical.byContradiction (fun (q1 : ¬0 < J) => q1 q4))) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                      have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                      let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                      have q5 := @Iff.mpr _ (¬Tropic.Cmp q4 (Tropic.Step.two q4) (Q 200) (Tropic.Step.one q4)) (Iff.refl (¬Grow 2 J 1)) (@Iff.mp _ _ (@Iff.refl _)
                                                                                        (@And.right _ _ (@Q_large _)))
                                                                                      exact Classical.byContradiction (fun (q1 : ¬Much 2 1 J) => q1 q5))) i j h

theorem log_expU (i : ℕ) : hlog (expU i) = U ^ (i+1) := by
  unfold expU; (suffices q0 : ∀ (capture : ℝ), Real.log (Real.exp (capture ^ (i + 1))) = capture ^ (i + 1) from (by
                   set_option backward.isDefEq.respectTransparency false in
                   let q4 := U ^ (i + 1)
                   let q5 := hexp q4
                   have q6 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow (i + 1) U
                   have q17 := fun (q1 : ShelfModel.Stage) => have q15 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 (Q 0) q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ U _ q2
                     (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4 _ (fun i_1 => q2 i_1 ^ (i + 1)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q7) :);
                     have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q4) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q5 _ (fun i_1 => Real.exp (q2 i_1 ^ (i + 1)))
                     (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q5) _ q10 :); have q12 := (Transfer.tr_eq _ _ (hlog q5) _ _ _ q11 (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q7) :);
                     have q14 := (Transfer.finish _ _ q12 (fun (q13 : ShelfModel.Sample) => q0 (q2 q13)) :); (Transfer.doneBase q1 _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q15 :)
                   exact Transfer.doneClose _ _ q17); intro capture); exact Real.log_exp _
theorem log_expJ (i : ℕ) : hlog (expJ i) = J ^ (i+1) := by
  unfold expJ; (suffices q0 : ∀ (capture : ℝ), Real.log (Real.exp (capture ^ (i + 1))) = capture ^ (i + 1) from (by
                   set_option backward.isDefEq.respectTransparency false in
                   let q4 := J ^ (i + 1)
                   let q5 := hexp q4
                   have q6 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow (i + 1) J
                   have q17 := fun (q1 : ShelfModel.Stage) => have q15 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 (Q 200) q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ J _ q2
                     (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4 _ (fun i_1 => q2 i_1 ^ (i + 1)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q7) :);
                     have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q4) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q5 _ (fun i_1 => Real.exp (q2 i_1 ^ (i + 1)))
                     (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q5) _ q10 :); have q12 := (Transfer.tr_eq _ _ (hlog q5) _ _ _ q11 (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q7) :);
                     have q14 := (Transfer.finish _ _ q12 (fun (q13 : ShelfModel.Sample) => q0 (q2 q13)) :); (Transfer.doneBase q1 _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q15 :)
                   exact Transfer.doneClose _ _ q17); intro capture); exact Real.log_exp _

theorem Q_expU_gap (i j : ℕ) :
    0 < expU j ∧ 1 ≺ₐ[Q i] expU j := by
  have p : 0 < expU j := by unfold expU; (suffices q0 : ∀ (capture : ℝ), 0 < Real.exp (capture ^ (j + 1)) from (by
                                             set_option backward.isDefEq.respectTransparency false in
                                             let q5 := U ^ (j + 1)
                                             have q6 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow (j + 1) U
                                             have q16 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :);
                                               have q14 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 (Q 0) q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ U _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                               have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q5 _ (fun i => q2 i ^ (j + 1)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q7) :);
                                               have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q5) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hexp q5) _ (fun i => Real.exp
                                               (q2 i ^ (j + 1))) q4 q9 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q10 :); have q13 := (Transfer.finish _ _ q11 (fun (q12 : ShelfModel.Sample) => q0 (q2 q12)) :);
                                               (Transfer.doneBase q1 _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q14 :)
                                             exact Transfer.doneClose _ _ q16); intro capture); exact Real.exp_pos _
  have := rising U (by (set_option backward.isDefEq.respectTransparency false in
                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                        have q4 := @Iff.mpr (0 < U) (¬Tropic.Good q3 true true (Q 0)) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) (Q 0)) (@Iff.mp _ _ (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) (Q 0)) (@And.left _ _ (@Q_large _)))
                        exact Classical.byContradiction (fun (q1 : ¬0 < U) => q1 q4))) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                            let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                            have q5 := @Iff.mpr _ (¬Tropic.Cmp q4 (Tropic.Step.two q4) (Q 0) (Tropic.Step.one q4)) (Iff.refl (¬Grow 2 U 1)) (@Iff.mp _ _ (@Iff.refl _)
                                                                                              (@And.right _ _ (@Q_large _)))
                                                                                            exact Classical.byContradiction (fun (q1 : ¬Much 2 1 U) => q1 q5))) j
  refine ⟨p, log_gap_lt (by (set_option backward.isDefEq.respectTransparency false in
                             exact Classical.byContradiction (fun (q1 : ¬0 < Q i) => q1 (And.left (Q_large i))))) p ?_ ?_ ?_⟩ <;>
                                                  rw [log_expU] <;> (first
                                                                     | (set_option backward.isDefEq.respectTransparency false in
                                                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                        let q3 := hlog (Q i)
                                                                        let q4 := U ^ (j + 1)
                                                                        have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                        let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                        let q7 := Q 0
                                                                        let q8 := Tropic.Step.one q6
                                                                        have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q3 q7 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@logQ_large i)))
                                                                        have q12 := fun (q10 : Tropic.Good q6 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q10)
                                                                        let q14 := Tropic.Step.two q6
                                                                        let q17 := Tropic.Op.sub q6 q7 q4
                                                                        let q18 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q7) fun h => q4)) (Tropic.fork q6 3
                                                                          (fun h => q3) (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q3) fun h => q17)) }
                                                                        have q20 := @Iff.mp _ (Tropic.Good q6 true true q17) (Tropic.Op.leSub q6 q7 q4) this
                                                                        have q21 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q18 5 q17 11 rfl rfl) q20
                                                                        have q25 := fun (q16 : ¬Tropic.Promo q6 true q7 q4) => have q19 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q18 2 q4 11 rfl rfl) q16 :);
                                                                          have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q21 :);
                                                                          have q23 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q7 _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 5 _ 11 rfl rfl) q4 _
                                                                          (@Tropic.spot_intro q6 _ 2 q4 11 rfl rfl) q7 _ (@Tropic.spot_intro q6 _ 1 q7 11 rfl rfl) (@Tropic.Op.subRow q6 q7 q4))) _ q22 :);
                                                                          (Tropic.Lin.finish q6 q18 true q7 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q6 _ 1 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) q23 0 (@Tropic.checked q6 q18 _ 11 rfl rfl)
                                                                             (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q7) (@And.left _ _ (@Q_large _))) :)
                                                                        have q26 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q25)
                                                                        let q28 := Tropic.Step.zero q6
                                                                        have q30 := fun (q27 : Tropic.Good q6 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 q28 q7) (@And.left _ _ (@Q_large _))
                                                                          (Tropic.Step.of_zero q6 q7 true q27)
                                                                        have q33 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q18 4 _ 11 rfl rfl) (Tropic.Mag.rootMark q6 q3)
                                                                        have q36 := fun (q34 : Tropic.Good q6 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q6 true true q3) (Tropic.Op.ltNot q6 q28 q3) (@And.left _ _ (@logQ_large i))
                                                                          (Tropic.Step.of_zero q6 q3 true q34)
                                                                        have q37 := Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q6 q18 3 q3 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 4 _ 11 rfl rfl) (Tropic.Step.cost_lb q6 q3) q36
                                                                          (Tropic.Mag.twoMark q6 q3)
                                                                        have q38 := Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q6 q18 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q18 2 q4 11 rfl rfl) q26 q30 (Tropic.Mag.twoMark q6 q3)
                                                                        have q39 := Tropic.Mag.plus _ _ _ _ q33 _ (Tropic.Mag.plus _ _ _ _ q37 _ q38)
                                                                        have q40 := Tropic.checked q6 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                          (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4))
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                          (Nat.pow 11 1)))))))) 11 rfl rfl
                                                                        have q42 := fun (q1 : ¬Much 2 q3 q4) => have q15 := (fun (q13 : ¬Tropic.Cmp q6 q14 q4 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q13) :);
                                                                          have q31 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 2 q4 11 rfl rfl) _ _ (Tropic.spot_intro q6 q18 3 q3 11 rfl rfl) (Classical.byContradiction q15)
                                                                          (Tropic.Step.cmp_link _ q14 _ _ q26 q30) (Tropic.Mag.twoMark q6 q3) :); have q32 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q3 _ (@Tropic.Mag.ofOne q6 _ _
                                                                          (@Tropic.spot_intro q6 _ 0 q8 11 rfl rfl))) _ q31 :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q8 11 rfl rfl) _ _
                                                                          (Tropic.spot_intro q6 q18 1 q7 11 rfl rfl) q9 q12 _ (Tropic.Mag.plus _ _ _ _ q32 _ q39) q40 :); (Tropic.Mag.finish _ _ q41 :)
                                                                        exact Classical.byContradiction q42)
                                                                     | (set_option backward.isDefEq.respectTransparency false in
                                                                        have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                        let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                        have q6 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Q 0) (U ^ (j + 1))) (Tropic.fork q4 1 (fun h => U ^ (j + 1)) fun h =>
                                                                          Q 0) }) 1 (U ^ (j + 1)) 7 rfl rfl
                                                                        have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Q 0) (U ^ (j + 1))) (Tropic.fork q4 1 (fun h => U ^ (j + 1)) fun h =>
                                                                          Q 0) }) 0 (Tropic.Op.sub q4 (Q 0) (U ^ (j + 1))) 7 rfl rfl
                                                                        have q9 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Q 0) (U ^ (j + 1)))) (Tropic.Op.leSub q4 (Q 0) (U ^ (j + 1))) this
                                                                        have q11 := Tropic.Lin.ofZero _ _ true (Q 0) _ (@Tropic.Lin.radd q4 _ _ _ q8 _ _ q6 _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) (@Tropic.Op.subRow q4 _ _))
                                                                        have q13 := fun (q1 : ¬0 < U ^ (j + 1)) => have q5 := (fun (q2 : ¬Tropic.Good q4 true true (U ^ (j + 1))) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ _) q2) :);
                                                                          have q7 := (Tropic.Lin.ofGood _ _ _ (Q 0) _ _ _ q6 (Classical.byContradiction q5) :); have q10 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                          (Nat.pow 7 1))) q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofGood _ _ _ (Q 0) _ _ _ q8 q9) :);
                                                                          (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Q 0) (U ^ (j + 1))) (Tropic.fork q4 1 (fun h => U ^ (j + 1)) fun h =>
                                                                             Q 0) }) true (Q 0) true (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                             (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                             (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) (Tropic.Lin.plus _ _ _ _ _ q11 _ q10) 0 (@Tropic.checked q4 _ _ 7 rfl rfl)
                                                                             (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ _) (@And.left _ _ (@Q_large _))) :)
                                                                        exact Classical.byContradiction q13)
                                                                     | (set_option backward.isDefEq.respectTransparency false in
                                                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                        let q3 := U ^ (j + 1)
                                                                        have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                        let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                        let q7 := Tropic.Step.one q6
                                                                        have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                                                        let q11 := Tropic.Step.two q6
                                                                        let q14 := Q 0
                                                                        let q15 := Tropic.Op.sub q6 q14 q3
                                                                        let q16 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q14) (Tropic.fork q6 2 (fun h => q3) fun h => q15) }
                                                                        have q18 := @Iff.mp _ (Tropic.Good q6 true true q15) (Tropic.Op.leSub q6 q14 q3) this
                                                                        have q19 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q6 q16 3 q15 7 rfl rfl) q18
                                                                        have q23 := fun (q13 : ¬Tropic.Promo q6 true q14 q3) => have q17 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q16 2 q3 7 rfl rfl) q13 :);
                                                                          have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q19 :);
                                                                          have q21 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q14 _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 3 _ 7 rfl rfl) q3 _
                                                                          (@Tropic.spot_intro q6 _ 2 q3 7 rfl rfl) q14 _ (@Tropic.spot_intro q6 _ 1 q14 7 rfl rfl) (@Tropic.Op.subRow q6 q14 q3))) _ q20 :);
                                                                          (Tropic.Lin.finish q6 q16 true q14 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q6 _ 1 q14 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus
                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q21 0 (@Tropic.checked q6 q16 _ 7 rfl rfl) (@Iff.mp _ _
                                                                          (@Tropic.Op.ltNot q6 _ q14) (@And.left _ _ (@Q_large _))) :)
                                                                        have q24 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q23)
                                                                        have q27 := fun (q25 : Tropic.Good q6 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q6 true true q14) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q14)
                                                                          (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q14 true q25)
                                                                        have q29 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q6 q16 1 q14 7 rfl rfl) _ _ (Tropic.spot_intro q6 q16 2 q3 7 rfl rfl) q24 q27 (Tropic.Mag.rootMark q6 q11)
                                                                        have q30 := @Iff.mp _ (¬Tropic.Cmp q6 q11 q14 q7) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                                        have q31 := Tropic.checked q6 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                          (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                                        have q33 := fun (q1 : ¬Much 2 1 q3) => have q12 := (fun (q10 : ¬Tropic.Cmp q6 q11 q3 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q10) :);
                                                                          have q28 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 2 q3 7 rfl rfl) _ _ (Tropic.spot_intro q6 q16 0 q7 7 rfl rfl) (Classical.byContradiction q12)
                                                                          (Tropic.Step.cmp_link _ q11 _ _ q24 q27) (Tropic.Mag.rootMark q6 q11) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 0 q7 7 rfl rfl) _ _
                                                                          (Tropic.spot_intro q6 q16 1 q14 7 rfl rfl) q30 q9 _ (Tropic.Mag.plus _ _ _ _ q28 _ q29) q31 :); (Tropic.Mag.finish _ _ q32 :)
                                                                        exact Classical.byContradiction q33))

theorem expU_expJ_gap (i j : ℕ) :
    0 < expJ j ∧ 1 ≺ₐ[expU i] expJ j := by
  have p : 0 < expJ j := by unfold expJ; (suffices q0 : ∀ (capture : ℝ), 0 < Real.exp (capture ^ (j + 1)) from (by
                                             set_option backward.isDefEq.respectTransparency false in
                                             let q5 := J ^ (j + 1)
                                             have q6 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow (j + 1) J
                                             have q16 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :);
                                               have q14 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 (Q 200) q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ J _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                               have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q5 _ (fun i => q2 i ^ (j + 1)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q7) :);
                                               have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q5) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hexp q5) _ (fun i => Real.exp
                                               (q2 i ^ (j + 1))) q4 q9 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q10 :); have q13 := (Transfer.finish _ _ q11 (fun (q12 : ShelfModel.Sample) => q0 (q2 q12)) :);
                                               (Transfer.doneBase q1 _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q14 :)
                                             exact Transfer.doneClose _ _ q16); intro capture); exact Real.exp_pos _
  have := rising J (by (set_option backward.isDefEq.respectTransparency false in
                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                        have q4 := @Iff.mpr (0 < J) (¬Tropic.Good q3 true true (Q 200)) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) (Q 200)) (@Iff.mp _ _ (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) (Q 200)) (@And.left _ _ (@Q_large _)))
                        exact Classical.byContradiction (fun (q1 : ¬0 < J) => q1 q4))) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                            let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                            have q5 := @Iff.mpr _ (¬Tropic.Cmp q4 (Tropic.Step.two q4) (Q 200) (Tropic.Step.one q4)) (Iff.refl (¬Grow 2 J 1)) (@Iff.mp _ _ (@Iff.refl _)
                                                                                              (@And.right _ _ (@Q_large _)))
                                                                                            exact Classical.byContradiction (fun (q1 : ¬Much 2 1 J) => q1 q5))) j
  have lo : U^(i+1) ≼ₐ[U] 1 := by
    refine ⟨i+1, ?_⟩
    rw [abs_one, mul_one, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right ..) _
  refine ⟨p, log_gap_lt (Q_expU_gap 0 i).1 p ?_ ?_ ?_⟩
  · rw [log_expU, log_expJ]; (set_option backward.isDefEq.respectTransparency false in
                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                              let q3 := U ^ (i + 1)
                              let q4 := J ^ (j + 1)
                              have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                              let q8 := Tropic.Step.one q7
                              have q10 := fun (q5 : Tropic.Good q7 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q5)
                              let q12 := Tropic.Step.two q7
                              let q15 := Q 200
                              let q16 := Tropic.Op.sub q7 q15 q4
                              let q17 : (Tropic.Basis q7) := { base := 9, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q15) (Tropic.fork q7 2 (fun h => q4) (Tropic.fork q7 3 (fun h => q3) fun h => q16)) }
                              have q19 := @Iff.mp _ (Tropic.Good q7 true true q16) (Tropic.Op.leSub q7 q15 q4) this
                              have q20 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q7 q17 4 q16 9 rfl rfl) q19
                              have q24 := fun (q14 : ¬Tropic.Promo q7 true q15 q4) => have q18 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q17 2 q4 9 rfl rfl) q14 :); have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 9 2))) q18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))) q20 :); have q22 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 _ _ q15 _ (@Tropic.Lin.radd q7 _ _ _
                                (@Tropic.spot_intro q7 _ 4 _ 9 rfl rfl) q4 _ (@Tropic.spot_intro q7 _ 2 q4 9 rfl rfl) q15 _ (@Tropic.spot_intro q7 _ 1 q15 9 rfl rfl) (@Tropic.Op.subRow q7 q15 q4))) _ q21 :);
                                (Tropic.Lin.finish q7 q17 true q15 true (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro q7 _ 1 q15 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4))
                                   (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 9 4))))) q22 0 (@Tropic.checked q7 q17 _ 9 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 _ q15) (@And.left _ _ (@Q_large _))) :)
                              have q25 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q24)
                              have q26 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 200 rfl)
                              have q27 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 0) q15 q8) (@Iff.refl _) q26
                              have q28 := Tropic.Step.cmp_link _ q12 _ _ q25 (Tropic.Step.cmp_z _ _ _ _ q27)
                              have q31 := Tropic.checked q7 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                              have q33 := fun (q1 : ¬Much 2 q3 q4) => have q13 := (fun (q11 : ¬Tropic.Cmp q7 q12 q4 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q11) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _
                                (Tropic.spot_intro q7 q17 2 q4 9 rfl rfl) _ _ (Tropic.spot_intro q7 q17 3 q3 9 rfl rfl) (Classical.byContradiction q13) q28 (Tropic.Mag.twoMark q7 (Q 0)) :); have q30 := (Tropic.Mag.plus _ _ _ _ q29 _
                                (@Tropic.Mag.plus q7 q17 _ _ (@Tropic.Mag.weak q7 q17 _ _ q3 _ (Tropic.spot_intro q7 q17 3 q3 9 rfl rfl) q8 _ (@Tropic.spot_intro q7 q17 0 q8 9 rfl rfl) lo (@Tropic.Step.cmp_link q7 q12 q4 q3
                                (Classical.byContradiction q13) q28) (@Tropic.Mag.rootMark q7 _)) _ (@Tropic.Mag.weak q7 q17 _ q12 q15 _ (@Tropic.spot_intro q7 q17 1 q15 9 rfl rfl) q4 _ (Tropic.spot_intro q7 q17 2 q4 9 rfl rfl) q25
                                (Tropic.Step.cmp_z _ _ _ _ q27) (Tropic.Mag.twoMark q7 (Q 0)))) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q8 9 rfl rfl) _ _
                                (Tropic.spot_intro q7 q17 1 q15 9 rfl rfl) q27 q10 _ q30 q31 :); (Tropic.Mag.finish _ _ q32 :)
                              exact Classical.byContradiction q33)
  all_goals rw [log_expJ]; (first
                            | (set_option backward.isDefEq.respectTransparency false in
                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                               have q6 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Q 200) (J ^ (j + 1))) (Tropic.fork q4 1 (fun h => J ^ (j + 1)) fun h => Q 200) }) 1 (J ^ (j + 1)) 7 rfl rfl
                               have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Q 200) (J ^ (j + 1))) (Tropic.fork q4 1 (fun h => J ^ (j + 1)) fun h => Q 200) }) 0 (Tropic.Op.sub q4 (Q 200)
                                 (J ^ (j + 1))) 7 rfl rfl
                               have q9 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Q 200) (J ^ (j + 1)))) (Tropic.Op.leSub q4 (Q 200) (J ^ (j + 1))) this
                               have q11 := Tropic.Lin.ofZero _ _ true (Q 200) _ (@Tropic.Lin.radd q4 _ _ _ q8 _ _ q6 _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) (@Tropic.Op.subRow q4 _ _))
                               have q13 := fun (q1 : ¬0 < J ^ (j + 1)) => have q5 := (fun (q2 : ¬Tropic.Good q4 true true (J ^ (j + 1))) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ _) q2) :); have q7 := (Tropic.Lin.ofGood _ _ _
                                 (Q 200) _ _ _ q6 (Classical.byContradiction q5) :); have q10 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                                 (Tropic.Lin.ofGood _ _ _ (Q 200) _ _ _ q8 q9) :); (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Q 200) (J ^ (j + 1))) (Tropic.fork q4 1 (fun h => J ^ (j + 1))
                                                                                      fun h => Q 200) }) true (Q 200) true (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))
                                                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))))
                                                                                      (Tropic.Lin.plus _ _ _ _ _ q11 _ q10) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ _) (@And.left _ _ (@Q_large _))) :)
                               exact Classical.byContradiction q13)
                            | (set_option backward.isDefEq.respectTransparency false in
                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                               let q3 := J ^ (j + 1)
                               have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                               let q7 := Tropic.Step.one q6
                               have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                               let q11 := Tropic.Step.two q6
                               let q14 := Q 200
                               let q15 := Tropic.Op.sub q6 q14 q3
                               let q16 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q14) (Tropic.fork q6 2 (fun h => q3) fun h => q15) }
                               have q18 := @Iff.mp _ (Tropic.Good q6 true true q15) (Tropic.Op.leSub q6 q14 q3) this
                               have q19 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q6 q16 3 q15 7 rfl rfl) q18
                               have q23 := fun (q13 : ¬Tropic.Promo q6 true q14 q3) => have q17 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q16 2 q3 7 rfl rfl) q13 :); have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                 (Tropic.Pack.spot (Nat.pow 7 2))) q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q19 :); have q21 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q14 _ (@Tropic.Lin.radd q6 _ _ _
                                 (@Tropic.spot_intro q6 _ 3 _ 7 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 2 q3 7 rfl rfl) q14 _ (@Tropic.spot_intro q6 _ 1 q14 7 rfl rfl) (@Tropic.Op.subRow q6 q14 q3))) _ q20 :);
                                 (Tropic.Lin.finish q6 q16 true q14 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q6 _ 1 q14 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3))
                                    (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 7 3))))) q21 0 (@Tropic.checked q6 q16 _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q14) (@And.left _ _ (@Q_large _))) :)
                               have q24 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q23)
                               have q25 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 200 rfl)
                               have q26 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 0) q14 q7) (@Iff.refl _) q25
                               have q27 := Tropic.Step.cmp_link _ q11 _ _ q24 (Tropic.Step.cmp_z _ _ _ _ q26)
                               have q29 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q6 q16 1 q14 7 rfl rfl) _ _ (Tropic.spot_intro q6 q16 2 q3 7 rfl rfl) q24 (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.twoMark q6 (Q 0))
                               have q30 := Tropic.checked q6 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                 (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                               have q32 := fun (q1 : ¬Much 2 1 q3) => have q12 := (fun (q10 : ¬Tropic.Cmp q6 q11 q3 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q10) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _
                                 (Tropic.spot_intro q6 q16 2 q3 7 rfl rfl) _ _ (Tropic.spot_intro q6 q16 0 q7 7 rfl rfl) (Classical.byContradiction q12) q27 (Tropic.Mag.twoMark q6 (Q 0)) :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                 (Tropic.spot_intro q6 q16 0 q7 7 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q14 7 rfl rfl) q26 q9 _ (Tropic.Mag.plus _ _ _ _ q28 _ q29) q30 :); (Tropic.Mag.finish _ _ q31 :)
                               exact Classical.byContradiction q32))

-- Trigger comparisons past generous hardcoded ranks for convenience.
theorem expU_large (j : ℕ) :
    0 < expU j ∧ 1 ≺ₐ[Q 1000000000000] expU j :=
  Q_expU_gap ..

theorem expJ_large (j : ℕ) :
    0 < expJ j ∧ 1 ≺ₐ[expU 1000000] expJ j :=
  expU_expJ_gap ..


/-- Row separation factor. -/
abbrev shearBase : ℝˢ := expU 5119

/-- Marker separation for insertion. -/
abbrev columnBase : ℝˢ := expU 6143

/-- Working fine accuracy (with depth exponent 4). -/
abbrev S : ℝˢ := expJ 3

theorem log_shearBase : hlog shearBase = U ^ 5120 := log_expU _
theorem log_columnBase : hlog columnBase = U ^ 6144 := log_expU _
theorem log_S : hlog S = J ^ 4 := log_expJ _

example : 1 ≺ₐ[columnBase] S := by (set_option backward.isDefEq.respectTransparency false in
                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                    let q5 := expJ 3
                                    let q6 := Tropic.Step.one q4
                                    have q10 := fun (q8 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@expJ_large _))
                                      (Tropic.Step.of_zero q4 q5 true q8)
                                    let q12 := expU 1000000
                                    have q13 := @Nat.le_of_ble_eq_true (Nat.succ 6143) 1000000 rfl
                                    have q14 := @Iff.mp _ (¬Tropic.Cmp q4 (expU 6143) q12 q6) (@Iff.refl _) (expU_gap _ _ q13)
                                    let q15 : (Tropic.Basis q4) := { base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q12) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q12) fun h => q5) }
                                    have q16 := Tropic.spot_intro q4 q15 2 (Tropic.Step.cost q4 q12) 7 rfl rfl
                                    let q17 := Tropic.Mag.join q4 (expU 6143) q12
                                    have q18 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ (Tropic.spot_intro q4 q15 1 q12 7 rfl rfl) _ _ q16 (Tropic.Step.cost_lb q4 q12) (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.twoMark q4 q17)
                                    have q19 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ (@Tropic.Mag.rootMark q4 _))) _ q18
                                    have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q6 7 rfl rfl))) _ q19
                                    have q21 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                                    have q23 := Tropic.Mag.leftMark q4 q17 (expU 6143) q12 (Tropic.Mag.rootMark q4 q17)
                                    have q25 := @Iff.mp _ (¬Tropic.Cmp q4 q12 q5 q6) (@Iff.refl _) (@And.right _ _ (@expJ_large _))
                                    have q26 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
                                    have q29 := fun (q1 : ¬Much columnBase 1 S) => have q7 := (fun (q2 : ¬Tropic.Cmp q4 (expU 6143) q5 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q2) :); have q11 := (Tropic.Step.cmp_link _ _ _ _
                                      (Classical.byContradiction q7) q10 :); have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q12 7 rfl rfl) q14 q11 _ q20 q21 :);
                                      have q24 := (Tropic.Mag.weak q4 q15 q17 (expU 6143) q5 (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.spot_intro q4 q15 3 q5 7 rfl rfl) q6 (Tropic.Pack.spot (Nat.pow 7 0))
                                      (Tropic.spot_intro q4 q15 0 q6 7 rfl rfl) (Classical.byContradiction q7) q10 q23 :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q6 7 rfl rfl) _ _
                                      (Tropic.spot_intro q4 q15 3 q5 7 rfl rfl) q25 q11 _ q24 q26 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q22 q27) :)
                                    exact Classical.byContradiction q29)
example : 1 ≺ₐ[W] m := by (set_option backward.isDefEq.respectTransparency false in
                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                           let q5 := U ^ 1024
                           let q6 := Q 500
                           let q7 := q6 ^ 1000
                           let q8 := Tropic.Step.one q4
                           have q11 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 500 rfl)
                           let q12 := Q 0
                           have q13 := @Iff.mp _ (¬Tropic.Cmp q4 q12 q6 q8) (@Iff.refl _) q11
                           have q15 := fun (q10 : Tropic.Good q4 false false q7) => have q14 := (@Iff.mp (Tropic.Good q4 false false q7) (Tropic.Good q4 false false q6) (Tropic.Step.pow_zero_link q4 q6 q7 999 rfl) q10 :);
                             (Tropic.Step.cmp_z _ _ _ _ q13 q14 :)
                           let q17 : (Tropic.Basis q4) := { base := 4101, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 1 (fun h => q12) fun h => q5)) (Tropic.fork q4 4 (Tropic.fork q4 3
                             (fun h => Tropic.Step.cost q4 q12) fun h => q8) (Tropic.fork q4 5 (fun h => q6) fun h => q7)) }
                           have q18 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q17 4 q8 4101 rfl rfl)
                           have q19 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q12 _ q18) 999
                           have q20 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q4 q17 5 q6 4101 rfl rfl) _ _ (Tropic.spot_intro q4 q17 6 q7 4101 rfl rfl) _ (@Eq.refl (Obj.El (fixed ℝ)) q7) (Tropic.Step.cmp_z _ _ _ _ q13)
                           have q21 := Tropic.Mag.negUnit q4 q17 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4101 5)) 1000) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4101 6)))) q20
                           have q22 := Tropic.Mag.ofUnit q4 q17 q12 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4101 5)) 1000) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4101 6))))) q21
                           have q25 := fun (q23 : Tropic.Good q4 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q4 true true q12) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q12) (@And.left _ _ (@Q_large _))
                             (Tropic.Step.of_zero q4 q12 true q23)
                           have q26 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q4 q17 1 q12 4101 rfl rfl) _ _ (Tropic.spot_intro q4 q17 2 q5 4101 rfl rfl) _ (@Eq.refl (Obj.El (fixed ℝ)) q5) q25
                           let q28 := Tropic.Step.two q4
                           have q32 := fun (q29 : Tropic.Good q4 false false q5) => have q30 := (Tropic.Step.of_zero q4 q12 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 q12 q5 1023 (@Eq.refl (Obj.El (fixed ℝ)) q5)) q29) :);
                             (@Iff.mp (0 < q12) (¬Tropic.Good q4 true true q12) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q12) (@And.left _ _ (@Q_large _)) q30 :)
                           have q33 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q4 q17 2 q5 4101 rfl rfl) _ _ (@Tropic.spot_intro q4 q17 0 _ 4101 rfl rfl) (Tropic.Step.cost_lb q4 q5) q32 (Tropic.Mag.rootMark q4 q28)
                           have q37 := @Iff.mp _ (¬Tropic.Cmp q4 q28 q12 q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                           have q38 := Tropic.checked q4 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4101 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4101 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4101 4)) 1023) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4101 1)) 1024) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 4101 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4101 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4101 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 4101 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4101 0)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4101 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 4101 4)))) 1023))))) 4101 rfl rfl
                           have q42 := Tropic.Mag.ofUnit _ _ q12 _ q26
                           have q43 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q17 3 _ 4101 rfl rfl) (Tropic.Mag.rootMark q4 q12)
                           have q44 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q43 1024) _ (@Tropic.Mag.times q4 q17 q12 _ (@Tropic.Mag.weak q4 q17 q12 q28 q12 _ (Tropic.spot_intro q4 q17 1 q12 4101 rfl rfl) _ _
                             (@Tropic.spot_intro q4 q17 3 _ 4101 rfl rfl) (@Tropic.Step.cost_lb q4 q12) q25 (Tropic.Mag.twoMark q4 q12)) 1024)
                           have q50 := Tropic.checked q4 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4101 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4101 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4101 4)) 999) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4101 5)) 1000) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 4101 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4101 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4101 6)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 4101 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4101 4)))) 999)))) 4101 rfl rfl
                           have q52 := fun (q1 : ¬Much W 1 m) => have q9 := (fun (q2 : ¬Tropic.Cmp q4 q5 q7 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q2) :); have q16 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q9) q15 :);
                             have q34 := (Tropic.Mag.strong _ _ q28 _ _ _ (Tropic.spot_intro q4 q17 4 q8 4101 rfl rfl) _ _ (Tropic.spot_intro q4 q17 1 q12 4101 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q16 :);
                             have q40 := (fun (q27 : Tropic.Cmp q4 q28 (Tropic.Step.cost q4 q5) q8) => have q35 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q17 q28 q28 _ _ (@Tropic.spot_intro q4 q17 0 _ 4101 rfl rfl) q8 _
                             (Tropic.spot_intro q4 q17 4 q8 4101 rfl rfl) q27 (@Tropic.Step.cmp_link q4 q28 q5 _ (Tropic.Step.cost_lb q4 q5) q32) (Tropic.Mag.rootMark q4 q28)) _ (Tropic.Mag.times _ _ _ _ q34 1023) :);
                             have q36 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q17 q28 _ (@Tropic.Mag.times q4 q17 q28 _ (@Tropic.Mag.ofUnit q4 q17 q28 _ q18) 1023) _ (@Tropic.Mag.ofUnit q4 q17 q28 _
                             (@Tropic.Mag.negUnit q4 q17 _ q26))) _ (Tropic.Mag.plus _ _ _ _ q33 _ q35) :); have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q17 4 q8 4101 rfl rfl) _ _
                             (Tropic.spot_intro q4 q17 1 q12 4101 rfl rfl) q37 q16 _ q36 q38 :); (Tropic.Mag.finish _ _ q39 :) :); have q41 := (Tropic.Mag.weak _ _ _ q28 _ _ (@Tropic.spot_intro q4 q17 0 _ 4101 rfl rfl) _ _
                             (Tropic.spot_intro q4 q17 2 q5 4101 rfl rfl) (Tropic.Step.cost_ub _ _ q40) (@Tropic.Step.cmp_link q4 q28 q5 _ (Tropic.Step.cost_lb q4 q5) q32) (Tropic.Mag.twoMark q4 q12) :); have q45 := (Tropic.Mag.plus _ _ _ _
                             (Tropic.Mag.plus _ _ _ _ q42 _ q41) _ q44 :); have q46 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 q17 0 _ 4101 rfl rfl) _ q45 (@Tropic.checked q4 q17 _ 4101 rfl rfl) :);
                             have q47 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q17 6 q7 4101 rfl rfl) _ _ (Tropic.spot_intro q4 q17 4 q8 4101 rfl rfl) (Classical.byContradiction q9) q15 q46 :);
                             have q48 := (Tropic.Mag.plus _ _ _ _ q47 _ (@Tropic.Mag.times q4 q17 q12 _ (@Tropic.Mag.strong q4 q17 q12 q12 q8 _ (Tropic.spot_intro q4 q17 4 q8 4101 rfl rfl) q6 _
                             (Tropic.spot_intro q4 q17 5 q6 4101 rfl rfl) q13 q16) 999) :); have q49 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q19 _ q22) _ q48 :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _
                             (Tropic.spot_intro q4 q17 4 q8 4101 rfl rfl) _ _ (Tropic.spot_intro q4 q17 5 q6 4101 rfl rfl) q13 q16 _ q49 q50 :); (Tropic.Mag.finish _ _ q51 :)
                           exact Classical.byContradiction q52)

example : (0 : ℝˢ) < WN := by (set_option backward.isDefEq.respectTransparency false in
                               let q2 := Q 0
                               let q3 := q2 ^ 1024
                               have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                               have q6 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 (hnatCast WN) q3) (Tropic.fork q5 1 (fun h => q3) fun h => hnatCast WN) }) 0 (Tropic.Op.sub q5
                                 (hnatCast WN) q3) 7 rfl rfl
                               have q7 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 (hnatCast WN) q3) (Tropic.fork q5 1 (fun h => q3) fun h => hnatCast WN) }) 1 q3 7 rfl rfl
                               have q8 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 (hnatCast WN) q3) (Tropic.fork q5 1 (fun h => q3) fun h => hnatCast WN) }) 2 (hnatCast WN) 7 rfl rfl
                               have q9 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 (Tropic.Op.subRow q5 (hnatCast WN) q3)
                               have q10 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzNeg _ _ _ q9)
                               have q14 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q3) (@powerN_cast _ _))
                               have q19 := fun (q16 : Tropic.Good q5 true true q3) => have q17 := (Tropic.Step.of_zero q5 q2 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 q2 q3 1023 rfl) (@Tropic.Step.sign_zero q5 q3
                                 (@Tropic.Step.pow_even q5 q2 q3 512 rfl) q16)) :); (@Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (@And.left _ _ (@Q_large _)) q17 :)
                               have q21 := fun (q1 : @Not (@LT.lt (Obj.El (fixed ℝ)) _ 0 (hnatCast WN))) => have q12 := (fun (q11 : ¬Tropic.Good q5 true true (hnatCast WN)) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q5 _ _) q11) :);
                                 have q13 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q8 (Classical.byContradiction q12) :); have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q13 (Tropic.Pack.spot
                                 (Nat.pow 7 0)) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q6 q14) :); (Tropic.Lin.finish q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 (hnatCast WN) q3) (Tropic.fork q5 1 (fun h => q3) fun h =>
                                                                                                 hnatCast WN) }) true q3 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 0))))
                                                                                                 (Tropic.Lin.plus _ _ _ _ _ q10 _ q15) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q19 :)
                               exact Classical.byContradiction q21)
example : 1 ≺ₐ[gS.v] pencilWidth := by (set_option backward.isDefEq.respectTransparency false in
                                        let q2 := Scale.v gS
                                        have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                        let q6 := Q 1000000
                                        have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _))
                                          (Tropic.Step.of_zero q5 q6 true q3)
                                        let q9 := Tropic.Step.one q5
                                        have q10 := Tropic.Step.cmp_link q5 q2 q6 q9 (@And.right _ _ (@QS_cmp _)) q8
                                        let q12 := Q 1000000000
                                        have q14 := @Nat.le_of_ble_eq_true (Nat.succ 1000000) 1000000000 rfl
                                        have q15 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q12 q9) (@Iff.refl _) (Q_gap q14)
                                        let q16 := Tropic.Step.cost q5 q2
                                        have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                        let q18 := Tropic.Op.sub q5 2 q2
                                        let q19 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q16) (Tropic.fork q5 1 (fun h => q9) fun h => q2)) (Tropic.fork q5 3 (fun h => q12) (Tropic.fork q5 4
                                          (fun h => 2) fun h => q18)) }
                                        have q20 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q19 1 q9 11 rfl rfl)
                                        have q21 := Tropic.Mag.ofUnit _ _ q6 _ (Tropic.Mag.negUnit _ _ _ q20)
                                        let q23 := Tropic.Step.two q5
                                        have q24 := Tropic.Mag.ofUnit _ _ q23 _ (Tropic.Mag.negUnit _ _ _ q20)
                                        have q27 := fun (q25 : Tropic.Good q5 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q25)
                                        have q31 := @Iff.mp _ (¬Tropic.Cmp q5 q23 q12 q9) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                        have q32 := Tropic.checked q5 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                          (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
                                        have q37 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q5 q19 _ (@Tropic.Lin.rscale q5 q19 _ _ (@Tropic.spot_intro q5 q19 4 _ 11 rfl rfl) q9 _ (Tropic.spot_intro q5 q19 1 q9 11 rfl rfl) 1 2
                                          (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q19 q18 _ (@Tropic.spot_intro q5 q19 5 q18 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q19 2 q2 11 rfl rfl) _ _
                                          (@Tropic.spot_intro q5 q19 4 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ q2)))
                                        have q39 := @Iff.mp _ (Tropic.Good q5 true true q18) (Tropic.Op.leSub q5 2 q2) (Scale.two_le (QS 1000000))
                                        have q40 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q5 q19 5 q18 11 rfl rfl) q39
                                        have q43 := fun (q36 : ¬Tropic.Promo q5 true q9 q2) => have q38 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q19 2 q2 11 rfl rfl) q36 :); have q41 := (Tropic.Lin.plus q5 q19 true q9
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q40 :);
                                          (Tropic.Lin.finish q5 q19 true q9 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q19 1 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                             (Tropic.Pack.spot (Nat.pow 11 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5))
                                             (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q41) 1 (@Tropic.checked q5 q19 _ 11 rfl rfl) (Tropic.Step.pos_one q5) :)
                                        have q44 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q43)
                                        have q45 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 2 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q9 11 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q23 _ _ q44 q10)
                                          (Tropic.Mag.rootMark q5 q6)
                                        have q50 := fun (q1 : ¬Much q2 1 pencilWidth) => have q13 := (fun (q11 : ¬Tropic.Cmp q5 q2 q12 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q11) :); have q34 := (fun (q22 : Tropic.Cmp q5 q23 q16 q9) =>
                                          have q28 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q16 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q9 11 rfl rfl) q22 q27 (Tropic.Mag.rootMark q5 q23) :);
                                          have q29 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q16 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q24 _ q28) (@Tropic.checked q5 q19 _ 11 rfl rfl) :);
                                          have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 3 q12 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q9 11 rfl rfl) (Classical.byContradiction q13)
                                          (Tropic.Step.cmp_z _ _ _ _ q15) q29 :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 1 q9 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 3 q12 11 rfl rfl) q31 q10 _ q30 q32 :);
                                          (Tropic.Mag.finish _ _ q33 :) :); have q35 := (Tropic.Mag.weak q5 q19 q6 q23 q16 (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.spot_intro q5 q19 0 q16 11 rfl rfl) q2 (Tropic.Pack.spot (Nat.pow 11 2))
                                          (Tropic.spot_intro q5 q19 2 q2 11 rfl rfl) (Tropic.Step.cost_ub _ _ q34) q27 (Tropic.Mag.twoMark q5 q6) :); have q46 := (Tropic.Mag.plus _ _ _ _ q21 _ (Tropic.Mag.plus _ _ _ _ q35 _ q45) :);
                                          have q47 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 _ 11 rfl rfl) _ q46 (@Tropic.checked q5 q19 _ 11 rfl rfl) :); have q48 := (Tropic.Mag.weak _ _ _ _ _ _
                                          (Tropic.spot_intro q5 q19 3 q12 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q9 11 rfl rfl) (Classical.byContradiction q13) (Tropic.Step.cmp_z _ _ _ _ q15) q47 :);
                                          have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 1 q9 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 3 q12 11 rfl rfl) q15 q10 _ q48 q32 :); (Tropic.Mag.finish _ _ q49 :)
                                        exact Classical.byContradiction q50)

end OAI.NumberTheory.RankCircuits.Igneous

namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA Growth ScaleSeq

-- Reached when `BelowHorizon` unfolds.
theorem horizon_beyond :
    1 ≺ₐ[expJ 1000000] horizonH := by
  have h : 1 ≺ₐ[expJ 1000000] hexp logHorizonCore := by
    unfold expJ
    simp only [Nat.reduceAdd]
    have := toLogHorizonCore (i := 201) (by decide)
    apply expGap
    · (set_option backward.isDefEq.respectTransparency false in
       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q3 := J ^ 1000001
       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
       let q7 := Tropic.Step.one q6
       have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
       let q10 := Q 201
       have q11 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 200) 201 rfl)
       let q12 := Q 200
       have q13 := @Iff.mp _ (¬Tropic.Cmp q6 q12 q10 q7) (@Iff.refl _) q11
       let q14 : (Tropic.Basis q6) := { base := 4000011, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q10) fun h => Tropic.Step.cost q6 q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
         logHorizonCore) fun h => q12) (Tropic.fork q6 5 (fun h => q3) fun h => Tropic.Step.cost q6 q12)) }
       have q15 := Tropic.spot_intro q6 q14 2 (Tropic.Step.cost q6 q10) 4000011 rfl rfl
       let q16 := Tropic.Mag.join q6 q12 q10
       let q17 := Tropic.Step.two q6
       have q18 := Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q6 q14 1 q10 4000011 rfl rfl) _ _ q15 (Tropic.Step.cost_lb q6 q10) (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.twoMark q6 q16)
       have q19 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 2 _ 4000011 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ (@Tropic.Mag.rootMark q6 _))) _ q18
       have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q7 4000011 rfl rfl))) _ q19
       have q21 := Tropic.checked q6 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4000011 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4000011 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4000011 0))
         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4000011 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4000011 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4000011 1))))))) 4000011 rfl rfl
       have q22 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q14 0 q7 4000011 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 q10 4000011 rfl rfl) q13 q9 _ q20 q21
       have q23 := Tropic.spot_intro q6 q14 3 logHorizonCore 4000011 rfl rfl
       have q24 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q14 0 q7 4000011 rfl rfl)
       have q29 := fun (q25 : Tropic.Good q6 false false q12) => have q26 := (Tropic.Step.of_zero q6 q3 true (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q6 q12 q3 1000000 rfl) q25) :); have q27 := (Iff.mp
         (Tropic.Step.pow_odd q6 q12 q3 500000 rfl true) q26 :); (@Iff.mp (0 < q12) (¬Tropic.Good q6 true true q12) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q12) (@And.left _ _ (@Q_large _)) q27 :)
       have q30 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q14 4 q12 4000011 rfl rfl) _ _ (Tropic.spot_intro q6 q14 5 q3 4000011 rfl rfl) _ (@Eq.refl (Obj.El (fixed ℝ)) q3) q29
       have q31 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q24) _ (Tropic.Mag.ofUnit _ _ q16 _ q30)
       have q34 := @Iff.mp _ (¬Tropic.Cmp q6 q10 logHorizonCore q7) (@Iff.refl _) this
       have q36 := Tropic.Mag.leftMark q6 q16 q12 q10 (Tropic.Mag.rootMark q6 q16)
       have q37 := Tropic.spot_intro q6 q14 6 (Tropic.Step.cost q6 q12) 4000011 rfl rfl
       have q38 := Tropic.Mag.times q6 q14 q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4000011 6))) (Tropic.Mag.marked _ _ _ _ _ q37 q36) 1000001
       have q39 := Tropic.Mag.plus _ _ _ _ q38 _ (@Tropic.Mag.times q6 q14 q16 _ (@Tropic.Mag.weak q6 q14 q16 q17 q12 _ (Tropic.spot_intro q6 q14 4 q12 4000011 rfl rfl) _ _ q37 (@Tropic.Step.cost_lb q6 q12) q29
         (Tropic.Mag.twoMark q6 q16)) 1000001)
       have q43 := fun (q1 : ¬Much 2 q3 logHorizonCore) => have q33 := (fun (q32 : ¬Tropic.Cmp q6 q17 logHorizonCore q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q32) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ q23 _ _
         (Tropic.spot_intro q6 q14 5 q3 4000011 rfl rfl) (Classical.byContradiction q33) (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Mag.twoMark q6 q16) :); have q40 := (Tropic.Mag.plus _ _ _ _ q31 _ (Tropic.Mag.plus _ _ _ _ q35 _ q39) :);
         have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q14 0 q7 4000011 rfl rfl) _ _ q23 (@Iff.mp _ _ (@Iff.refl _) this) q9 _ q40 (@Tropic.checked q6 q14 _ 4000011 rfl rfl) :);
         (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q22 q41) :)
       exact Classical.byContradiction q43)
    · exact logHorizonCore_pos
    · (set_option backward.isDefEq.respectTransparency false in
       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
       have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 201) logHorizonCore (Tropic.Step.one q5)) (@Iff.refl _) this
       have q9 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => logHorizonCore }) 0 (Tropic.Step.one q5) 5 rfl rfl
       have q10 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => logHorizonCore }) 1 logHorizonCore 5 rfl rfl
       have q12 := Tropic.checked q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => logHorizonCore }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1)) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
       have q14 := fun (q1 : ¬Much 2 1 logHorizonCore) => have q6 := (fun (q3 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) logHorizonCore (Tropic.Step.one q5)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q3) :); have q8 := (Tropic.Step.cmp_link _ _ _ _
         (Classical.byContradiction q6) (Tropic.Step.cmp_z _ _ _ _ q7) :); have q11 := (Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q9 (Classical.byContradiction q6) (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q5 (Q 201)) :);
         have q13 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q10 q7 q8 _ q11 q12 :); (Tropic.Mag.finish _ _ q13 :)
       exact Classical.byContradiction q14)
  have p : 0 < hexp logHorizonCore := by (suffices q0 : ∀ (capture : ℝ), 0 < Real.exp capture from (by
                                             set_option backward.isDefEq.respectTransparency false in
                                             have q13 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :);
                                               have q11 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 logHorizonCore q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ logHorizonCore _ q2
                                               (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 logHorizonCore) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                               (hexp logHorizonCore) _ (fun i => Real.exp (q2 i)) q4 q6 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q10 := (Transfer.finish _ _ q8 (fun
                                               (q9 : ShelfModel.Sample) => q0 (q2 q9)) :); (Transfer.doneBase q1 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q11 :)
                                             exact Transfer.doneClose _ _ q13); intro capture); exact Real.exp_pos _
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := expJ 1000000
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   let q9 := Tropic.Step.zero q5
   have q11 := fun (q8 : Tropic.Good q5 false false horizonH) => @Iff.mp (0 < horizonH) (¬Tropic.Good q5 true true horizonH) (Tropic.Op.ltNot q5 q9 horizonH) (And.left horizon_inf) (Tropic.Step.of_zero q5 horizonH true q8)
   let q14 := hexp logHorizonCore
   let q15 := Tropic.Op.sub q5 q14 horizonH
   let q16 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q14) (Tropic.fork q5 2 (fun h => horizonH) fun h => q15) }
   have q18 := @Iff.mp _ (Tropic.Good q5 true true q15) (Tropic.Op.leSub q5 q14 horizonH) (@And.left _ _ horizonH_bounds)
   have q19 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q5 q16 3 q15 7 rfl rfl) q18
   have q23 := fun (q13 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q14 horizonH) => have q17 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q16 2 horizonH 7 rfl rfl) q13 :); have q20 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q19 :); have q21 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q14 _ (@Tropic.Lin.radd q5 _ _ _
     (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q14 _ (@Tropic.spot_intro q5 _ 1 q14 7 rfl rfl) (@Tropic.Op.subRow q5 q14 _))) _ q20 :);
     (Tropic.Lin.finish q5 q16 true q14 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q14 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q21 0 (@Tropic.checked q5 q16 _ 7 rfl rfl) (@Iff.mp _ _
     (@Tropic.Op.ltNot q5 q9 q14) p) :)
   have q26 := fun (q24 : Tropic.Good q5 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q5 true true q14) (Tropic.Op.ltNot q5 q9 q14) p (Tropic.Step.of_zero q5 q14 true q24)
   have q27 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q14 7 rfl rfl) _ _ (Tropic.spot_intro q5 q16 2 horizonH 7 rfl rfl) (Classical.byContradiction q23) q26 (Tropic.Mag.twoMark q5 q2)
   have q29 := @Iff.mp _ (¬Tropic.Cmp q5 q2 q14 q6) (@Iff.refl _) h
   have q30 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q32 := fun (q1 : ¬Much q2 1 horizonH) => have q7 := (fun (q3 : ¬Tropic.Cmp q5 q2 horizonH q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q3) :); have q12 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q7) q11 :);
     have q28 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 2 horizonH 7 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 q6 7 rfl rfl) (Classical.byContradiction q7) q11 (Tropic.Mag.rootMark q5 q2) :);
     have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q14 7 rfl rfl) q29 q12 _ (Tropic.Mag.plus _ _ _ _ q28 _ q27) q30 :); (Tropic.Mag.finish _ _ q31 :)
   exact Classical.byContradiction q32)

example : BelowHorizon (expU 1024) := by (set_option backward.isDefEq.respectTransparency false in
                                          let q2 := expU 1024
                                          have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                          let q6 := Tropic.Step.one q5
                                          let q8 := expJ 1000000
                                          have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q8 horizonH q6) (@Iff.refl _) horizon_beyond
                                          let q11 := expU 1000000
                                          let q12 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q11) fun h => Tropic.Step.cost q5 q11)) (Tropic.fork q5 3 (fun h =>
                                            q8) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q8) fun h => horizonH)) }
                                          have q13 := Tropic.spot_intro q5 q12 2 (Tropic.Step.cost q5 q11) 7 rfl rfl
                                          let q14 := Tropic.Mag.join q5 (Tropic.Mag.join q5 q2 q11) q8
                                          have q15 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q14)
                                          have q16 := Tropic.Mag.marked _ _ _ _ _ q13 (Tropic.Mag.rightMark _ _ _ _ q15)
                                          have q17 := @Nat.le_of_ble_eq_true (Nat.succ 1024) 1000000 rfl
                                          have q18 := @Iff.mp _ (¬Tropic.Cmp q5 q2 q11 q6) (@Iff.refl _) (expU_gap _ _ q17)
                                          let q19 := Tropic.Step.two q5
                                          have q20 := Tropic.Mag.weak q5 q12 q14 q19 q11 (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.spot_intro q5 q12 1 q11 7 rfl rfl) (Tropic.Step.cost q5 q11) (Tropic.Pack.spot (Nat.pow 7 2)) q13
                                            (Tropic.Step.cost_lb q5 q11) (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Mag.twoMark q5 q14)
                                          have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q16 _ q20)
                                          have q22 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 7 1))))))) 7 rfl rfl
                                          have q24 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q12 0 q6 7 rfl rfl)
                                          have q25 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q12 4 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 q14 _ q8 (Tropic.Mag.rootMark q5 q14))
                                          have q28 := fun (q26 : Tropic.Good q5 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _ (@expJ_large _))
                                            (Tropic.Step.of_zero q5 q8 true q26)
                                          have q29 := Tropic.spot_intro q5 q12 4 (Tropic.Step.cost q5 q8) 7 rfl rfl
                                          have q30 := Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q5 q12 3 q8 7 rfl rfl) _ _ q29 (Tropic.Step.cost_lb q5 q8) q28 (Tropic.Mag.twoMark q5 q14)
                                          have q31 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q24) _ (Tropic.Mag.plus _ _ _ _ q25 _ q30)
                                          have q34 := fun (q1 : ¬BelowHorizon q2) => have q7 := (fun (q3 : ¬Tropic.Cmp q5 q2 horizonH q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q3) :); have q10 := (Tropic.Step.cmp_link _ _ _ _
                                            (Classical.byContradiction q7) (Tropic.Step.cmp_z _ _ _ _ q9) :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q6 7 rfl rfl) _ _
                                            (Tropic.spot_intro q5 q12 1 q11 7 rfl rfl) q18 q10 _ q21 q22 :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q6 7 rfl rfl) _ _
                                            (Tropic.spot_intro q5 q12 3 q8 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@expJ_large _))) q10 _ q31 (@Tropic.checked q5 q12 _ 7 rfl rfl) :); have q33 := (Tropic.Mag.joinOut _ _ _ _
                                            (Tropic.Mag.joinOut _ _ _ _ q23 q32) (@Tropic.Mag.forceOut q5 q12 q14 q8 q6 _ (Tropic.spot_intro q5 q12 0 q6 7 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 5 _ 7 rfl rfl) q9 q10 _
                                            (@Tropic.Mag.weak q5 q12 q14 q2 _ _ (@Tropic.spot_intro q5 q12 5 _ 7 rfl rfl) q6 _ (Tropic.spot_intro q5 q12 0 q6 7 rfl rfl) (Classical.byContradiction q7) (Tropic.Step.cmp_z _ _ _ _ q9)
                                            (@Tropic.Mag.leftMark q5 q14 q2 q11 q15)) (@Tropic.checked q5 q12 _ 7 rfl rfl)) :); (Tropic.Mag.finish _ _ q33 :)
                                          exact Classical.byContradiction q34)

end OAI.NumberTheory.RankCircuits.Igneous
