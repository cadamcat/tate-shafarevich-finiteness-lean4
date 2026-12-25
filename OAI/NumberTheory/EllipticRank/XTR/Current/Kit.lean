-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.XTR.Current.Air
public import OAI.NumberTheory.EllipticRank.XTR.Current.Cycle

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Current
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM

theorem base_cast : (base:ℝˢ) = Slack 700000000 := rfl

theorem root_cmp :
    (root.v ≼ₐ[(base:ℝˢ)] 1) ∧ ((base:ℝˢ) ≼ₐ[root.v] 1) :=
  SlackS_cmp _


def cols : ℕˢ := base^100
theorem cols_cast : (cols:ℝˢ) = (base:ℝˢ)^100 := by
  unfold cols; push_cast; rfl

abbrev Col := HFin cols
instance : Nonempty Col := by
  have a : (0:ℝˢ) < cols := by (set_option backward.isDefEq.respectTransparency false in
                                let q2 : (Hy ℝ) := hnatCast base ^ 100
                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                let q5 := Slack 700000000
                                let q6 : (Tropic.Basis q4) := { base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (hnatCast cols) q2) (Tropic.fork q4 1 (fun h => q2) fun h => hnatCast cols)) (Tropic.fork q4 3
                                  (fun h => Tropic.Op.sub q4 (hnatCast base) q5) (Tropic.fork q4 4 (fun h => q5) fun h => hnatCast base)) }
                                have q7 := Tropic.spot_intro q4 q6 0 (Tropic.Op.sub q4 (hnatCast cols) q2) 7 rfl rfl
                                have q8 := Tropic.spot_intro q4 q6 2 (hnatCast cols) 7 rfl rfl
                                have q9 := Tropic.Lin.radd _ _ _ _ q7 _ _ (Tropic.spot_intro q4 q6 1 q2 7 rfl rfl) _ _ q8 (Tropic.Op.subRow q4 (hnatCast cols) q2)
                                have q10 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzNeg _ _ _ q9)
                                have q14 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q2) cols_cast)
                                have q18 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzNeg q4 q6 _ (@Tropic.Lin.radd q4 q6 _ _ (@Tropic.spot_intro q4 q6 3 _ 7 rfl rfl) q5 _ (Tropic.spot_intro q4 q6 4 q5 7 rfl rfl) _ _
                                  (@Tropic.spot_intro q4 q6 5 _ 7 rfl rfl) (@Tropic.Op.subRow q4 _ q5)))
                                have q19 := Tropic.spot_intro q4 q6 5 (hnatCast base) 7 rfl rfl
                                have q20 := Tropic.spot_intro q4 q6 3 (Tropic.Op.sub q4 (hnatCast base) q5) 7 rfl rfl
                                have q21 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q5) base_cast)
                                have q24 := fun (q17 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q5 (hnatCast base)) => have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 5)))
                                  (Tropic.Lin.ofSmall _ _ true _ true _ _ q19 q17) (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q20 q21) :);
                                  (Tropic.Lin.finish q4 q6 true q5 true (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.spot_intro q4 q6 4 q5 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 5))) (Tropic.Pack.spot
                                     (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q22) 0 (@Tropic.checked q4 q6 _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q5) (@And.left _ _ (@Slack_growth _))) :)
                                have q27 := fun (q25 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Slack_growth _))
                                  (Tropic.Step.of_zero q4 q5 true q25)
                                have q29 := fun (q16 : Tropic.Good q4 true true q2) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q27 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q2 99 rfl) (@Tropic.Step.sign_zero q4 q2
                                  (@Tropic.Step.pow_even q4 _ q2 50 rfl) q16))
                                have q31 := fun (q1 : @Not (@LT.lt (NSA.Obj.El (fixed ℝ)) _ 0 (hnatCast cols))) => have q12 := (fun (q11 : ¬Tropic.Good q4 true true (hnatCast cols)) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ _) q11) :);
                                  have q13 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q8 (Classical.byContradiction q12) :); have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q13 (Tropic.Pack.spot
                                  (Nat.pow 7 0)) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q7 q14) :); (Tropic.Lin.finish q4 q6 true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                  (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 0))))
                                                                                                  (Tropic.Lin.plus _ _ _ _ _ q10 _ q15) 0 (@Tropic.checked q4 q6 _ 7 rfl rfl) q29 :)
                                exact Classical.byContradiction q31)
  unfold Col; (suffices q0 : ∀ (capture : ℕ), (@LT.lt ℝ _ 0 (Nat.cast capture)) → Nonempty (Fin capture) from (by
                  set_option backward.isDefEq.respectTransparency false in
                  have q17 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q15 := (fun
                    (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 cols q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
                    (@hnatCast._proof_1 ℝ Real.instNatCast cols) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast cols) _ (fun i => Nat.cast (q2 i)) q4 q6 :); have q8 := (Transfer.Prog.tr_readProp _
                    (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q14 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), @LT.lt ℝ _ 0 (Nat.cast (q2 (q9.run i)))) => have q11 := (Transfer.tr_nonempty (HFin cols) _
                    (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q9))) :); have q13 := (Transfer.finish _ _ q11 (fun
                    (q12 : ShelfModel.Sample) => q0 _ (q10 q12)) :); (Transfer.doneBase q9.stage _ q13 :) :); (Transfer.dischargeProof _ _ _ a _ q8 q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q15 :)
                  exact Transfer.doneClose _ _ q17); clear a; intro capture a); exact ⟨⟨0,by exact_mod_cast a⟩⟩

instance : root.Small Col := Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                                                   let q2 : (Hy ℝ) := hnatCast cols
                                                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                   let q6 := Slack 700000000
                                                   have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Slack_growth _))
                                                     (Tropic.Step.of_zero q5 q6 true q3)
                                                   let q9 := Scale.v root
                                                   let q10 := Tropic.Step.one q5
                                                   have q11 := Tropic.Step.cmp_link q5 q9 q6 q10 (@And.right _ _ (@SlackS_cmp _)) q8
                                                   let q12 : (Tropic.Basis q5) := { base := 405, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast base)) (Tropic.fork q5 4
                                                     (Tropic.fork q5 3 (fun h => hnatCast base ^ 100) fun h => Tropic.Op.sub q5 (hnatCast base) q6) (Tropic.fork q5 5 (fun h => q6) fun h => Tropic.Op.sub q5 q2 (hnatCast base ^ 100))) }
                                                   have q13 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q12 0 q10 405 rfl rfl)
                                                   have q14 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q13)
                                                   have q15 := Tropic.spot_intro q5 q12 2 (hnatCast base) 405 rfl rfl
                                                   let q17 := Tropic.Step.two q5
                                                   have q18 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 4 _ 405 rfl rfl) q6 _
                                                     (Tropic.spot_intro q5 q12 5 q6 405 rfl rfl) _ _ q15 (@Tropic.Op.subRow q5 _ q6)))
                                                   have q19 := Tropic.spot_intro q5 q12 4 (Tropic.Op.sub q5 (hnatCast base) q6) 405 rfl rfl
                                                   have q20 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q6) base_cast)
                                                   have q23 := fun (q16 : ¬Tropic.Cmp q5 q17 q6 (hnatCast base)) => have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 405 2)))
                                                     (Tropic.Lin.ofSmall _ _ true _ true _ _ q15 q16) (Tropic.Pack.spot (Nat.pow 405 4)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q19 q20) :);
                                                     (Tropic.Lin.finish q5 q12 true q6 true (Tropic.Pack.spot (Nat.pow 405 5)) (Tropic.spot_intro q5 q12 5 q6 405 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 405 4)) (Tropic.Pack.spot (Nat.pow 405 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 405 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 405 2))) (Tropic.Pack.spot (Nat.pow 405 4)))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q21) 0 (@Tropic.checked q5 q12 _ 405 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5
                                                     (Tropic.Step.zero q5) q6) (@And.left _ _ (@Slack_growth _))) :)
                                                   have q24 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) q8
                                                   have q25 := Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ (Tropic.spot_intro q5 q12 0 q10 405 rfl rfl) (@And.right _ _ root_cmp) q24 (Tropic.Mag.rootMark q5 q9)
                                                   have q26 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q14 99) _ (Tropic.Mag.times _ _ _ _ q25 100)
                                                   have q27 := Tropic.spot_intro q5 q12 3 (hnatCast base ^ 100) 405 rfl rfl
                                                   have q29 := Tropic.spot_intro q5 q12 6 (Tropic.Op.sub q5 q2 (hnatCast base ^ 100)) 405 rfl rfl
                                                   have q30 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) cols_cast)
                                                   have q40 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 405 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 405 0)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 405 0))) 99) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 405 0)) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 405 2)))) 100)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 405 2)) 100) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 405 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 405 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 405 1))))))) 405 rfl rfl
                                                   have q42 := fun (q1 : ¬Scale.Mod root q2) => have q35 := (fun (q33 : Tropic.Good q5 true true q2) => have q34 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast cols) q33 :);
                                                     (Tropic.Step.cmp_z q5 q9 q2 q10 q1 q34 :) :); have q37 := (fun (q28 : ¬Tropic.Cmp q5 q17 q2 (hnatCast base ^ 100)) => have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 405 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q27 q28) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 405 6))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q29 q30) :);
                                                     have q32 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q12 _ q2 _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 6 _ 405 rfl rfl) _ _ q27 q2 _
                                                     (Tropic.spot_intro q5 q12 1 q2 405 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q31 :); (Tropic.Lin.finish q5 q12 true q2 true (Tropic.Pack.spot (Nat.pow 405 1))
                                                     (Tropic.spot_intro q5 q12 1 q2 405 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 405 6)) (Tropic.Pack.spot (Nat.pow 405 3))) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 405 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 405 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 405 6))))) q32 0
                                                     (@Tropic.checked q5 q12 _ 405 rfl rfl) q35 :) :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 1 q2 405 rfl rfl) _ _ q27 (Classical.byContradiction q37)
                                                     (Tropic.Step.cmp_z q5 q9 q2 q10 q1) (Tropic.Mag.twoMark q5 q9) :); have q39 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q12 q9 _ (@Tropic.Mag.ofPow q5 q12 _ _ q15 _ _
                                                     (@Tropic.spot_intro q5 q12 3 _ 405 rfl rfl) 100 rfl q24)) _ q38 :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q10 405 rfl rfl) _ _
                                                     (Tropic.spot_intro q5 q12 1 q2 405 rfl rfl) q1 q11 _ (Tropic.Mag.plus _ _ _ _ q26 _ q39) q40 :); (Tropic.Mag.finish _ _ q41 :)
                                                   exact Classical.byContradiction q42))

theorem Col_card : (hcard Col:ℝˢ) = cols := by
  unfold Col; rw [hcard_hFin]

def height : ℕˢ := cols^5
theorem height_cast : (height:ℝˢ) = (cols:ℝˢ)^5 := by
  unfold height; push_cast; rfl

abbrev Depth := HFin height
instance : Nonempty Depth := by
  have a : (0:ℝˢ) < height := by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 : (Hy ℝ) := hnatCast height
                                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                  let q5 : (Hy ℝ) := hnatCast cols
                                  let q6 := q5 ^ 5
                                  let q7 : (Hy ℝ) := hnatCast base ^ 100
                                  let q8 := Slack 700000000
                                  let q9 : (Tropic.Basis q4) := { base := 7, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q2 q6) fun h => q6) (Tropic.fork q4 2 (fun h => q2) fun h =>
                                                                    Tropic.Op.sub q4 q5 q7)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q7) fun h => q5) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (hnatCast base) q8) (Tropic.fork q4 7
                                    (fun h => q8) fun h => hnatCast base))) }
                                  have q10 := Tropic.spot_intro q4 q9 0 (Tropic.Op.sub q4 q2 q6) 7 rfl rfl
                                  have q11 := Tropic.Lin.radd _ _ _ _ q10 _ _ (Tropic.spot_intro q4 q9 1 q6 7 rfl rfl) _ _ (Tropic.spot_intro q4 q9 2 q2 7 rfl rfl) (Tropic.Op.subRow q4 q2 q6)
                                  have q12 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzNeg _ _ _ q11)
                                  have q16 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q2 q6) height_cast)
                                  let q20 := Tropic.Step.two q4
                                  have q21 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzNeg q4 q9 _ (@Tropic.Lin.radd q4 q9 _ _ (@Tropic.spot_intro q4 q9 3 _ 7 rfl rfl) q7 _ (Tropic.spot_intro q4 q9 4 q7 7 rfl rfl) q5 _
                                    (@Tropic.spot_intro q4 q9 5 q5 7 rfl rfl) (@Tropic.Op.subRow q4 q5 q7)))
                                  have q23 := Tropic.spot_intro q4 q9 3 (Tropic.Op.sub q4 q5 q7) 7 rfl rfl
                                  have q24 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q5 q7) cols_cast)
                                  have q28 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzNeg q4 q9 _ (@Tropic.Lin.radd q4 q9 _ _ (@Tropic.spot_intro q4 q9 6 _ 7 rfl rfl) q8 _ (Tropic.spot_intro q4 q9 7 q8 7 rfl rfl) _ _
                                    (@Tropic.spot_intro q4 q9 8 _ 7 rfl rfl) (@Tropic.Op.subRow q4 _ q8)))
                                  have q29 := Tropic.spot_intro q4 q9 8 (hnatCast base) 7 rfl rfl
                                  have q30 := Tropic.spot_intro q4 q9 6 (Tropic.Op.sub q4 (hnatCast base) q8) 7 rfl rfl
                                  have q31 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q8) base_cast)
                                  have q34 := fun (q27 : ¬Tropic.Cmp q4 q20 q8 (hnatCast base)) => have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 8))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q29 q27)
                                    (Tropic.Pack.spot (Nat.pow 7 6)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q30 q31) :);
                                    (Tropic.Lin.finish q4 q9 true q8 true (Tropic.Pack.spot (Nat.pow 7 7)) (Tropic.spot_intro q4 q9 7 q8 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                       (Nat.pow 7 6)) (Tropic.Pack.spot (Nat.pow 7 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 8))) (Tropic.Pack.spot
                                       (Nat.pow 7 6)))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q32) 0 (@Tropic.checked q4 q9 _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q8) (@And.left _ _ (@Slack_growth _))) :)
                                  have q37 := fun (q35 : Tropic.Good q4 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q4 true true q8) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q8) (@And.left _ _ (@Slack_growth _))
                                    (Tropic.Step.of_zero q4 q8 true q35)
                                  have q39 := fun (q26 : Tropic.Good q4 true true q7) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q37 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q7 99 rfl) (@Tropic.Step.sign_zero q4 q7
                                    (@Tropic.Step.pow_even q4 _ q7 50 rfl) q26))
                                  have q41 := fun (q19 : ¬Tropic.Cmp q4 q20 q7 q5) => have q22 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q9 5 q5 7 rfl rfl) q19 :); have q25 := (Tropic.Lin.plus _ _ _ _
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 5))) q22 (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q23 q24) :);
                                    (Tropic.Lin.finish q4 q9 true q7 true (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.spot_intro q4 q9 4 q7 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                       (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 5))) (Tropic.Pack.spot
                                       (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q25) 0 (@Tropic.checked q4 q9 _ 7 rfl rfl) q39 :)
                                  have q44 := fun (q42 : Tropic.Good q4 false false q7) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q37 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q7 99 rfl) q42)
                                  have q45 := Iff.mpr (Tropic.Step.pow_odd q4 q5 q6 2 rfl false) (trop_hnatCast cols)
                                  have q48 := fun (q18 : Tropic.Good q4 true true q6) => have q46 := (@Iff.mp (Tropic.Good q4 false false q6) (Tropic.Good q4 false false q5) (Tropic.Step.pow_zero_link q4 q5 q6 4 rfl)
                                    (Tropic.Step.sign_zero _ _ q45 q18) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q44 q46 :)
                                  have q50 := fun (q1 : ¬0 < q2) => have q14 := (fun (q13 : ¬Tropic.Good q4 true true q2) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ q2) q13) :); have q15 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _
                                    (Tropic.spot_intro q4 q9 2 q2 7 rfl rfl) (Classical.byContradiction q14) :); have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q15 (Tropic.Pack.spot (Nat.pow 7 0))
                                    (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q10 q16) :); (Tropic.Lin.finish q4 q9 true q6 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                      (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 0))))
                                                                                      (Tropic.Lin.plus _ _ _ _ _ q12 _ q17) 0 (@Tropic.checked q4 q9 _ 7 rfl rfl) q48 :)
                                  exact Classical.byContradiction q50)
  unfold Depth; (suffices q0 : ∀ (capture : ℕ), (@LT.lt ℝ _ 0 (Nat.cast capture)) → Nonempty (Fin capture) from (by
                    set_option backward.isDefEq.respectTransparency false in
                    have q17 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q15 := (fun
                      (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 height q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
                      (@hnatCast._proof_1 ℝ Real.instNatCast height) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast height) _ (fun i => Nat.cast (q2 i)) q4 q6 :); have q8 := (Transfer.Prog.tr_readProp _
                      (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q14 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), @LT.lt ℝ _ 0 (Nat.cast (q2 (q9.run i)))) => have q11 := (Transfer.tr_nonempty (HFin height) _
                      (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q9))) :); have q13 := (Transfer.finish _ _ q11 (fun
                      (q12 : ShelfModel.Sample) => q0 _ (q10 q12)) :); (Transfer.doneBase q9.stage _ q13 :) :); (Transfer.dischargeProof _ _ _ a _ q8 q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q15 :)
                    exact Transfer.doneClose _ _ q17); clear a; intro capture a); exact ⟨⟨0,by exact_mod_cast a⟩⟩

instance : root.Small Depth := Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 : (Hy ℝ) := hnatCast height
                                                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                     let q6 := Slack 700000000
                                                     have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Slack_growth _))
                                                       (Tropic.Step.of_zero q5 q6 true q3)
                                                     let q9 := Scale.v root
                                                     let q10 := Tropic.Step.one q5
                                                     have q11 := Tropic.Step.cmp_link q5 q9 q6 q10 (@And.right _ _ (@SlackS_cmp _)) q8
                                                     let q12 : (Hy ℝ) := hnatCast cols
                                                     let q13 : (Tropic.Basis q5) := { base := 2025, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast base)
                                                                                        (Tropic.fork q5 3 (fun h => q12) fun h => q12 ^ 5))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => hnatCast base ^ 100) fun h => Tropic.Op.sub q5
                                                       (hnatCast base) q6) (Tropic.fork q5 7 (fun h => q6) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 q2 (q12 ^ 5)) fun h => Tropic.Op.sub q5 q12 (hnatCast base ^ 100)))) }
                                                     have q14 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q13 0 q10 2025 rfl rfl)
                                                     have q15 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q14)
                                                     have q16 := Tropic.spot_intro q5 q13 2 (hnatCast base) 2025 rfl rfl
                                                     let q18 := Tropic.Step.two q5
                                                     have q19 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 6 _ 2025 rfl rfl) q6 _
                                                       (Tropic.spot_intro q5 q13 7 q6 2025 rfl rfl) _ _ q16 (@Tropic.Op.subRow q5 _ q6)))
                                                     have q20 := Tropic.spot_intro q5 q13 6 (Tropic.Op.sub q5 (hnatCast base) q6) 2025 rfl rfl
                                                     have q21 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q6) base_cast)
                                                     have q24 := fun (q17 : ¬Tropic.Cmp q5 q18 q6 (hnatCast base)) => have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2025 2)))
                                                       (Tropic.Lin.ofSmall _ _ true _ true _ _ q16 q17) (Tropic.Pack.spot (Nat.pow 2025 6)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q20 q21) :);
                                                       (Tropic.Lin.finish q5 q13 true q6 true (Tropic.Pack.spot (Nat.pow 2025 7)) (Tropic.spot_intro q5 q13 7 q6 2025 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2025 6)) (Tropic.Pack.spot (Nat.pow 2025 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2025 2))))) (Tropic.Pack.plus
                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2025 2))) (Tropic.Pack.spot (Nat.pow 2025 6)))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q22) 0 (@Tropic.checked q5 q13 _ 2025 rfl rfl)
                                                          (@Iff.mp _ _ (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Slack_growth _))) :)
                                                     have q25 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q8
                                                     have q26 := Tropic.Mag.weak _ _ _ _ _ _ q16 _ _ (Tropic.spot_intro q5 q13 0 q10 2025 rfl rfl) (@And.right _ _ root_cmp) q25 (Tropic.Mag.rootMark q5 q9)
                                                     have q27 := Tropic.spot_intro q5 q13 4 (q12 ^ 5) 2025 rfl rfl
                                                     have q30 := Tropic.spot_intro q5 q13 8 (Tropic.Op.sub q5 q2 (q12 ^ 5)) 2025 rfl rfl
                                                     have q31 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) height_cast)
                                                     have q42 := Tropic.Mag.times _ _ _ _ q26 500
                                                     have q45 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q5 q13 q9 _ (@Tropic.Mag.ofPow q5 q13 _ _ q16 _ _ (@Tropic.spot_intro q5 q13 5 _ 2025 rfl rfl) 100 rfl q25)) 5
                                                     have q47 := Tropic.spot_intro q5 q13 5 (hnatCast base ^ 100) 2025 rfl rfl
                                                     have q49 := Tropic.spot_intro q5 q13 9 (Tropic.Op.sub q5 q12 (hnatCast base ^ 100)) 2025 rfl rfl
                                                     have q50 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q12 _) cols_cast)
                                                     have q61 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2025 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2025 0)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2025 0))) 499) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 2025 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2025 2)))) 500) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2025 3)) 5) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 2025 4)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2025 2)) 100) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 2025 5)))) 5) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2025 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2025 1))))
                                                       (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2025 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2025 3)))) 5))))) 2025 rfl rfl
                                                     have q63 := fun (q1 : ¬Scale.Mod root q2) => have q36 := (fun (q34 : Tropic.Good q5 true true q2) => have q35 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast height) q34 :);
                                                       (Tropic.Step.cmp_z q5 q9 q2 q10 q1 q35 :) :); have q38 := (fun (q29 : ¬Tropic.Cmp q5 q18 q2 (q12 ^ 5)) => have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 2025 4))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q27 q29) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2025 8))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q30 q31) :);
                                                       have q33 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q13 _ q2 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 8 _ 2025 rfl rfl) _ _ q27 q2 _
                                                       (Tropic.spot_intro q5 q13 1 q2 2025 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q32 :); (Tropic.Lin.finish q5 q13 true q2 true (Tropic.Pack.spot (Nat.pow 2025 1))
                                                       (Tropic.spot_intro q5 q13 1 q2 2025 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2025 8)) (Tropic.Pack.spot (Nat.pow 2025 4)))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2025 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2025 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 2025 8))))) q33 0 (@Tropic.checked q5 q13 _ 2025 rfl rfl) q36 :) :); have q40 := (fun (q28 : Tropic.Good q5 false false q12) => Tropic.Step.cmp_link _ _ _ _
                                                       (Classical.byContradiction q38) (Tropic.Step.cmp_z q5 q9 q2 q10 q1) (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q5 q12 _ 4 rfl) q28) :); have q41 := (Tropic.Mag.ofPow _ _ _ _
                                                       (Tropic.spot_intro q5 q13 3 q12 2025 rfl rfl) _ _ q27 _ rfl q40 :); have q43 := (Tropic.Mag.ofUnit _ _ q9 _ q41 :); have q44 := (Tropic.Mag.plus _ _ _ _
                                                       (Tropic.Mag.times _ _ _ _ q15 499) _ (Tropic.Mag.plus _ _ _ _ q42 _ q43) :); have q46 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q2 2025 rfl rfl) _ _ q27
                                                       (Classical.byContradiction q38) (Tropic.Step.cmp_z q5 q9 q2 q10 q1) (Tropic.Mag.twoMark q5 q9) :); have q55 := (fun (q53 : Tropic.Good q5 true true q12) => Tropic.Step.cmp_link _ _ _ _
                                                       (Classical.byContradiction q38) (Tropic.Step.cmp_z q5 q9 q2 q10 q1) (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q5 q12 _ 4 rfl) (@Tropic.Step.sign_zero q5 q12 (@trop_hnatCast _) q53)) :);
                                                       have q57 := (fun (q48 : ¬Tropic.Cmp q5 q18 q12 (hnatCast base ^ 100)) => have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2025 5)))
                                                       (Tropic.Lin.ofSmall _ _ true _ true _ _ q47 q48) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2025 9))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q49 q50) :);
                                                       have q52 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q13 _ q12 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 9 _ 2025 rfl rfl) _ _ q47 q12 _
                                                       (Tropic.spot_intro q5 q13 3 q12 2025 rfl rfl) (@Tropic.Op.subRow q5 q12 _))) _ q51 :); (Tropic.Lin.finish q5 q13 true q12 true (Tropic.Pack.spot (Nat.pow 2025 3))
                                                       (Tropic.spot_intro q5 q13 3 q12 2025 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2025 9)) (Tropic.Pack.spot (Nat.pow 2025 5)))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2025 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2025 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 2025 9))))) q52 0 (@Tropic.checked q5 q13 _ 2025 rfl rfl) q55 :) :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 3 q12 2025 rfl rfl) _ _ q47
                                                       (Classical.byContradiction q57) q40 (Tropic.Mag.twoMark q5 q9) :); have q59 := (Tropic.Mag.plus _ _ _ _ q46 _ (Tropic.Mag.times _ _ _ _ q58 5) :);
                                                       have q60 := (Tropic.Mag.plus _ _ _ _ q44 _ (Tropic.Mag.plus _ _ _ _ q45 _ q59) :); have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q10 2025 rfl rfl) _ _
                                                       (Tropic.spot_intro q5 q13 1 q2 2025 rfl rfl) q1 q11 _ q60 q61 :); (Tropic.Mag.finish _ _ q62 :)
                                                     exact Classical.byContradiction q63))

theorem Depth_card : (hcard Depth:ℝˢ) = height := by
  unfold Depth; rw [hcard_hFin]

def chunks : ℕˢ := 2^60 * cols^10
theorem chunks_cast : (chunks:ℝˢ) = 2^60 * (cols:ℝˢ)^10 := by
  unfold chunks; push_cast; rfl

abbrev Piece := HFin chunks
instance : Nonempty Piece := by
  have a : (0:ℝˢ) < chunks := by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 : (Hy ℝ) := hnatCast chunks
                                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                  have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                  let q6 : (Hy ℝ) := 2 ^ 60
                                  let q7 : (Hy ℝ) := hnatCast cols
                                  let q8 := q7 ^ 10
                                  let q9 := q6 * q8
                                  let q10 : (Hy ℝ) := hnatCast base ^ 100
                                  let q11 := Slack 700000000
                                  let q12 : (Tropic.Basis q4) := { base := 7, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q2 q9) fun h => q9) (Tropic.fork q4 2 (fun h => q2) fun h =>
                                                                     Tropic.Op.sub q4 q7 q10)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q10) fun h => q7) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (hnatCast base) q11)
                                    (Tropic.fork q4 7 (fun h => q11) fun h => hnatCast base))) }
                                  have q13 := Tropic.spot_intro q4 q12 0 (Tropic.Op.sub q4 q2 q9) 7 rfl rfl
                                  have q14 := Tropic.Lin.radd _ _ _ _ q13 _ _ (Tropic.spot_intro q4 q12 1 q9 7 rfl rfl) _ _ (Tropic.spot_intro q4 q12 2 q2 7 rfl rfl) (Tropic.Op.subRow q4 q2 q9)
                                  have q15 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzNeg _ _ _ q14)
                                  have q19 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q2 q9) chunks_cast)
                                  have q25 := fun (q22 : Tropic.Good q4 false false q6) => have q23 := (Tropic.Step.of_zero q4 2 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q6 59 rfl) q22) :);
                                    (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q4 2) q23 :)
                                  let q28 := Tropic.Step.two q4
                                  have q29 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 3 _ 7 rfl rfl) q10 _ (Tropic.spot_intro q4 q12 4 q10 7 rfl rfl) q7 _
                                    (@Tropic.spot_intro q4 q12 5 q7 7 rfl rfl) (@Tropic.Op.subRow q4 q7 q10)))
                                  have q31 := Tropic.spot_intro q4 q12 3 (Tropic.Op.sub q4 q7 q10) 7 rfl rfl
                                  have q32 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q7 q10) cols_cast)
                                  have q36 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 6 _ 7 rfl rfl) q11 _ (Tropic.spot_intro q4 q12 7 q11 7 rfl rfl) _ _
                                    (@Tropic.spot_intro q4 q12 8 _ 7 rfl rfl) (@Tropic.Op.subRow q4 _ q11)))
                                  have q37 := Tropic.spot_intro q4 q12 8 (hnatCast base) 7 rfl rfl
                                  have q38 := Tropic.spot_intro q4 q12 6 (Tropic.Op.sub q4 (hnatCast base) q11) 7 rfl rfl
                                  have q39 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q11) base_cast)
                                  have q42 := fun (q35 : ¬Tropic.Cmp q4 q28 q11 (hnatCast base)) => have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 8))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q37 q35)
                                    (Tropic.Pack.spot (Nat.pow 7 6)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q38 q39) :);
                                    (Tropic.Lin.finish q4 q12 true q11 true (Tropic.Pack.spot (Nat.pow 7 7)) (Tropic.spot_intro q4 q12 7 q11 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 7 6)) (Tropic.Pack.spot (Nat.pow 7 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 8)))
                                       (Tropic.Pack.spot (Nat.pow 7 6)))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q40) 0 (@Tropic.checked q4 q12 _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q11) (@And.left _ _ (@Slack_growth _))) :)
                                  have q45 := fun (q43 : Tropic.Good q4 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q4 true true q11) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q11) (@And.left _ _ (@Slack_growth _))
                                    (Tropic.Step.of_zero q4 q11 true q43)
                                  have q47 := fun (q34 : Tropic.Good q4 true true q10) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42) q45 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q10 99 rfl)
                                    (@Tropic.Step.sign_zero q4 q10 (@Tropic.Step.pow_even q4 _ q10 50 rfl) q34))
                                  have q49 := fun (q27 : ¬Tropic.Cmp q4 q28 q10 q7) => have q30 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q12 5 q7 7 rfl rfl) q27 :); have q33 := (Tropic.Lin.plus _ _ _ _
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 5))) q30 (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q31 q32) :);
                                    (Tropic.Lin.finish q4 q12 true q10 true (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.spot_intro q4 q12 4 q10 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 5)))
                                       (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q33) 0 (@Tropic.checked q4 q12 _ 7 rfl rfl) q47 :)
                                  have q52 := fun (q50 : Tropic.Good q4 false false q10) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42) q45 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q10 99 rfl) q50)
                                  have q54 := fun (q26 : Tropic.Good q4 false false q8) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) q52 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 q7 q8 9 rfl) q26)
                                  have q55 := Tropic.Step.prod_sign q4 q6 q8 q9 rfl false false (Tropic.Step.pow_even q4 2 q6 30 rfl) (Tropic.Step.pow_even q4 q7 q8 5 rfl)
                                  have q57 := fun (q21 : Tropic.Good q4 true true q9) => Tropic.Step.prod_nz q4 q6 q8 q9 rfl q25 q54 (Tropic.Step.sign_zero _ _ q55 q21)
                                  have q59 := fun (q1 : ¬0 < q2) => have q17 := (fun (q16 : ¬Tropic.Good q4 true true q2) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ q2) q16) :); have q18 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _
                                    (Tropic.spot_intro q4 q12 2 q2 7 rfl rfl) (Classical.byContradiction q17) :); have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q18 (Tropic.Pack.spot (Nat.pow 7 0))
                                    (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q13 q19) :); (Tropic.Lin.finish q4 q12 true q9 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                      (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 0))))
                                                                                      (Tropic.Lin.plus _ _ _ _ _ q15 _ q20) 0 (@Tropic.checked q4 q12 _ 7 rfl rfl) q57 :)
                                  exact Classical.byContradiction q59)
  unfold Piece; (suffices q0 : ∀ (capture : ℕ), (@LT.lt ℝ _ 0 (Nat.cast capture)) → Nonempty (Fin capture) from (by
                    set_option backward.isDefEq.respectTransparency false in
                    have q17 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q15 := (fun
                      (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 chunks q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
                      (@hnatCast._proof_1 ℝ Real.instNatCast chunks) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast chunks) _ (fun i => Nat.cast (q2 i)) q4 q6 :); have q8 := (Transfer.Prog.tr_readProp _
                      (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q14 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), @LT.lt ℝ _ 0 (Nat.cast (q2 (q9.run i)))) => have q11 := (Transfer.tr_nonempty (HFin chunks) _
                      (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q9))) :); have q13 := (Transfer.finish _ _ q11 (fun
                      (q12 : ShelfModel.Sample) => q0 _ (q10 q12)) :); (Transfer.doneBase q9.stage _ q13 :) :); (Transfer.dischargeProof _ _ _ a _ q8 q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q15 :)
                    exact Transfer.doneClose _ _ q17); clear a; intro capture a); exact ⟨⟨0,by exact_mod_cast a⟩⟩

set_option maxHeartbeats 4000000 in
instance : root.Small Piece := Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 : (Hy ℝ) := hnatCast chunks
                                                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                     let q6 := Slack 700000000
                                                     have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Slack_growth _))
                                                       (Tropic.Step.of_zero q5 q6 true q3)
                                                     let q9 := Scale.v root
                                                     let q10 := Tropic.Step.one q5
                                                     have q11 := Tropic.Step.cmp_link q5 q9 q6 q10 (@And.right _ _ (@SlackS_cmp _)) q8
                                                     have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                     let q13 : (Hy ℝ) := hnatCast cols
                                                     let q14 := 2 ^ 60 * q13 ^ 10
                                                     let q15 : (Tropic.Basis q5) := { base := 4289, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast base))
                                                                                        (Tropic.fork q5 3 (fun h => 2) (Tropic.fork q5 4 (fun h => 2 ^ 60) fun h => q13))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q13 ^ 10)
                                                       (Tropic.fork q5 7 (fun h => q14) fun h => hnatCast base ^ 100)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 (hnatCast base) q6) fun h => q6) (Tropic.fork q5 11
                                                       (fun h => Tropic.Op.sub q5 q2 q14) fun h => Tropic.Op.sub q5 q13 (hnatCast base ^ 100)))) }
                                                     have q16 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q15 0 q10 4289 rfl rfl)
                                                     have q17 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q16)
                                                     have q18 := Tropic.spot_intro q5 q15 2 (hnatCast base) 4289 rfl rfl
                                                     let q20 := Tropic.Step.two q5
                                                     have q21 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 9 _ 4289 rfl rfl) q6 _
                                                       (Tropic.spot_intro q5 q15 10 q6 4289 rfl rfl) _ _ q18 (@Tropic.Op.subRow q5 _ q6)))
                                                     have q22 := Tropic.spot_intro q5 q15 9 (Tropic.Op.sub q5 (hnatCast base) q6) 4289 rfl rfl
                                                     have q23 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q6) base_cast)
                                                     have q26 := fun (q19 : ¬Tropic.Cmp q5 q20 q6 (hnatCast base)) => have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 2)))
                                                       (Tropic.Lin.ofSmall _ _ true _ true _ _ q18 q19) (Tropic.Pack.spot (Nat.pow 4289 9)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q22 q23) :);
                                                       (Tropic.Lin.finish q5 q15 true q6 true (Tropic.Pack.spot (Nat.pow 4289 10)) (Tropic.spot_intro q5 q15 10 q6 4289 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4289 9)) (Tropic.Pack.spot (Nat.pow 4289 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 2))))) (Tropic.Pack.plus
                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 2))) (Tropic.Pack.spot (Nat.pow 4289 9)))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q24) 0 (@Tropic.checked q5 q15 _ 4289 rfl rfl)
                                                          (@Iff.mp _ _ (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Slack_growth _))) :)
                                                     have q27 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q8
                                                     have q28 := Tropic.Mag.weak _ _ _ _ _ _ q18 _ _ (Tropic.spot_intro q5 q15 0 q10 4289 rfl rfl) (@And.right _ _ root_cmp) q27 (Tropic.Mag.rootMark q5 q9)
                                                     have q29 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q17 1059) _ (Tropic.Mag.times _ _ _ _ q28 1000)
                                                     have q32 := fun (q30 : Tropic.Good q5 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q30)
                                                     have q33 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q15 3 2 4289 rfl rfl) _ _ (Tropic.spot_intro q5 q15 4 (2 ^ 60) 4289 rfl rfl) _ rfl q32
                                                     have q34 := Tropic.spot_intro q5 q15 6 (q13 ^ 10) 4289 rfl rfl
                                                     have q38 := Tropic.spot_intro q5 q15 11 (Tropic.Op.sub q5 q2 q14) 4289 rfl rfl
                                                     have q39 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q14) chunks_cast)
                                                     have q51 := Tropic.Mag.ofUnit _ _ q9 _ q33
                                                     have q54 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q5 q15 q9 _ (@Tropic.Mag.ofPow q5 q15 _ _ q18 _ _ (@Tropic.spot_intro q5 q15 8 _ 4289 rfl rfl) 100 rfl q27)) 10
                                                     have q61 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2)
                                                     have q63 := fun (q57 : ¬Tropic.Cmp q5 q20 2 q10) => have q58 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q15 0 q10 4289 rfl rfl) q57 :);
                                                       have q59 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 0))) q58 2 :); have q60 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q15 _ _ _
                                                       (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.rscale q5 q15 _ _ (Tropic.spot_intro q5 q15 3 2 4289 rfl rfl) q10 _ (Tropic.spot_intro q5 q15 0 q10 4289 rfl rfl) 1 2
                                                       (Tropic.Op.castRow q5 2)))) _ q59 :); (Tropic.Lin.finish q5 q15 true 2 true (Tropic.Pack.spot (Nat.pow 4289 3)) (Tropic.spot_intro q5 q15 3 2 4289 rfl rfl) (Tropic.Pack.plus
                                                                                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4289 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                (Tropic.Pack.spot (Nat.pow 4289 0)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 0))) 2)) q60 0
                                                                                                (@Tropic.checked q5 q15 _ 4289 rfl rfl) q61 :)
                                                     have q64 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 3 2 4289 rfl rfl) _ _ (Tropic.spot_intro q5 q15 0 q10 4289 rfl rfl) (Classical.byContradiction q63) q32
                                                       (Tropic.Mag.twoMark q5 q9)
                                                     have q65 := Tropic.spot_intro q5 q15 8 (hnatCast base ^ 100) 4289 rfl rfl
                                                     have q67 := Tropic.spot_intro q5 q15 12 (Tropic.Op.sub q5 q13 (hnatCast base ^ 100)) 4289 rfl rfl
                                                     have q68 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q13 _) cols_cast)
                                                     have q80 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4289 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 0)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 0))) 1059) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 4289 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 2)))) 1000)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4289 3)) 60)
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 4)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4289 5)) 10) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 4289 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4289 4)) (Tropic.Pack.spot (Nat.pow 4289 6))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 4289 7)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4289 2)) 100) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 4289 8)))) 10)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4289 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 1)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4289 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 3)))) 60) (Tropic.Pack.times (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 4289 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 5)))) 10)))))) 4289 rfl rfl
                                                     have q82 := fun (q1 : ¬Scale.Mod root q2) => have q44 := (fun (q42 : Tropic.Good q5 true true q2) => have q43 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast chunks) q42 :);
                                                       (Tropic.Step.cmp_z q5 q9 q2 q10 q1 q43 :) :); have q46 := (fun (q36 : ¬Tropic.Cmp q5 q20 q2 q14) => have q37 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                       (Tropic.spot_intro q5 q15 7 q14 4289 rfl rfl) q36 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 7))) q37 (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 4289 11))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q38 q39) :); have q41 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q15 _ q2 _ (@Tropic.Lin.radd q5 q15 _ _
                                                       (@Tropic.spot_intro q5 q15 11 _ 4289 rfl rfl) q14 _ (@Tropic.spot_intro q5 q15 7 q14 4289 rfl rfl) q2 _ (Tropic.spot_intro q5 q15 1 q2 4289 rfl rfl)
                                                       (@Tropic.Op.subRow q5 q2 q14))) _ q40 :); (Tropic.Lin.finish q5 q15 true q2 true (Tropic.Pack.spot (Nat.pow 4289 1)) (Tropic.spot_intro q5 q15 1 q2 4289 rfl rfl) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4289 11)) (Tropic.Pack.spot (Nat.pow 4289 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 1)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 11))))) q41 0 (@Tropic.checked q5 q15 _ 4289 rfl rfl) q44 :) :);
                                                       have q49 := (fun (q35 : Tropic.Good q5 false false q13) => have q47 := (Tropic.Step.prod_right q5 (2 ^ 60) (q13 ^ 10) q14 rfl (@Iff.mpr _ _
                                                       (@Tropic.Step.pow_zero_link q5 q13 _ 9 rfl) q35) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q46) (Tropic.Step.cmp_z q5 q9 q2 q10 q1) q47 :) :);
                                                       have q50 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q15 5 q13 4289 rfl rfl) _ _ q34 _ rfl q49 :); have q52 := (Tropic.Mag.ofUnit _ _ q9 _ q50 :);
                                                       have q53 := (Tropic.Mag.plus _ _ _ _ q29 _ (Tropic.Mag.plus _ _ _ _ q51 _ q52) :); have q55 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q15 q9 _ (@Tropic.Mag.ofMul q5 q15 _ _
                                                       (Tropic.spot_intro q5 q15 4 (2 ^ 60) 4289 rfl rfl) _ _ q34 q14 _ (Tropic.spot_intro q5 q15 7 q14 4289 rfl rfl) rfl (@Tropic.Step.cmp_link q5 q20 q2 q14 (Classical.byContradiction q46)
                                                       (Tropic.Step.cmp_z q5 q9 q2 q10 q1)))) _ q54 :); have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q2 4289 rfl rfl) _ _ (Tropic.spot_intro q5 q15 7 q14 4289 rfl rfl)
                                                       (Classical.byContradiction q46) (Tropic.Step.cmp_z q5 q9 q2 q10 q1) (Tropic.Mag.twoMark q5 q9) :); have q74 := (fun (q71 : Tropic.Good q5 true true q13) =>
                                                       have q72 := (Tropic.Step.prod_right q5 (2 ^ 60) (q13 ^ 10) q14 rfl (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q5 q13 _ 9 rfl) (@Tropic.Step.sign_zero q5 q13 (@trop_hnatCast _) q71)) :);
                                                       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q46) (Tropic.Step.cmp_z q5 q9 q2 q10 q1) q72 :) :); have q76 := (fun (q66 : ¬Tropic.Cmp q5 q20 q13 (hnatCast base ^ 100)) =>
                                                       have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 8))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q65 q66) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 4289 12))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q67 q68) :); have q70 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q15 _ q13 _ (@Tropic.Lin.radd q5 q15 _ _
                                                       (@Tropic.spot_intro q5 q15 12 _ 4289 rfl rfl) _ _ q65 q13 _ (Tropic.spot_intro q5 q15 5 q13 4289 rfl rfl) (@Tropic.Op.subRow q5 q13 _))) _ q69 :);
                                                       (Tropic.Lin.finish q5 q15 true q13 true (Tropic.Pack.spot (Nat.pow 4289 5)) (Tropic.spot_intro q5 q15 5 q13 4289 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 4289 12)) (Tropic.Pack.spot (Nat.pow 4289 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 4289 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 12))))) q70 0 (@Tropic.checked q5 q15 _ 4289 rfl rfl) q74 :) :); have q77 := (Tropic.Mag.weak _ _ _ _ _ _
                                                       (Tropic.spot_intro q5 q15 5 q13 4289 rfl rfl) _ _ q65 (Classical.byContradiction q76) q49 (Tropic.Mag.twoMark q5 q9) :); have q78 := (Tropic.Mag.plus _ _ _ _
                                                       (Tropic.Mag.times _ _ _ _ q64 60) _ (Tropic.Mag.times _ _ _ _ q77 10) :); have q79 := (Tropic.Mag.plus _ _ _ _ q55 _ (Tropic.Mag.plus _ _ _ _ q56 _ q78) :);
                                                       have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q10 4289 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q2 4289 rfl rfl) q1 q11 _
                                                       (Tropic.Mag.plus _ _ _ _ q53 _ q79) q80 :); (Tropic.Mag.finish _ _ q81 :)
                                                     exact Classical.byContradiction q82))

theorem Piece_card : (hcard Piece:ℝˢ) = chunks := by
  unfold Piece; rw [hcard_hFin]

def steps : ℕˢ := cols^11
theorem steps_cast : (steps:ℝˢ) = (cols:ℝˢ)^11 := by
  unfold steps; push_cast; rfl

abbrev Iter := HFin steps
instance : Nonempty Iter := by
  have a : (0:ℝˢ) < steps := by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 : (Hy ℝ) := hnatCast steps
                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                 let q5 : (Hy ℝ) := hnatCast cols
                                 let q6 := q5 ^ 11
                                 let q7 : (Hy ℝ) := hnatCast base ^ 100
                                 let q8 := Slack 700000000
                                 let q9 : (Tropic.Basis q4) := { base := 7, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q2 q6) fun h => q6) (Tropic.fork q4 2 (fun h => q2) fun h =>
                                                                   Tropic.Op.sub q4 q5 q7)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q7) fun h => q5) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (hnatCast base) q8) (Tropic.fork q4 7
                                   (fun h => q8) fun h => hnatCast base))) }
                                 have q10 := Tropic.spot_intro q4 q9 0 (Tropic.Op.sub q4 q2 q6) 7 rfl rfl
                                 have q11 := Tropic.Lin.radd _ _ _ _ q10 _ _ (Tropic.spot_intro q4 q9 1 q6 7 rfl rfl) _ _ (Tropic.spot_intro q4 q9 2 q2 7 rfl rfl) (Tropic.Op.subRow q4 q2 q6)
                                 have q12 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzNeg _ _ _ q11)
                                 have q16 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q2 q6) steps_cast)
                                 let q20 := Tropic.Step.two q4
                                 have q21 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzNeg q4 q9 _ (@Tropic.Lin.radd q4 q9 _ _ (@Tropic.spot_intro q4 q9 3 _ 7 rfl rfl) q7 _ (Tropic.spot_intro q4 q9 4 q7 7 rfl rfl) q5 _
                                   (@Tropic.spot_intro q4 q9 5 q5 7 rfl rfl) (@Tropic.Op.subRow q4 q5 q7)))
                                 have q23 := Tropic.spot_intro q4 q9 3 (Tropic.Op.sub q4 q5 q7) 7 rfl rfl
                                 have q24 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q5 q7) cols_cast)
                                 have q28 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzNeg q4 q9 _ (@Tropic.Lin.radd q4 q9 _ _ (@Tropic.spot_intro q4 q9 6 _ 7 rfl rfl) q8 _ (Tropic.spot_intro q4 q9 7 q8 7 rfl rfl) _ _
                                   (@Tropic.spot_intro q4 q9 8 _ 7 rfl rfl) (@Tropic.Op.subRow q4 _ q8)))
                                 have q29 := Tropic.spot_intro q4 q9 8 (hnatCast base) 7 rfl rfl
                                 have q30 := Tropic.spot_intro q4 q9 6 (Tropic.Op.sub q4 (hnatCast base) q8) 7 rfl rfl
                                 have q31 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q8) base_cast)
                                 have q34 := fun (q27 : ¬Tropic.Cmp q4 q20 q8 (hnatCast base)) => have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 8))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q29 q27)
                                   (Tropic.Pack.spot (Nat.pow 7 6)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q30 q31) :);
                                   (Tropic.Lin.finish q4 q9 true q8 true (Tropic.Pack.spot (Nat.pow 7 7)) (Tropic.spot_intro q4 q9 7 q8 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 7 6)) (Tropic.Pack.spot (Nat.pow 7 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 8))) (Tropic.Pack.spot
                                      (Nat.pow 7 6)))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q32) 0 (@Tropic.checked q4 q9 _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q8) (@And.left _ _ (@Slack_growth _))) :)
                                 have q37 := fun (q35 : Tropic.Good q4 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q4 true true q8) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q8) (@And.left _ _ (@Slack_growth _))
                                   (Tropic.Step.of_zero q4 q8 true q35)
                                 have q39 := fun (q26 : Tropic.Good q4 true true q7) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q37 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q7 99 rfl) (@Tropic.Step.sign_zero q4 q7
                                   (@Tropic.Step.pow_even q4 _ q7 50 rfl) q26))
                                 have q41 := fun (q19 : ¬Tropic.Cmp q4 q20 q7 q5) => have q22 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q9 5 q5 7 rfl rfl) q19 :); have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 7 5))) q22 (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q23 q24) :);
                                   (Tropic.Lin.finish q4 q9 true q7 true (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.spot_intro q4 q9 4 q7 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 5))) (Tropic.Pack.spot
                                      (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q25) 0 (@Tropic.checked q4 q9 _ 7 rfl rfl) q39 :)
                                 have q44 := fun (q42 : Tropic.Good q4 false false q7) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q37 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q7 99 rfl) q42)
                                 have q45 := Iff.mpr (Tropic.Step.pow_odd q4 q5 q6 5 rfl false) (trop_hnatCast cols)
                                 have q48 := fun (q18 : Tropic.Good q4 true true q6) => have q46 := (@Iff.mp (Tropic.Good q4 false false q6) (Tropic.Good q4 false false q5) (Tropic.Step.pow_zero_link q4 q5 q6 10 rfl)
                                   (Tropic.Step.sign_zero _ _ q45 q18) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q44 q46 :)
                                 have q50 := fun (q1 : ¬0 < q2) => have q14 := (fun (q13 : ¬Tropic.Good q4 true true q2) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ q2) q13) :); have q15 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _
                                   (Tropic.spot_intro q4 q9 2 q2 7 rfl rfl) (Classical.byContradiction q14) :); have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q15 (Tropic.Pack.spot (Nat.pow 7 0))
                                   (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q10 q16) :); (Tropic.Lin.finish q4 q9 true q6 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                     (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 0))))
                                                                                     (Tropic.Lin.plus _ _ _ _ _ q12 _ q17) 0 (@Tropic.checked q4 q9 _ 7 rfl rfl) q48 :)
                                 exact Classical.byContradiction q50)
  unfold Iter; (suffices q0 : ∀ (capture : ℕ), (@LT.lt ℝ _ 0 (Nat.cast capture)) → Nonempty (Fin capture) from (by
                   set_option backward.isDefEq.respectTransparency false in
                   have q17 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q15 := (fun
                     (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 steps q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ steps _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
                     (@hnatCast._proof_1 ℝ Real.instNatCast steps) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast steps) _ (fun i => Nat.cast (q2 i)) q4 q6 :); have q8 := (Transfer.Prog.tr_readProp _
                     (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q14 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), @LT.lt ℝ _ 0 (Nat.cast (q2 (q9.run i)))) => have q11 := (Transfer.tr_nonempty (HFin steps) _
                     (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q9))) :); have q13 := (Transfer.finish _ _ q11 (fun
                     (q12 : ShelfModel.Sample) => q0 _ (q10 q12)) :); (Transfer.doneBase q9.stage _ q13 :) :); (Transfer.dischargeProof _ _ _ a _ q8 q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q15 :)
                   exact Transfer.doneClose _ _ q17); clear a; intro capture a); exact ⟨⟨0,by exact_mod_cast a⟩⟩

set_option maxHeartbeats 4000000 in
instance : root.Small Iter := Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                                                    let q2 : (Hy ℝ) := hnatCast steps
                                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                    let q6 := Slack 700000000
                                                    have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Slack_growth _))
                                                      (Tropic.Step.of_zero q5 q6 true q3)
                                                    let q9 := Scale.v root
                                                    let q10 := Tropic.Step.one q5
                                                    have q11 := Tropic.Step.cmp_link q5 q9 q6 q10 (@And.right _ _ (@SlackS_cmp _)) q8
                                                    let q12 : (Hy ℝ) := hnatCast cols
                                                    let q13 : (Tropic.Basis q5) := { base := 4449, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast base)
                                                                                       (Tropic.fork q5 3 (fun h => q12) fun h => q12 ^ 11))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => hnatCast base ^ 100) fun h => Tropic.Op.sub q5
                                                      (hnatCast base) q6) (Tropic.fork q5 7 (fun h => q6) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 q2 (q12 ^ 11)) fun h => Tropic.Op.sub q5 q12 (hnatCast base ^ 100)))) }
                                                    have q14 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q13 0 q10 4449 rfl rfl)
                                                    have q15 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q14)
                                                    have q16 := Tropic.spot_intro q5 q13 2 (hnatCast base) 4449 rfl rfl
                                                    let q18 := Tropic.Step.two q5
                                                    have q19 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 6 _ 4449 rfl rfl) q6 _
                                                      (Tropic.spot_intro q5 q13 7 q6 4449 rfl rfl) _ _ q16 (@Tropic.Op.subRow q5 _ q6)))
                                                    have q20 := Tropic.spot_intro q5 q13 6 (Tropic.Op.sub q5 (hnatCast base) q6) 4449 rfl rfl
                                                    have q21 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q6) base_cast)
                                                    have q24 := fun (q17 : ¬Tropic.Cmp q5 q18 q6 (hnatCast base)) => have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4449 2)))
                                                      (Tropic.Lin.ofSmall _ _ true _ true _ _ q16 q17) (Tropic.Pack.spot (Nat.pow 4449 6)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q20 q21) :);
                                                      (Tropic.Lin.finish q5 q13 true q6 true (Tropic.Pack.spot (Nat.pow 4449 7)) (Tropic.spot_intro q5 q13 7 q6 4449 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4449 6)) (Tropic.Pack.spot (Nat.pow 4449 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4449 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 4449 2))) (Tropic.Pack.spot (Nat.pow 4449 6)))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q22) 0 (@Tropic.checked q5 q13 _ 4449 rfl rfl) (@Iff.mp _ _
                                                      (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Slack_growth _))) :)
                                                    have q25 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q8
                                                    have q26 := Tropic.Mag.weak _ _ _ _ _ _ q16 _ _ (Tropic.spot_intro q5 q13 0 q10 4449 rfl rfl) (@And.right _ _ root_cmp) q25 (Tropic.Mag.rootMark q5 q9)
                                                    have q27 := Tropic.spot_intro q5 q13 4 (q12 ^ 11) 4449 rfl rfl
                                                    have q30 := Tropic.spot_intro q5 q13 8 (Tropic.Op.sub q5 q2 (q12 ^ 11)) 4449 rfl rfl
                                                    have q31 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) steps_cast)
                                                    have q42 := Tropic.Mag.times _ _ _ _ q26 1100
                                                    have q45 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q5 q13 q9 _ (@Tropic.Mag.ofPow q5 q13 _ _ q16 _ _ (@Tropic.spot_intro q5 q13 5 _ 4449 rfl rfl) 100 rfl q25)) 11
                                                    have q47 := Tropic.spot_intro q5 q13 5 (hnatCast base ^ 100) 4449 rfl rfl
                                                    have q49 := Tropic.spot_intro q5 q13 9 (Tropic.Op.sub q5 q12 (hnatCast base ^ 100)) 4449 rfl rfl
                                                    have q50 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q12 _) cols_cast)
                                                    have q61 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4449 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4449 0)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4449 0))) 1099) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                                      (Nat.pow 4449 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4449 2)))) 1100) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4449 3)) 11) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 4449 4)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4449 2)) 100) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 4449 5)))) 11) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4449 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4449 1))))
                                                      (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4449 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4449 3)))) 11))))) 4449 rfl rfl
                                                    have q63 := fun (q1 : ¬Scale.Mod root q2) => have q36 := (fun (q34 : Tropic.Good q5 true true q2) => have q35 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast steps) q34 :);
                                                      (Tropic.Step.cmp_z q5 q9 q2 q10 q1 q35 :) :); have q38 := (fun (q29 : ¬Tropic.Cmp q5 q18 q2 (q12 ^ 11)) => have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 4449 4))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q27 q29) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4449 8))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q30 q31) :);
                                                      have q33 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q13 _ q2 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 8 _ 4449 rfl rfl) _ _ q27 q2 _
                                                      (Tropic.spot_intro q5 q13 1 q2 4449 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q32 :); (Tropic.Lin.finish q5 q13 true q2 true (Tropic.Pack.spot (Nat.pow 4449 1))
                                                      (Tropic.spot_intro q5 q13 1 q2 4449 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4449 8)) (Tropic.Pack.spot (Nat.pow 4449 4)))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4449 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4449 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 4449 8))))) q33 0 (@Tropic.checked q5 q13 _ 4449 rfl rfl) q36 :) :); have q40 := (fun (q28 : Tropic.Good q5 false false q12) => Tropic.Step.cmp_link _ _ _ _
                                                      (Classical.byContradiction q38) (Tropic.Step.cmp_z q5 q9 q2 q10 q1) (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q5 q12 _ 10 rfl) q28) :); have q41 := (Tropic.Mag.ofPow _ _ _ _
                                                      (Tropic.spot_intro q5 q13 3 q12 4449 rfl rfl) _ _ q27 _ rfl q40 :); have q43 := (Tropic.Mag.ofUnit _ _ q9 _ q41 :); have q44 := (Tropic.Mag.plus _ _ _ _
                                                      (Tropic.Mag.times _ _ _ _ q15 1099) _ (Tropic.Mag.plus _ _ _ _ q42 _ q43) :); have q46 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q2 4449 rfl rfl) _ _ q27
                                                      (Classical.byContradiction q38) (Tropic.Step.cmp_z q5 q9 q2 q10 q1) (Tropic.Mag.twoMark q5 q9) :); have q55 := (fun (q53 : Tropic.Good q5 true true q12) => Tropic.Step.cmp_link _ _ _ _
                                                      (Classical.byContradiction q38) (Tropic.Step.cmp_z q5 q9 q2 q10 q1) (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q5 q12 _ 10 rfl) (@Tropic.Step.sign_zero q5 q12 (@trop_hnatCast _) q53)) :);
                                                      have q57 := (fun (q48 : ¬Tropic.Cmp q5 q18 q12 (hnatCast base ^ 100)) => have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4449 5)))
                                                      (Tropic.Lin.ofSmall _ _ true _ true _ _ q47 q48) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4449 9))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q49 q50) :);
                                                      have q52 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q13 _ q12 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 9 _ 4449 rfl rfl) _ _ q47 q12 _
                                                      (Tropic.spot_intro q5 q13 3 q12 4449 rfl rfl) (@Tropic.Op.subRow q5 q12 _))) _ q51 :); (Tropic.Lin.finish q5 q13 true q12 true (Tropic.Pack.spot (Nat.pow 4449 3))
                                                      (Tropic.spot_intro q5 q13 3 q12 4449 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4449 9)) (Tropic.Pack.spot (Nat.pow 4449 5)))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4449 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4449 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 4449 9))))) q52 0 (@Tropic.checked q5 q13 _ 4449 rfl rfl) q55 :) :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 3 q12 4449 rfl rfl) _ _ q47
                                                      (Classical.byContradiction q57) q40 (Tropic.Mag.twoMark q5 q9) :); have q59 := (Tropic.Mag.plus _ _ _ _ q46 _ (Tropic.Mag.times _ _ _ _ q58 11) :);
                                                      have q60 := (Tropic.Mag.plus _ _ _ _ q44 _ (Tropic.Mag.plus _ _ _ _ q45 _ q59) :); have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q10 4449 rfl rfl) _ _
                                                      (Tropic.spot_intro q5 q13 1 q2 4449 rfl rfl) q1 q11 _ q60 q61 :); (Tropic.Mag.finish _ _ q62 :)
                                                    exact Classical.byContradiction q63))

theorem Iter_card : (hcard Iter:ℝˢ) = steps := by
  unfold Iter; rw [hcard_hFin]

abbrev Row := Piece ×ᵢ Depth
/-- Bit matrix. Rows chunked into pieces. -/
abbrev Vertex := Tape Col Row

abbrev SumSeed (I J : NSA.Obj.{0}) := Bit ×ᵢ (I ×ᵢ J)
abbrev Gen := SumSeed (HPerm Col) (SumSeed Col (Piece ×ᵢ Packet Depth))

instance : Nonempty (HPerm Col) := ⟨1⟩

theorem vertex_size : hcard Vertex = 2^(cols * (chunks * height)) := by
  unfold Vertex Tape Packet Col Row Piece Depth Bit
  (suffices q0 : ∀ (capture capture_1 capture_2 : ℕ), Nat.card (Fin capture × Fin capture_1 → Fin capture_2 → Bool) = Nat.cast (nat_lit 2) ^ (capture_2 * (capture * capture_1)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q8 := Arr (ProdObj (HFin chunks) (HFin height)) (Arr (HFin cols) (fixed Bool))
      have q26 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q27 := chunks * height
      have q28 := @instPowHy._proof_1 ℕ ℕ NPow.toPow 2 (cols * q27)
      have q44 := fun (q1 : ShelfModel.Stage) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q42 := (fun
        (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 chunks q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin chunks) _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q10 :); have q40 := (fun (q4 : ShelfModel.Sample → ℕ)
        (q5 : Rep q1 height q4) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q12 :);
        have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin height) _ (fun i => Fin (q4 i)) q11 q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q14 :);
        have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (ProdObj (HFin chunks) (HFin height)) _ (fun i => Fin (q2 i) × Fin (q4 i)) (@Transfer.Prog.models_empty q1) q15 :);
        have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat chunks height) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q4 q9 q5) :); have q38 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 cols q6) =>
        have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ (HFin cols) _ (fun i => Fin (q6 i)) (@Transfer.Prog.models_empty q1) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i =>
        Bool) q19 (@Transfer.tr_std q1 Type Bool) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Arr (HFin cols)
        (fixed Bool)) _ (fun i => Fin (q6 i) → Bool) q16 q21 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _
        (fun i => Fin (q2 i) × Fin (q4 i) → Fin (q6 i) → Bool) (@Transfer.Prog.models_empty q1) q23 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q8) _ q24 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q27 _ (fun i => q2 i * q4 i) q17 q30 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat cols q27) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        (cols * q27) _ (fun i => q6 i * (q2 i * q4 i)) q29 q32 :); have q34 := (Transfer.tr_eq _ _ (hcard q8) _ _ _ q25 (Transfer.Prog.rep_read _ _ _ _ _ q28 _ q33) :); have q36 := (fun (q35 : ShelfModel.Sample) => q0 (q2 q35) (q4 q35)
        (q6 q35) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q34 q36) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q40 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q42 :)
      exact Transfer.doneClose _ _ q44); intro capture capture capture)
  simp [ ← pow_mul]

set_option maxHeartbeats 4000000 in
theorem gen_size : hcard Gen ≤ 2^(3*height) := by
  (suffices q0 : chunks ≤ 2 ^ height → hcard Gen ≤ 2 ^ (3 * height) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q4 : (Hy ℝ) := hnatCast height
      have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
      let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
      let q7 := Q 509999999
      let q8 := Slack 700000000
      let q9 := Tropic.Step.one q6
      have q10 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q8 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
      have q13 := fun (q11 : Tropic.Good q6 false false q9) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q11)
      let q14 : (Hy ℝ) := hnatCast cols
      let q15 := q14 ^ 5
      let q16 : (Hy ℝ) := hnatCast base ^ 100
      let q17 : (Tropic.Basis q6) := { base := 3025, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => q4) (Tropic.fork q6 3 (fun h => q14) fun h => q15))) (Tropic.fork q6 6
        (Tropic.fork q6 5 (fun h => hnatCast base) fun h => q16) (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 q4 q15) (Tropic.fork q6 8 (fun h => Tropic.Op.sub q6 q14 q16) fun h => Tropic.Op.sub q6 (hnatCast base) q8))) }
      have q18 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q17 0 q9 3025 rfl rfl)
      have q19 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q7 _ q18) 499
      let q21 := Tropic.Step.two q6
      have q24 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 7 _ 3025 rfl rfl) q15 _ (Tropic.spot_intro q6 q17 4 q15 3025 rfl rfl) q4 _
        (Tropic.spot_intro q6 q17 2 q4 3025 rfl rfl) (@Tropic.Op.subRow q6 q4 q15)))
      have q26 := Tropic.spot_intro q6 q17 7 (Tropic.Op.sub q6 q4 q15) 3025 rfl rfl
      have q27 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q4 q15) height_cast)
      have q31 := Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 8 _ 3025 rfl rfl) q16 _ (Tropic.spot_intro q6 q17 6 q16 3025 rfl rfl) q14 _
        (@Tropic.spot_intro q6 q17 3 q14 3025 rfl rfl) (@Tropic.Op.subRow q6 q14 q16)))
      have q33 := Tropic.spot_intro q6 q17 8 (Tropic.Op.sub q6 q14 q16) 3025 rfl rfl
      have q34 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q14 q16) cols_cast)
      have q38 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 9 _ 3025 rfl rfl) q8 _ (Tropic.spot_intro q6 q17 1 q8 3025 rfl rfl) _ _
        (@Tropic.spot_intro q6 q17 5 _ 3025 rfl rfl) (@Tropic.Op.subRow q6 _ q8)))
      have q39 := Tropic.spot_intro q6 q17 5 (hnatCast base) 3025 rfl rfl
      have q40 := Tropic.spot_intro q6 q17 9 (Tropic.Op.sub q6 (hnatCast base) q8) 3025 rfl rfl
      have q41 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q8) base_cast)
      have q44 := fun (q37 : ¬Tropic.Cmp q6 q21 q8 (hnatCast base)) => have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3025 5))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q39 q37) (Tropic.Pack.spot
        (Nat.pow 3025 9)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q40 q41) :); (Tropic.Lin.finish q6 q17 true q8 true (Tropic.Pack.spot (Nat.pow 3025 1)) (Tropic.spot_intro q6 q17 1 q8 3025 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3025 9)) (Tropic.Pack.spot (Nat.pow 3025 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 3025 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3025 5))) (Tropic.Pack.spot (Nat.pow 3025 9))))
                                                                            (Tropic.Lin.plus _ _ _ _ _ q38 _ q42) 0 (@Tropic.checked q6 q17 _ 3025 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q8) (@And.left _ _ (@Slack_growth _))) :)
      let q46 := Tropic.Step.zero q6
      have q48 := fun (q45 : Tropic.Good q6 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q6 true true q8) (Tropic.Op.ltNot q6 q46 q8) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q6 q8 true q45)
      have q50 := fun (q36 : Tropic.Good q6 true true q16) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q48 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q16 99 rfl) (@Tropic.Step.sign_zero q6 q16
        (@Tropic.Step.pow_even q6 _ q16 50 rfl) q36))
      have q52 := fun (q30 : ¬Tropic.Cmp q6 q21 q16 q14) => have q32 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q17 3 q14 3025 rfl rfl) q30 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 3025 3))) q32 (Tropic.Pack.spot (Nat.pow 3025 8)) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q33 q34) :);
        (Tropic.Lin.finish q6 q17 true q16 true (Tropic.Pack.spot (Nat.pow 3025 6)) (Tropic.spot_intro q6 q17 6 q16 3025 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3025 8))
           (Tropic.Pack.spot (Nat.pow 3025 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3025 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3025 3))) (Tropic.Pack.spot (Nat.pow 3025 8))))
           (Tropic.Lin.plus _ _ _ _ _ q31 _ q35) 0 (@Tropic.checked q6 q17 _ 3025 rfl rfl) q50 :)
      have q55 := fun (q53 : Tropic.Good q6 false false q16) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q48 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q16 99 rfl) q53)
      have q56 := Iff.mpr (Tropic.Step.pow_odd q6 q14 q15 2 rfl false) (trop_hnatCast cols)
      have q59 := fun (q29 : Tropic.Good q6 true true q15) => have q57 := (@Iff.mp (Tropic.Good q6 false false q15) (Tropic.Good q6 false false q14) (Tropic.Step.pow_zero_link q6 q14 q15 4 rfl) (Tropic.Step.sign_zero _ _ q56 q29) :);
        (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q52) q55 q57 :)
      have q61 := fun (q23 : ¬Tropic.Cmp q6 q21 q15 q4) => have q25 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q17 2 q4 3025 rfl rfl) q23 :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 3025 2))) q25 (Tropic.Pack.spot (Nat.pow 3025 7)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q26 q27) :);
        (Tropic.Lin.finish q6 q17 true q15 true (Tropic.Pack.spot (Nat.pow 3025 4)) (Tropic.spot_intro q6 q17 4 q15 3025 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3025 7))
           (Tropic.Pack.spot (Nat.pow 3025 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3025 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3025 2))) (Tropic.Pack.spot (Nat.pow 3025 7))))
           (Tropic.Lin.plus _ _ _ _ _ q24 _ q28) 0 (@Tropic.checked q6 q17 _ 3025 rfl rfl) q59 :)
      have q64 := fun (q62 : Tropic.Good q6 false false q15) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q52) q55 (@Iff.mp _ _ (Tropic.Step.pow_zero_link q6 q14 q15 4 rfl) q62)
      have q65 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q61) q64
      have q67 := Tropic.Mag.ofUnit _ _ q7 _ (@Tropic.Mag.negUnit q6 q17 _ (@Tropic.Mag.ofPow q6 q17 q14 _ (Tropic.spot_intro q6 q17 3 q14 3025 rfl rfl) q15 _ (Tropic.spot_intro q6 q17 4 q15 3025 rfl rfl) 5 rfl
        (@Tropic.Step.cmp_link q6 q21 q16 q14 (Classical.byContradiction q52) q55)))
      have q68 := Tropic.Mag.ofUnit _ _ q7 _ (@Tropic.Mag.negUnit q6 q17 _ (@Tropic.Mag.ofPow q6 q17 _ _ q39 q16 _ (Tropic.spot_intro q6 q17 6 q16 3025 rfl rfl) 100 rfl (@Tropic.Step.cmp_link q6 q21 q8 _
        (Classical.byContradiction q44) q48)))
      have q69 := Tropic.Mag.plus _ _ _ _ q67 _ (Tropic.Mag.times _ _ _ _ q68 5)
      have q71 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q17 q7 _ (@Tropic.Mag.times q6 q17 q7 _ (@Tropic.Mag.strong q6 q17 q7 q7 q9 _ (Tropic.spot_intro q6 q17 0 q9 3025 rfl rfl) q8 _
        (Tropic.spot_intro q6 q17 1 q8 3025 rfl rfl) q10 q13) 499) _ (@Tropic.Mag.times q6 q17 q7 _ (@Tropic.Mag.weak q6 q17 q7 q21 q8 _ (Tropic.spot_intro q6 q17 1 q8 3025 rfl rfl) _ _ q39 (Classical.byContradiction q44) q48
        (Tropic.Mag.twoMark q6 q7)) 500)) _ (@Tropic.Mag.plus q6 q17 q7 _ (@Tropic.Mag.times q6 q17 q7 _ (@Tropic.Mag.weak q6 q17 q7 q21 q16 _ (Tropic.spot_intro q6 q17 6 q16 3025 rfl rfl) q14 _ (Tropic.spot_intro q6 q17 3 q14 3025 rfl rfl)
        (Classical.byContradiction q52) q55 (Tropic.Mag.twoMark q6 q7)) 5) _ (@Tropic.Mag.weak q6 q17 q7 q21 q15 _ (Tropic.spot_intro q6 q17 4 q15 3025 rfl rfl) q4 _ (Tropic.spot_intro q6 q17 2 q4 3025 rfl rfl)
        (Classical.byContradiction q61) q64 (Tropic.Mag.twoMark q6 q7)))
      have q72 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3025 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3025 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 3025 0)) 499) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3025 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3025 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 3025 3)) 5) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3025 4))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 3025 5)) 100) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 3025 6))))) 5))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3025 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3025 0)))) 499) (Tropic.Pack.times
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3025 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3025 1)))) 500)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3025 3)) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 3025 6)))) 5) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3025 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3025 4)))))))) 3025 rfl rfl
      have q74 := fun (q3 : ¬Much 2 1 q4) => have q22 := (fun (q20 : ¬Tropic.Cmp q6 q21 q4 q9) => q3 (@Iff.mpr _ _ (@Iff.refl _) q20) :); have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 2 q4 3025 rfl rfl) _ _
        (Tropic.spot_intro q6 q17 0 q9 3025 rfl rfl) (Classical.byContradiction q22) q65 (Tropic.Mag.twoMark q6 q7) :); have q70 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q19 _ q66) _ q69 :);
        have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q9 3025 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q8 3025 rfl rfl) q10 q13 _ (Tropic.Mag.plus _ _ _ _ q70 _ q71) q72 :); (Tropic.Mag.finish _ _ q73 :)
      let q75 : (Hy ℝ) := hnatCast (2 ^ height)
      have q76 := @Iff.mp _ (¬Tropic.Cmp q6 q4 q75 q9) (@Iff.refl _) (two_fast _ (Classical.byContradiction q74))
      let q78 : (Hy ℝ) := 2 ^ 60
      let q79 : (Hy ℝ) := hnatCast 2
      have q80 := Tropic.Op.aliasEq q6 q79 2 (@Cash.NSARules.nat_num _ q2)
      have q81 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
      have q82 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q81 rfl
      let q83 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
      have q84 := Tropic.X.NF.scale q6 q9 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) q83 0 2 1 0 rfl (Tropic.Op.castRow q6 2) (Tropic.X.NF.one q6) q82
      have q85 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q81 rfl
      have q86 := Tropic.X.NF.scale q6 2 q79 q83 q83 0 1 0 0 rfl q80 q84 q85
      have q87 := Tropic.X.D.good q6 true q9 false q79 q83 q86 (trop_hnatCast 2)
      have q88 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q81 rfl
      have q89 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q87 q88) (Tropic.X.NF.one q6)
      have q90 := Tropic.X.D.good _ _ q78 _ q9 _ (Tropic.X.NF.one q6) q89
      have q91 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1152921504606846976, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1152921504606846976, 0, 0⟩) q81 rfl
      have q92 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q81 rfl
      have q93 := Tropic.X.NF.powDouble _ q83 1 _ _ (Tropic.X.NF.powFirst q6 q83) q92
      have q94 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q81 rfl
      have q95 := Tropic.X.NF.powStep q6 q83 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨4, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨8, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ)
        (Tropic.X.NF.setup q6))) q93 q94
      have q96 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q81 rfl
      have q97 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨64, 0, 0⟩) (⟨2, 0, 0⟩) (⟨128, 0, 0⟩) q81 rfl
      have q98 := Tropic.X.NF.powStep q6 q83 6 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨64, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨128, 0, 0⟩) (@Cash.Proof.eps
        (Hy ℝ) (Tropic.X.NF.setup q6))) (Tropic.X.NF.powDouble _ q83 3 _ _ q95 q96) q97
      have q99 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨128, 0, 0⟩) (⟨128, 0, 0⟩) (⟨16384, 0, 0⟩) q81 rfl
      have q100 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨16384, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32768, 0, 0⟩) q81 rfl
      have q101 := Tropic.X.NF.powStep q6 q83 14 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨16384, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨32768, 0, 0⟩)
        (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (Tropic.X.NF.powDouble _ q83 7 _ _ q98 q99) q100
      have q102 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨32768, 0, 0⟩) (⟨32768, 0, 0⟩) (⟨1073741824, 0, 0⟩) q81 rfl
      have q103 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1073741824, 0, 0⟩) (⟨1073741824, 0, 0⟩) (⟨1152921504606846976, 0, 0⟩) q81 rfl
      have q104 := Tropic.X.NF.powDouble _ q83 30 _ _ (Tropic.X.NF.powDouble _ q83 15 _ _ q101 q102) q103
      have q105 := Tropic.X.NF.powEnd q6 2 q78 60 q83 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1152921504606846976, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) rfl q84 q104
      have q106 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q90 q91) q105
      have q108 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 1152921504606846976, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1152921504606846976, 0⟩) q81 rfl
      have q109 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)) (⟨0, 1152921504606846976, 0⟩) (⟨1152921504606846976, 0, 0⟩) rfl
      have q113 := fun (q77 : Tropic.Good q6 false false q9) => have q107 := (Tropic.X.D.good _ _ q78 _ q9 _ (Tropic.X.NF.one q6) (Tropic.Step.of_zero _ _ true q77) :); have q110 := (Tropic.X.D.doneNeg _ _ _ _ _
        (Tropic.X.D.scale _ _ _ _ _ _ _ _ q107 q108) q105 q109 :); have q111 := (@Iff.mp (Tropic.Good q6 false false q78) (Tropic.Good q6 false false 2) (Tropic.Step.pow_zero_link q6 2 q78 59 rfl) (Tropic.Step.sign_zero _ _ q106 q110) :);
        (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q6 2) (Tropic.Step.of_zero _ _ true q111) :)
      let q114 := Tropic.Step.cost q6 q4
      let q115 := q14 ^ 10
      let q116 := Tropic.Op.pow q6 q14 2
      let q117 := Tropic.Op.pow q6 q14 1
      let q118 := q79 ^ height
      let q119 : (Tropic.Basis q6) := { base := 57, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q75) (Tropic.fork q6 2 (fun h => q114) (Tropic.fork q6 3 (fun h => q4) fun h => q14))) (Tropic.fork q6 7
        (Tropic.fork q6 5 (fun h => q115) (Tropic.fork q6 6 (fun h => q116) fun h => q117)) (Tropic.fork q6 8 (fun h => Tropic.Op.pow q6 q14 3) (Tropic.fork q6 9 (fun h => q15) fun h => q118))) }
      have q120 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q119 0 q9 57 rfl rfl)
      have q121 := Tropic.Mag.marked q6 q119 q4 q4 (Tropic.Pack.spot (Nat.pow 57 2)) (Tropic.spot_intro q6 q119 2 q114 57 rfl rfl) (Tropic.Mag.rootMark q6 q4)
      have q122 := Tropic.Mag.times q6 q119 q4 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2))) q121 2
      have q123 := Tropic.Mag.ofUnit q6 q119 q4 (Tropic.Pack.spot (Nat.pow 57 0)) q120
      let q129 := q79 ^ height
      have q137 := fun (q130 : ¬Tropic.Cmp q6 q21 q9 q79) => have q131 := (Tropic.X.D.small q6 false q9 false q79 q83 q86 q130 :); have q132 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q131 q88) (Tropic.X.NF.one q6) :);
        have q133 := (Tropic.X.D.good _ _ q78 _ q9 _ (Tropic.X.NF.one q6) (Tropic.Step.of_zero _ _ true q132) :); have q134 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q133 q108) q105 q109 :); have q135 := (@Iff.mp
        (Tropic.Good q6 false false q78) (Tropic.Good q6 false false 2) (Tropic.Step.pow_zero_link q6 2 q78 59 rfl) (Tropic.Step.sign_zero _ _ q106 q134) :);
        (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q6 2) (Tropic.Step.of_zero _ _ true q135) :)
      have q141 := fun (q128 : ¬0 < q129) => have q138 := (Tropic.Op.orElim _ _ (@And.left _ _ (@And.right _ _ (@Cash.NSARules.hyper_powFacts q79 _))) q128 :); have q139 := (Tropic.Step.sign_zero q6 q79 (trop_hnatCast 2) q138 :);
        (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q137) q113 q139 :)
      let q142 : (Hy ℝ) := hnatCast chunks
      have q143 := Tropic.Op.aliasEq q6 q75 q118 (Cash.NSARules.nat_hpow 2 height)
      let q144 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q118 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
      have q145 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q144
      have q146 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q145 (@Eq.refl Bool true)
      let q147 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q144
      have q148 := Tropic.X.NF.scale q6 q118 q75 q147 q147 0 1 0 0 (@Eq.refl Bool true) q143 (Tropic.X.NF.atom q6 q118) q146
      have q149 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q144 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
      let q150 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q142 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
      have q151 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q150)
      have q152 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q149 q151
      have q153 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q142 q75) (Tropic.X.NF.atom q6 q142) q148 q152
      have q158 := @Cash.Proof.preB _ (Tropic.X.NF.setup q6) q14 _ _ _ 2 2 q81
      have q159 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q158 rfl
      have q160 := @Cash.Proof.preB _ (Tropic.X.NF.setup q6) q14 _ _ _ 1 1 q81
      have q161 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q160 rfl
      let q162 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
      let q163 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q162
      have q164 := Tropic.X.NF.powDouble _ q163 1 _ _ (@Tropic.X.NF.powFirst q6 _) q161
      have q165 := @Cash.Proof.preB _ (Tropic.X.NF.setup q6) q14 _ _ _ 4 1 q81
      have q166 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q165 rfl
      let q167 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q14 (nat_lit 5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
      have q168 := Tropic.X.NF.powStep q6 q163 4 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q14 (nat_lit 4) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf
        (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q167) (Tropic.X.NF.powDouble _ q163 2 _ _ q164 q159) q166
      have q169 := @Cash.Proof.preB _ (Tropic.X.NF.setup q6) q14 _ _ _ 5 5 q81
      have q170 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q169 rfl
      let q171 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q14 (nat_lit 10) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
      let q172 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q171
      have q173 := Tropic.X.NF.powEnd q6 q14 q115 10 q163 q172 rfl (Tropic.X.NF.atom q6 q14) (Tropic.X.NF.powDouble _ q163 5 _ _ q168 q170)
      have q175 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q171
      have q176 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 1152921504606846976, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1152921504606846976, 0⟩) q175 rfl
      let q177 := q78 * q115
      have q178 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1152921504606846976, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1152921504606846976, 0, 0⟩) q175 rfl
      have q179 := Tropic.X.NF.mul q6 q78 q115 q177 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1152921504606846976, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) q172 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6)
        (⟨1152921504606846976, 0, 0⟩) q171) rfl q105 q173 q178
      have q180 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q171 (⟨0, 1152921504606846976, 0⟩) (⟨1152921504606846976, 0, 0⟩) rfl
      have q181 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q180 q151
      have q182 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q142 q177) (Tropic.X.NF.atom q6 q142) q179 q181
      have q183 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q142 q177) chunks_cast)
      have q184 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q150 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
      have q185 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
      have q186 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q180 q184 q185
      have q187 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q118 _ _ _ q182 q183) q186
      have q188 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q150)
      have q189 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q180 q188
      have q191 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q144)
      have q192 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q184 q191
      have q198 := fun (q196 : Tropic.Good q6 false false q118) => @Iff.mp (0 < q129) (¬Tropic.Good q6 true true q118) (Tropic.Op.ltNot q6 q46 q118) (Classical.byContradiction q141) (Tropic.Step.of_zero q6 q118 true q196)
      have q203 := Tropic.Op.aliasEq _ _ _ (Tropic.Op.powOne q6 q14)
      have q204 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q162
      have q205 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q204 rfl
      have q206 := Tropic.X.NF.scale q6 q14 q117 q163 q163 0 1 0 0 rfl q203 (Tropic.X.NF.atom q6 q14) q205
      have q208 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q162 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
      have q209 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q162 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
      have q216 := Tropic.Step.square q6 q14 q116 (Tropic.Op.powTwo q6 q14)
      have q217 := Tropic.X.D.good q6 true q117 false q14 q163 (Tropic.X.NF.atom q6 q14) (Cash.NSARules.nat_nonneg cols)
      have q218 := Tropic.Step.prod_sign _ _ _ _ (Tropic.Op.powSplit q6 q14 1 2) _ false (Tropic.X.D.donePos _ _ _ _ q217 q206) q216
      have q219 := Tropic.Step.prod_sign _ _ _ _ (Tropic.Op.powSplit q6 q14 2 3) false false q216 q218
      have q220 := @Cash.Proof.preB _ (Tropic.X.NF.setup q6) q14 _ _ _ 2 3 q81
      have q221 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q220 rfl
      have q222 := Tropic.X.NF.mul _ q14 q14 q116 _ _ _ (Tropic.Op.powTwo q6 q14) (Tropic.X.NF.atom q6 q14) (Tropic.X.NF.atom q6 q14) q161
      have q223 := @Cash.Proof.preB _ (Tropic.X.NF.setup q6) q14 _ _ _ 1 2 q81
      have q224 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q223 rfl
      have q225 := Tropic.X.NF.mul _ _ _ _ _ _ _ (Tropic.Op.powSplit q6 q14 1 2) q206 q222 q224
      have q226 := Tropic.X.NF.mul _ _ _ _ _ _ _ (Tropic.Op.powSplit q6 q14 2 3) q222 q225 q221
      have q227 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q167 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
      let q228 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
      let q229 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q228
      have q230 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q229
      have q231 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q227 q230
      have q232 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q4 q15) (Tropic.X.NF.atom q6 q4) q226 q231
      have q234 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q228 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
      have q236 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q228 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
      have q237 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q167)
      have q238 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q236 q237
      have q249 := fun (q247 : Tropic.Good q6 false false q114) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q247)
      have q263 := fun (q259 : ¬Tropic.Cmp q6 q21 q118 q75) => have q260 := (Tropic.X.D.small q6 false q118 false q75 q147 q148 q259 :); have q261 := (Tropic.X.D.donePos q6 false q118 q147 q260 (Tropic.X.NF.atom q6 q118) :);
        (@Iff.mp (0 < q129) (¬Tropic.Good q6 true true q118) (Tropic.Op.ltNot q6 q46 q118) (Classical.byContradiction q141) (@Tropic.Step.of_zero.{0} q6 q118 true q261) :)
      have q266 := fun (q258 : ¬Tropic.Cmp q6 q21 q75 q118) => have q264 := (Tropic.X.D.small q6 false q75 false q118 q147 (Tropic.X.NF.atom q6 q118) q258 :);
        (Tropic.Step.cmp_link q6 q21 q118 q75 (Classical.byContradiction q263) q198 (Tropic.X.D.donePos q6 false q75 q147 q264 q148) :)
      have q267 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q263) q198
      have q268 := Tropic.Mag.weak q6 q119 q4 q21 q75 (Tropic.Pack.spot (Nat.pow 57 1)) (Tropic.spot_intro q6 q119 1 q75 57 rfl rfl) q118 (Tropic.Pack.spot (Nat.pow 57 10)) (Tropic.spot_intro q6 q119 10 q118 57 rfl rfl)
        (Classical.byContradiction q266) q267 (Tropic.Mag.twoMark q6 q4)
      let q289 := Tropic.Op.mul q6 q4 q15
      have q291 := Tropic.Step.prod_sign q6 q4 q15 q289 (@Eq.refl (Hy ℝ) q289) false false (Cash.NSARules.nat_nonneg height) q219
      have q298 := Tropic.checked q6 q119 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 57 0)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 2)) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 57 3)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 4)) 10) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 5)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 4)) (Tropic.Pack.spot (Nat.pow 57 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 6))))) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 7)) (Tropic.Pack.spot (Nat.pow 57 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 8))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 6)) (Tropic.Pack.spot (Nat.pow 57 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 9))))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 10))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 1)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 4)))) 2) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 10)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 3)) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 57 9)))) 2)))))) 57 rfl rfl
      have q300 := fun (q1 : ¬chunks ≤ 2 ^ height) => have q156 := (fun (q154 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q142 q75)) => q1 (@Iff.mpr _ _ (@Tropic.X.Map.weak q6 _ _ _ _) (@Tropic.Step.sign_cover q6 _ q154)) :);
        have q157 := (Tropic.X.D.good _ _ q118 _ _ _ q153 (Classical.byContradiction q156) :); have q195 := (fun (q127 : ¬Tropic.Cmp q6 q21 q118 q115) => have q174 := (Tropic.X.D.small q6 true q118 true q115 q172 q173 q127 :);
        have q190 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q174 q176) q187 q189 :); have q193 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q157 q190 q192) (Tropic.X.NF.atom q6 q118) q149 :);
        (@Iff.mp (0 < q129) (¬Tropic.Good q6 true true q118) (Tropic.Op.ltNot q6 q46 q118) (Classical.byContradiction q141) q193 :) :); have q200 := (fun (q126 : Tropic.Good q6 false false q14) => Tropic.Step.cmp_link _ _ _ _
        (Classical.byContradiction q195) q198 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q6 q14 q115 9 rfl) q126) :); have q201 := (Tropic.Step.prod_nz q6 q14 q14 q116 (Tropic.Op.powTwo q6 q14) q200 q200 :); have q214 := (fun
        (q202 : Tropic.Good q6 false false q117) => have q207 := (Tropic.X.D.good _ _ q14 _ _ _ q206 (Tropic.Step.of_zero _ _ true q202) :); have q210 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q207 q208)
        (Tropic.X.NF.atom q6 q14) q209 :); have q211 := (Tropic.Step.sign_zero q6 q14 (Cash.NSARules.nat_nonneg cols) q210 :); have q212 := (@Iff.mpr (Tropic.Good q6 false false q115) (Tropic.Good q6 false false q14)
        (Tropic.Step.pow_zero_link q6 q14 q115 9 rfl) q211 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q195) q198 q212 :) :); have q215 := (Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.powSplit q6 q14 1 2) q214 q201 :);
        have q242 := (fun (q125 : ¬Tropic.Cmp q6 q21 q15 q4) => have q233 := (Tropic.X.D.small q6 true q15 true q4 q229 (Tropic.X.NF.atom q6 q4) q125 :); have q235 := (Tropic.X.D.negate q6 true q15 q229 (@Cash.Proof.leaf (Hy ℝ)
        (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q228) q233 q234 :); have q239 := (Tropic.X.D.plus _ _ _ _ _ _ q235 (Tropic.X.D.good _ _ q15 _ _ _ q232 q27) q238 :); have q240 := (Tropic.Step.sign_zero _ _ q219
        (Tropic.X.D.doneNeg _ _ _ _ _ q239 q226 q227) :); (Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.powSplit q6 q14 2 3) q201 q215 q240 :) :); have q243 := (Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.powSplit q6 q14 2 3) q201 q215 :);
        have q244 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q242) q243 :); have q245 := (Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q6 q119 3 q4 57 rfl rfl) _ _ (Tropic.spot_intro q6 q119 2 q114 57 rfl rfl)
        (Tropic.Step.cost_lb q6 q4) q244 (Tropic.Mag.twoMark q6 q4) :); have q246 := (Tropic.Mag.plus _ _ _ _ q121 _ (Tropic.Mag.times _ _ _ _ q245 2) :); have q251 := (Tropic.Mag.ofMul q6 q119 q14 (Tropic.Pack.spot (Nat.pow 57 4))
        (Tropic.spot_intro q6 q119 4 q14 57 rfl rfl) q14 (Tropic.Pack.spot (Nat.pow 57 4)) (Tropic.spot_intro q6 q119 4 q14 57 rfl rfl) q116 (Tropic.Pack.spot (Nat.pow 57 6)) (Tropic.spot_intro q6 q119 6 q116 57 rfl rfl)
        (Tropic.Op.powTwo q6 q14) q201 :); have q252 := (Tropic.Mag.negUnit q6 q119 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 4)) (Tropic.Pack.spot (Nat.pow 57 4))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 57 6)))) q251 :); have q253 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q4 _ q252) 4 :); have q254 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q119 q4 _ (@Tropic.Mag.ofPow q6 q119 q14 _
        (@Tropic.spot_intro q6 q119 4 q14 57 rfl rfl) q115 _ (@Tropic.spot_intro q6 q119 5 q115 57 rfl rfl) 10 rfl q200)) _ q253 :); have q256 := (Tropic.Mag.ofUnit _ _ q4 _ (@Tropic.Mag.negUnit q6 q119 _ (@Tropic.Mag.ofMul q6 q119 q117 _
        (@Tropic.spot_intro q6 q119 7 q117 57 rfl rfl) q116 _ (Tropic.spot_intro q6 q119 6 q116 57 rfl rfl) _ _ (@Tropic.spot_intro q6 q119 8 _ 57 rfl rfl) (Tropic.Op.powSplit q6 q14 1 2) q215)) :); have q257 := (Tropic.Mag.ofUnit _ _ q4 _
        (@Tropic.Mag.negUnit q6 q119 _ (@Tropic.Mag.ofMul q6 q119 q116 _ (Tropic.spot_intro q6 q119 6 q116 57 rfl rfl) _ _ (@Tropic.spot_intro q6 q119 8 _ 57 rfl rfl) q15 _ (@Tropic.spot_intro q6 q119 9 q15 57 rfl rfl)
        (Tropic.Op.powSplit q6 q14 2 3) q243)) :); have q269 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q257 2) _ q268 :); have q270 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q256 2) _ q269 :); have q275 := (fun
        (q271 : ¬Tropic.Cmp q6 q21 q14 q117) => have q272 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q206 q271) (Tropic.X.NF.atom q6 q14) :); have q273 := (@Iff.mpr (Tropic.Good q6 false false q115)
        (Tropic.Good q6 false false q14) (Tropic.Step.pow_zero_link q6 q14 q115 9 rfl) q272 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q195) q198 q273 :) :); have q276 := (Tropic.Mag.weak _ _ _ _ _ _
        (Tropic.spot_intro q6 q119 4 q14 57 rfl rfl) _ _ (Tropic.spot_intro q6 q119 7 q117 57 rfl rfl) (Classical.byContradiction q275) q200 (Tropic.Mag.twoMark q6 q4) :); have q277 := (Tropic.Mag.weak _ _ _ _ _ _
        (Tropic.spot_intro q6 q119 10 q118 57 rfl rfl) _ _ (Tropic.spot_intro q6 q119 5 q115 57 rfl rfl) (Classical.byContradiction q195) q198 (Tropic.Mag.twoMark q6 q4) :); have q278 := (Tropic.Mag.plus _ _ _ _ q277 _
        (@Tropic.Mag.times q6 q119 q4 _ (@Tropic.Mag.weak q6 q119 q4 q21 q15 _ (@Tropic.spot_intro q6 q119 9 q15 57 rfl rfl) q4 _ (Tropic.spot_intro q6 q119 3 q4 57 rfl rfl) (Classical.byContradiction q242) q243
        (Tropic.Mag.twoMark q6 q4)) 2) :); have q279 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q276 2) _ q278 :); have q282 := (fun (q124 : Tropic.Cmp q6 q21 q114 q9) => have q250 := (Tropic.Mag.weak _ _ _ _ _ _
        (Tropic.spot_intro q6 q119 2 q114 57 rfl rfl) _ _ (Tropic.spot_intro q6 q119 0 q9 57 rfl rfl) q124 q249 (Tropic.Mag.twoMark q6 q4) :); have q255 := (Tropic.Mag.plus _ _ _ _ q246 _ (Tropic.Mag.plus _ _ _ _ q250 _ q254) :);
        have q280 := (Tropic.Mag.plus _ _ _ _ q255 _ (Tropic.Mag.plus _ _ _ _ q270 _ q279) :); have q281 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q119 0 q9 57 rfl rfl) _ _
        (Tropic.spot_intro q6 q119 1 q75 57 rfl rfl) q76 q113 _ q280 (@Tropic.checked q6 q119 _ 57 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q281 :) :); have q283 := (Tropic.Step.cmp_link _ q21 _ _
        (Tropic.Step.cost_ub _ _ q282) q249 :); have q284 := (Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q6 q119 3 q4 57 rfl rfl) _ _ (Tropic.spot_intro q6 q119 2 q114 57 rfl rfl) (Tropic.Step.cost_lb q6 q4) q283
        (Tropic.Mag.twoMark q6 q4) :); have q285 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q284 2) _ q254 :); have q286 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q123 _ q122) _ q285 :); have q293 := (fun
        (q287 : ¬Tropic.Cmp q6 q21 q15 q4) => have q288 := (Tropic.X.D.doneNeg _ _ _ _ _ (@Tropic.X.D.plus q6 _ q15 _ _ _ (@Tropic.X.D.negate q6 _ q15 q229 _ (@Tropic.X.D.small q6 _ q15 _ q4 q229 (Tropic.X.NF.atom q6 q4) q287) q234)
        (Tropic.X.D.good _ _ q15 _ _ _ q232 q27) q238) q226 q227 :); have q290 := (Tropic.Step.prod_sign q6 q4 q15 q289 (@Eq.refl (Hy ℝ) q289) false true (Cash.NSARules.nat_nonneg height) q288 :);
        (Tropic.Step.prod_nz q6 q4 q15 q289 rfl q283 q243 (Tropic.Step.sign_zero _ _ q291 q290) :) :); have q294 := (Tropic.Mag.weak q6 q119 q4 q21 q15 (Tropic.Pack.spot (Nat.pow 57 9)) (Tropic.spot_intro q6 q119 9 q15 57 rfl rfl) q4
        (Tropic.Pack.spot (Nat.pow 57 3)) (Tropic.spot_intro q6 q119 3 q4 57 rfl rfl) (Classical.byContradiction q293) q243 (Tropic.Mag.twoMark q6 q4) :); have q295 := (Tropic.Mag.plus _ _ _ _ q277 _ (Tropic.Mag.times _ _ _ _ q294 2) :);
        have q296 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q276 2) _ q295 :); have q297 := (Tropic.Mag.plus _ _ _ _ q286 _ (Tropic.Mag.plus _ _ _ _ q270 _ q296) :); have q299 := (Tropic.Mag.forceOut _ _ _ _ _ _
        (Tropic.spot_intro q6 q119 0 q9 57 rfl rfl) _ _ (Tropic.spot_intro q6 q119 1 q75 57 rfl rfl) q76 q113 _ q297 q298 :); (Tropic.Mag.finish _ _ q299 :)
      exact q0 (Classical.byContradiction q300)); intro b)
  have p : 1+cols^2+1+cols+height+height ≤ 3*height := by (set_option backward.isDefEq.respectTransparency false in
                                                           let q2 := cols ^ 2
                                                           let q3 := 1 + q2 + 1
                                                           let q4 := q3 + cols
                                                           let q5 := q4 + height
                                                           let q6 := q5 + height
                                                           have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                                           let q8 := 3 * height
                                                           have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                           let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                                                           let q11 := Tropic.Step.zero q10
                                                           let q12 := Slack 700000000
                                                           let q13 : (Hy ℝ) := hnatCast base
                                                           let q15 := Tropic.Step.two q10
                                                           let q17 := Tropic.Step.one q10
                                                           have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                           let q19 : (Hy ℝ) := 2 ^ 60
                                                           have q20 := Tropic.Op.aliasEq q10 (hnatCast 2) 2 (@Cash.NSARules.nat_num _ q18)
                                                           have q21 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))
                                                           have q22 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q21 rfl
                                                           let q23 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))
                                                           let q24 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))
                                                           have q25 := Tropic.X.NF.scale q10 q17 2 q23 q24 0 2 1 0 rfl (Tropic.Op.castRow q10 2) (Tropic.X.NF.one q10) q22
                                                           have q26 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q21 rfl
                                                           have q27 := Tropic.X.NF.scale q10 2 (hnatCast 2) q24 q24 0 1 0 0 rfl q20 q25 q26
                                                           have q28 := Tropic.X.D.good q10 true q17 false (hnatCast 2) q24 q27 (trop_hnatCast 2)
                                                           have q29 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
                                                           have q30 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q28 q29) (Tropic.X.NF.one q10)
                                                           have q31 := Tropic.X.D.good _ _ q19 _ q17 _ (Tropic.X.NF.one q10) q30
                                                           have q32 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1152921504606846976, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1152921504606846976, 0, 0⟩) q21 rfl
                                                           have q33 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q21 rfl
                                                           have q34 := Tropic.X.NF.powDouble _ q24 1 _ _ (Tropic.X.NF.powFirst q10 q24) q33
                                                           have q35 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q21 rfl
                                                           have q36 := Tropic.X.NF.powStep q10 q24 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨4, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) (@Cash.Proof.leaf (Hy ℝ)
                                                             (Tropic.X.NF.setup q10) (⟨8, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) q34 q35
                                                           have q37 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q21 rfl
                                                           have q38 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨64, 0, 0⟩) (⟨2, 0, 0⟩) (⟨128, 0, 0⟩) q21 rfl
                                                           have q39 := Tropic.X.NF.powStep q10 q24 6 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨64, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) (@Cash.Proof.leaf (Hy ℝ)
                                                             (Tropic.X.NF.setup q10) (⟨128, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) (Tropic.X.NF.powDouble _ q24 3 _ _ q36 q37) q38
                                                           have q40 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨128, 0, 0⟩) (⟨128, 0, 0⟩) (⟨16384, 0, 0⟩) q21 rfl
                                                           have q41 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨16384, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32768, 0, 0⟩) q21 rfl
                                                           have q42 := Tropic.X.NF.powStep q10 q24 14 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨16384, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) (@Cash.Proof.leaf
                                                             (Hy ℝ) (Tropic.X.NF.setup q10) (⟨32768, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) (Tropic.X.NF.powDouble _ q24 7 _ _ q39 q40) q41
                                                           have q43 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨32768, 0, 0⟩) (⟨32768, 0, 0⟩) (⟨1073741824, 0, 0⟩) q21 rfl
                                                           have q44 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1073741824, 0, 0⟩) (⟨1073741824, 0, 0⟩) (⟨1152921504606846976, 0, 0⟩) q21 rfl
                                                           have q45 := Tropic.X.NF.powDouble _ q24 30 _ _ (Tropic.X.NF.powDouble _ q24 15 _ _ q42 q43) q44
                                                           have q46 := Tropic.X.NF.powEnd q10 2 q19 60 q24 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1152921504606846976, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ)
                                                             (Tropic.X.NF.setup q10))) rfl q25 q45
                                                           have q47 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q31 q32) q46
                                                           have q49 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 1152921504606846976, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1152921504606846976, 0⟩) q21 rfl
                                                           have q50 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)) (⟨0, 1152921504606846976, 0⟩) (⟨1152921504606846976, 0, 0⟩) rfl
                                                           have q54 := fun (q16 : Tropic.Good q10 false false q17) => have q48 := (Tropic.X.D.good _ _ q19 _ q17 _ (Tropic.X.NF.one q10) (Tropic.Step.of_zero _ _ true q16) :);
                                                             have q51 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q48 q49) q46 q50 :); have q52 := (@Iff.mp (Tropic.Good q10 false false q19)
                                                             (Tropic.Good q10 false false 2) (Tropic.Step.pow_zero_link q10 2 q19 59 rfl) (Tropic.Step.sign_zero _ _ q47 q51) :);
                                                             (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q10 2) (Tropic.Step.of_zero _ _ true q52) :)
                                                           let q55 := Q 509999999
                                                           have q58 := fun (q56 : Tropic.Good q10 false false q55) => @Iff.mp (0 < q55) (¬Tropic.Good q10 true true q55) (Tropic.Op.ltNot q10 q11 q55) (@And.left _ _ (@Q_large _))
                                                             (Tropic.Step.of_zero q10 q55 true q56)
                                                           let q59 : (Hy ℝ) := hnatCast cols
                                                           let q60 := q59 ^ 2
                                                           let q61 := q13 ^ 100
                                                           let q62 := Tropic.Op.pow q10 q59 1
                                                           let q63 := q59 ^ 5
                                                           let q64 : (Tropic.Basis q10) := { base := 3031, env := Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q17) fun h => q55) (Tropic.fork q10 2 (fun h =>
                                                                                               Tropic.Step.cost q10 q55) (Tropic.fork q10 3 (fun h => q12) fun h => q59))) (Tropic.fork q10 7 (Tropic.fork q10 5 (fun h => q60)
                                                             (Tropic.fork q10 6 (fun h => q13) fun h => q61)) (Tropic.fork q10 8 (fun h => q62) (Tropic.fork q10 9 (fun h => Tropic.Op.pow q10 q59 3) fun h => q63))) }
                                                           have q65 := Tropic.spot_intro q10 q64 2 (Tropic.Step.cost q10 q55) 3031 rfl rfl
                                                           let q66 := Tropic.Mag.join q10 q15 q55
                                                           have q67 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q10 q66)
                                                           have q68 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q10 q64 1 q55 3031 rfl rfl) _ _ q65 (Tropic.Step.cost_lb q10 q55) q58 q67
                                                           have q69 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 _ _ _ _ (@Tropic.spot_intro q10 _ 2 _ 3031 rfl rfl) (@Tropic.Mag.rightMark q10 _ q15 _
                                                             (@Tropic.Mag.rootMark q10 _))) _ q68
                                                           have q70 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ _ _ (@Tropic.Mag.ofOne q10 _ _ (@Tropic.spot_intro q10 _ 0 q17 3031 rfl rfl))) _ q69
                                                           have q71 := @Iff.mp _ (¬Tropic.Cmp q10 q15 q55 q17) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                           have q72 := Tropic.checked q10 q64 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3031 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3031 0)))) (Tropic.Pack.plus
                                                             (Tropic.Pack.spot (Nat.pow 3031 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3031 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3031 2))
                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3031 1))))))) 3031 rfl rfl
                                                           have q73 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q64 0 q17 3031 rfl rfl) _ _ (Tropic.spot_intro q10 q64 1 q55 3031 rfl rfl) q71 q54 _ q70 q72
                                                           have q74 := @Iff.mp _ (¬Tropic.Cmp q10 q55 q12 q17) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                           have q75 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q10 q64 0 q17 3031 rfl rfl)
                                                           have q76 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q66 _ q75) 300
                                                           have q80 := fun (q78 : Tropic.Good q10 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q10 true true q12) (Tropic.Op.ltNot q10 q11 q12) (@And.left _ _ (@Slack_growth _))
                                                             (Tropic.Step.of_zero q10 q12 true q78)
                                                           have q81 := @Cash.Proof.preB _ (Tropic.X.NF.setup q10) q13 _ _ _ 2 1 q21
                                                           have q82 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q81 rfl
                                                           have q83 := @Cash.Proof.preB _ (Tropic.X.NF.setup q10) q13 _ _ _ 1 1 q21
                                                           have q84 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q83 rfl
                                                           let q85 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))
                                                           let q86 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q85
                                                           have q87 := Tropic.X.NF.powDouble _ q86 1 _ _ (@Tropic.X.NF.powFirst q10 _) q84
                                                           have q88 := Tropic.X.NF.powStep q10 q86 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q13 (nat_lit 2)
                                                             (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q13 (nat_lit 3)
                                                             (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))) q87 q82
                                                           have q89 := @Cash.Proof.preB _ (Tropic.X.NF.setup q10) q13 _ _ _ 3 3 q21
                                                           have q90 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q89 rfl
                                                           have q91 := @Cash.Proof.preB _ (Tropic.X.NF.setup q10) q13 _ _ _ 6 6 q21
                                                           have q92 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q91 rfl
                                                           have q93 := Tropic.X.NF.powDouble _ q86 6 _ _ (Tropic.X.NF.powDouble _ q86 3 _ _ q88 q90) q92
                                                           have q94 := @Cash.Proof.preB _ (Tropic.X.NF.setup q10) q13 _ _ _ 12 12 q21
                                                           have q95 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q94 rfl
                                                           have q96 := @Cash.Proof.preB _ (Tropic.X.NF.setup q10) q13 _ _ _ 24 1 q21
                                                           have q97 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q96 rfl
                                                           let q98 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q13 (nat_lit 24) (@Cash.Proof.eps (Hy ℝ)
                                                             (Tropic.X.NF.setup q10)))
                                                           let q99 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q13 (nat_lit 25) (@Cash.Proof.eps (Hy ℝ)
                                                             (Tropic.X.NF.setup q10)))
                                                           have q100 := Tropic.X.NF.powStep q10 q86 24 q98 q99 (Tropic.X.NF.powDouble _ q86 12 _ _ q93 q95) q97
                                                           have q101 := @Cash.Proof.preB _ (Tropic.X.NF.setup q10) q13 _ _ _ 25 25 q21
                                                           have q102 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q101 rfl
                                                           have q103 := @Cash.Proof.preB _ (Tropic.X.NF.setup q10) q13 _ _ _ 50 50 q21
                                                           have q104 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q103 rfl
                                                           have q105 := Tropic.X.NF.powDouble _ q86 50 _ _ (Tropic.X.NF.powDouble _ q86 25 _ _ q100 q102) q104
                                                           let q106 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q13 (nat_lit 100) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))
                                                           let q107 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q106
                                                           have q108 := Tropic.X.NF.powEnd q10 q13 q61 100 q86 q107 rfl (Tropic.X.NF.atom q10 q13) q105
                                                           have q109 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q106 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                           let q110 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q59 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))
                                                           let q111 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q110
                                                           have q112 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q10) q111
                                                           have q113 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q109 q112
                                                           have q114 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q59 q61) (Tropic.X.NF.atom q10 q59) q108 q113
                                                           have q115 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q10 q59 q61) cols_cast)
                                                           have q117 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q110 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q118 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q110 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                           have q119 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q106)
                                                           have q120 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q118 q119
                                                           have q135 := Tropic.spot_intro q10 q64 9 (Tropic.Op.pow q10 q59 3) 3031 rfl rfl
                                                           have q137 := Tropic.Op.aliasEq _ _ _ (Tropic.Op.powOne q10 q59)
                                                           have q138 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q10) q110
                                                           have q139 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q138 rfl
                                                           have q140 := Tropic.X.NF.scale q10 q59 q62 q111 q111 0 1 0 0 rfl q137 (Tropic.X.NF.atom q10 q59) q139
                                                           let q161 : (Hy ℝ) := hnatCast q2
                                                           have q162 := Tropic.Op.aliasEq q10 q161 q60 (Cash.NSARules.nat_pow cols 2)
                                                           let q163 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q59 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))
                                                           have q164 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q10) q163
                                                           have q165 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q164 rfl
                                                           have q166 := @Cash.Proof.preB _ (Tropic.X.NF.setup q10) q59 _ _ _ 1 1 q21
                                                           have q167 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q166 rfl
                                                           have q168 := Tropic.X.NF.mul _ q59 q59 q60 _ _ _ (Tropic.Op.powTwo q10 q59) (Tropic.X.NF.atom q10 q59) (Tropic.X.NF.atom q10 q59) q167
                                                           let q169 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q163
                                                           have q170 := Tropic.X.NF.scale q10 q60 q161 q169 q169 0 1 0 0 (@Eq.refl Bool true) q162 q168 q165
                                                           have q171 := Tropic.X.D.good q10 true q60 false q161 q169 q170 (trop_hnatCast q2)
                                                           have q172 := Tropic.X.D.good q10 true q62 false q59 q111 (Tropic.X.NF.atom q10 q59) (Cash.NSARules.nat_nonneg cols)
                                                           have q173 := Tropic.Step.prod_sign _ _ _ _ (Tropic.Op.powSplit q10 q59 1 2) _ _ (Tropic.X.D.donePos _ _ _ _ q172 q140) (Tropic.X.D.donePos _ _ _ _ q171 q168)
                                                           have q174 := Tropic.Step.prod_sign _ _ _ _ (Tropic.Op.powSplit q10 q59 2 3) _ false (Tropic.X.D.donePos _ _ _ _ q171 q168) q173
                                                           have q183 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q21 rfl
                                                           have q192 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 2, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))
                                                             (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q110)
                                                           let q194 : (Hy ℝ) := hnatCast (1 + q2)
                                                           let q195 : (Hy ℝ) := hnatCast 1
                                                           let q196 := q195 + q161
                                                           have q197 := Tropic.Op.aliasEq q10 q194 q196 (Cash.NSARules.nat_add 1 q2)
                                                           have q198 := Tropic.Op.aliasEq q10 q195 q17 Cash.NSARules.nat_one
                                                           have q199 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
                                                           have q200 := Tropic.X.NF.scale q10 q17 q195 q23 q23 0 1 0 0 rfl q198 (Tropic.X.NF.one q10) q199
                                                           have q201 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) q23 q169
                                                           let q202 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q23 q169
                                                           have q203 := Tropic.X.NF.add q10 q195 q161 q196 q23 q169 q202 rfl q200 q170 q201
                                                           have q204 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q199 q165 q201
                                                           have q205 := Tropic.X.NF.scale q10 q196 q194 q202 q202 0 1 0 0 (@Eq.refl Bool true) q197 q203 q204
                                                           let q206 := q194 + q195
                                                           have q207 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                           have q208 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) q24 q169
                                                           have q209 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q207 q208
                                                           let q210 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q24 q169
                                                           have q211 := Tropic.X.NF.add q10 q194 q195 q206 q202 q23 q210 (@Eq.refl (Hy ℝ) q206) q205 q200 q209
                                                           have q212 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q26 q165 q208
                                                           let q213 : (Hy ℝ) := hnatCast q3
                                                           have q214 := Tropic.X.NF.scale q10 q206 q213 q210 q210 0 1 0 0 rfl (@Tropic.Op.aliasEq q10 _ _ (@Cash.NSARules.nat_add _ _)) q211 q212
                                                           have q215 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) q210 q111
                                                           let q216 := q213 + q59
                                                           let q217 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q210 q111
                                                           have q218 := Tropic.X.NF.add q10 q213 q59 q216 q210 q111 q217 rfl q214 (Tropic.X.NF.atom q10 q59) q215
                                                           have q219 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q212 q139 q215
                                                           let q220 : (Hy ℝ) := hnatCast q4
                                                           have q221 := Tropic.X.NF.scale q10 q216 q220 q217 q217 0 1 0 0 rfl (@Tropic.Op.aliasEq q10 _ _ (@Cash.NSARules.nat_add q3 _)) q218 q219
                                                           let q222 : (Hy ℝ) := hnatCast height
                                                           let q223 := q220 + q222
                                                           let q224 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q222 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))
                                                           let q225 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q224
                                                           have q226 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q10) q169 q225
                                                           let q227 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q225 q169
                                                           have q228 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) q24 q227
                                                           have q229 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q226 q228
                                                           let q230 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q24 q227
                                                           have q231 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) q230 q111
                                                           have q232 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q229 q231
                                                           let q233 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q230 q111
                                                           have q234 := Tropic.X.NF.add q10 q220 q222 q223 q217 q225 q233 (@Eq.refl (Hy ℝ) q223) q221 (Tropic.X.NF.atom q10 q222) q232
                                                           have q235 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q10) q224
                                                           have q236 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q235 rfl
                                                           have q237 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) q225 q169
                                                           have q238 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q236 q165 q237
                                                           have q239 := @Cash.Proof.mulR (Hy ℝ) (Tropic.X.NF.setup q10) q24 q227 q23 q24 q227 q230 q26 q238 q228
                                                           have q240 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q239 q139 q231
                                                           let q241 : (Hy ℝ) := hnatCast q5
                                                           have q242 := Tropic.X.NF.scale q10 q223 q241 q233 q233 0 1 0 0 rfl (@Tropic.Op.aliasEq q10 _ _ (@Cash.NSARules.nat_add q4 _)) q234 q240
                                                           have q243 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q224 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                           let q244 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨2, 0, 0⟩) q224
                                                           have q245 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) q244 q169
                                                           have q246 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q243 q245
                                                           let q247 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q244 q169
                                                           have q248 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) q24 q247
                                                           have q249 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q246 q248
                                                           let q250 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q24 q247
                                                           have q251 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) q250 q111
                                                           have q252 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q249 q251
                                                           let q253 := q241 + q222
                                                           let q254 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q250 q111
                                                           have q255 := Tropic.X.NF.add q10 q241 q222 q253 q233 q225 q254 rfl q242 (Tropic.X.NF.atom q10 q222) q252
                                                           have q256 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q235 rfl
                                                           have q257 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q256 q165 q245
                                                           have q258 := @Cash.Proof.mulR (Hy ℝ) (Tropic.X.NF.setup q10) q24 q247 q23 q24 q247 q250 q26 q257 q248
                                                           have q259 := @Cash.Proof.mulR (Hy ℝ) (Tropic.X.NF.setup q10) q250 q111 q23 q250 q111 q254 q258 q139 q251
                                                           let q260 : (Hy ℝ) := hnatCast q6
                                                           have q261 := Tropic.X.NF.scale q10 q253 q260 q254 q254 0 1 0 0 rfl (@Tropic.Op.aliasEq q10 _ _ (@Cash.NSARules.nat_add q5 _)) q255 q259
                                                           let q262 : (Hy ℝ) := hnatCast 3
                                                           have q263 := Tropic.Op.aliasEq q10 q262 3 (@Cash.NSARules.nat_num _ q7)
                                                           have q264 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) q21 rfl
                                                           let q265 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨3, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))
                                                           have q266 := Tropic.X.NF.scale q10 q17 3 q23 q265 0 3 2 0 rfl (Tropic.Op.castRow q10 3) (Tropic.X.NF.one q10) q264
                                                           have q267 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) q21 rfl
                                                           have q268 := Tropic.X.NF.scale q10 3 q262 q265 q265 0 1 0 0 rfl q263 q266 q267
                                                           have q269 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) q235 rfl
                                                           let q270 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨3, 0, 0⟩) q224
                                                           have q271 := Tropic.X.NF.mul q10 q262 q222 (q262 * q222) q265 q225 q270 rfl q268 (Tropic.X.NF.atom q10 q222) q269
                                                           have q272 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) q235 rfl
                                                           have q273 := Tropic.X.NF.scale q10 (q262 * q222) (hnatCast q8) q270 q270 0 1 0 0 rfl (@Tropic.Op.aliasEq q10 _ _ (@Cash.NSARules.nat_mul _ _)) q271 q272
                                                           have q274 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q224 (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                           have q275 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q274 q245
                                                           have q276 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q275 q248
                                                           have q277 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q276 q251
                                                           have q278 := Tropic.X.NF.sub _ _ _ _ _ _ _ (@Tropic.Op.subRow q10 _ _) q261 q273 q277
                                                           have q283 := @Cash.Proof.preB _ (Tropic.X.NF.setup q10) q59 _ _ _ 2 3 q21
                                                           have q284 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q283 rfl
                                                           have q285 := @Cash.Proof.preB _ (Tropic.X.NF.setup q10) q59 _ _ _ 1 2 q21
                                                           have q286 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q285 rfl
                                                           have q287 := Tropic.X.NF.mul _ _ _ _ _ _ _ (Tropic.Op.powSplit q10 q59 1 2) q140 q168 q286
                                                           have q288 := Tropic.X.NF.mul _ _ _ _ _ _ _ (Tropic.Op.powSplit q10 q59 2 3) q168 q287 q284
                                                           have q289 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q59 (nat_lit 5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))
                                                             (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                           have q290 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q10) q225
                                                           have q291 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q289 q290
                                                           have q292 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q222 q63) (Tropic.X.NF.atom q10 q222) q288 q291
                                                           have q293 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q10 q222 q63) height_cast)
                                                           have q294 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q224 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                           have q295 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q10) q169
                                                           have q296 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q294 q295
                                                           have q297 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q296 q208
                                                           let q298 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q59 (nat_lit 5) (@Cash.Proof.eps (Hy ℝ)
                                                             (Tropic.X.NF.setup q10)))
                                                           have q299 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q10) q111 q298
                                                           let q300 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q298 q111
                                                           have q301 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) q210 q300
                                                           have q302 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q297 q299 q301
                                                           have q305 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q163 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q306 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) q24 q300
                                                           have q307 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q163 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                           have q308 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q10) q24
                                                           have q309 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q307 q308
                                                           have q310 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q309 q306
                                                           have q312 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                           have q313 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q10) q298
                                                           have q314 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q10) q298
                                                           have q315 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q10) q298 q111 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q110) (@Cash.Proof.z (Hy ℝ)
                                                             (Tropic.X.NF.setup q10)) q298 q118 q314
                                                           have q316 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q312 q315 q313
                                                           have q328 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q329 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))
                                                             (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                           have q330 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q10) q86
                                                           have q331 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q329 q330
                                                           have q332 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q13 q12) (Tropic.X.NF.atom q10 q13) (Tropic.X.NF.atom q10 q12) q331
                                                           have q333 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q10 q13 q12) base_cast)
                                                           have q334 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q85 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                           have q335 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q12
                                                             (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))))
                                                           have q336 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q334 q335
                                                           have q340 := fun (q1 : ¬q6 ≤ q8) => have q281 := (fun (q279 : ¬Tropic.Good q10 true false (Tropic.Op.sub q10 q260 (hnatCast q8))) => q1 (@Iff.mpr _ _
                                                             (@Tropic.X.Map.weak q10 _ _ q6 q8) (@Tropic.Step.sign_cover q10 _ q279)) :); have q282 := (Tropic.X.D.good _ _ q63 _ _ _ q278 (Classical.byContradiction q281) :);
                                                             have q303 := (Tropic.X.D.plus _ _ _ _ _ _ q282 (Tropic.X.D.good _ _ q63 _ _ _ q292 q293) q302 :); have q326 := (fun (q14 : Tropic.Cmp q10 q15 q12 q13) => have q124 := (fun
                                                             (q77 : ¬Tropic.Cmp q10 q15 q61 q59) => have q116 := (Tropic.X.D.small q10 true q61 true q59 q111 (Tropic.X.NF.atom q10 q59) q77 :); have q121 := (Tropic.X.D.plus _ _ _ _ _ _
                                                             (Tropic.X.D.negate _ _ _ _ _ q116 q117) (Tropic.X.D.good _ _ q61 _ _ _ q114 q115) q120 :); have q122 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even q10 q13 q61 50 rfl)
                                                             (Tropic.X.D.doneNeg _ _ _ _ _ q121 q108 q109) :); have q123 := (@Iff.mp (Tropic.Good q10 false false q61) (Tropic.Good q10 false false q13)
                                                             (Tropic.Step.pow_zero_link q10 q13 q61 99 rfl) q122 :); (Tropic.Step.cmp_link _ _ _ _ q14 q80 q123 :) :); have q127 := (fun (q125 : Tropic.Good q10 false false q61) =>
                                                             Tropic.Step.cmp_link _ _ _ _ q14 q80 (@Iff.mp _ _ (Tropic.Step.pow_zero_link q10 q13 q61 99 rfl) q125) :); have q128 := (Tropic.Step.cmp_link _ _ _ _
                                                             (Classical.byContradiction q124) q127 :); have q129 := (Tropic.Step.prod_nz q10 q59 q59 q60 (Tropic.Op.powTwo q10 q59) q128 q128 :); have q130 := (Tropic.Mag.ofMul q10 q64 q59
                                                             (Tropic.Pack.spot (Nat.pow 3031 4)) (Tropic.spot_intro q10 q64 4 q59 3031 rfl rfl) q59 (Tropic.Pack.spot (Nat.pow 3031 4)) (Tropic.spot_intro q10 q64 4 q59 3031 rfl rfl) q60
                                                             (Tropic.Pack.spot (Nat.pow 3031 5)) (Tropic.spot_intro q10 q64 5 q60 3031 rfl rfl) (Tropic.Op.powTwo q10 q59) q129 :); have q131 := (Tropic.Mag.ofUnit _ _ q66 _
                                                             (Tropic.Mag.negUnit _ _ _ q130) :); have q132 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q10 q64 6 q13 3031 rfl rfl) _ _ (Tropic.spot_intro q10 q64 7 q61 3031 rfl rfl) _
                                                             (@Eq.refl (Hy ℝ) q61) (Tropic.Step.cmp_link _ _ _ _ q14 q80) :); have q133 := (Tropic.Mag.negUnit q10 q64 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                             (Nat.pow 3031 6)) 100) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3031 7)))) q132 :); have q134 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q66 _ q133) 3 :);
                                                             have q145 := (fun (q136 : Tropic.Good q10 false false q62) => have q141 := (Tropic.X.D.good _ _ q59 _ _ _ q140 (Tropic.Step.of_zero _ _ true q136) :);
                                                             have q142 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q141 q117) (Tropic.X.NF.atom q10 q59) q118 :); have q143 := (Tropic.Step.sign_zero q10 q59
                                                             (Cash.NSARules.nat_nonneg cols) q142 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q124) q127 q143 :) :); have q146 := (Tropic.Step.prod_nz _ _ _ _
                                                             (Tropic.Op.powSplit q10 q59 1 2) q145 q129 :); have q147 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q64 8 q62 3031 rfl rfl) _ _
                                                             (Tropic.spot_intro q10 q64 5 q60 3031 rfl rfl) _ _ q135 (Tropic.Op.powSplit q10 q59 1 2) q146 :); have q148 := (Tropic.Mag.ofUnit _ _ q66 _ (Tropic.Mag.negUnit _ _ _ q147) :);
                                                             have q149 := (Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.powSplit q10 q59 2 3) q129 q146 :); have q150 := (Tropic.Mag.ofMul _ _ _ _
                                                             (Tropic.spot_intro q10 q64 5 q60 3031 rfl rfl) _ _ q135 _ _ (Tropic.spot_intro q10 q64 10 q63 3031 rfl rfl) (Tropic.Op.powSplit q10 q59 2 3) q149 :);
                                                             have q151 := (Tropic.Mag.ofUnit _ _ q66 _ (Tropic.Mag.negUnit _ _ _ q150) :); have q152 := (Tropic.Mag.plus _ _ _ _ q134 _ (Tropic.Mag.plus _ _ _ _ q148 _ q151) :);
                                                             have q153 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q76 _ q131) _ q152 :); have q157 := (fun (q154 : ¬Tropic.Cmp q10 q15 q59 q62) =>
                                                             have q155 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q140 q154) (Tropic.X.NF.atom q10 q59) :); (Tropic.Step.cmp_link _ _ _ _
                                                             (Classical.byContradiction q124) q127 q155 :) :); have q158 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q64 4 q59 3031 rfl rfl) _ _
                                                             (Tropic.spot_intro q10 q64 8 q62 3031 rfl rfl) (Classical.byContradiction q157) q128 q67 :); have q159 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q10 q64 q66 _
                                                             (@Tropic.Mag.strong q10 q64 q66 q55 q17 _ (Tropic.spot_intro q10 q64 0 q17 3031 rfl rfl) q12 _ (Tropic.spot_intro q10 q64 3 q12 3031 rfl rfl) q74 q54) 299) _ q158 :);
                                                             have q181 := (fun (q175 : Tropic.Cmp q10 q15 q63 q17) => have q176 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q10 q64 q66 _ (@Tropic.Mag.weak q10 q64 q66 q15 q12 _
                                                             (Tropic.spot_intro q10 q64 3 q12 3031 rfl rfl) q13 _ (Tropic.spot_intro q10 q64 6 q13 3031 rfl rfl) q14 q80 q67) 500) _ (@Tropic.Mag.plus q10 q64 q66 _
                                                             (@Tropic.Mag.times q10 q64 q66 _ (@Tropic.Mag.weak q10 q64 q66 q15 q61 _ (Tropic.spot_intro q10 q64 7 q61 3031 rfl rfl) q59 _ (Tropic.spot_intro q10 q64 4 q59 3031 rfl rfl)
                                                             (Classical.byContradiction q124) q127 q67) 5) _ (@Tropic.Mag.weak q10 q64 q66 q15 q63 _ (Tropic.spot_intro q10 q64 10 q63 3031 rfl rfl) q17 _
                                                             (Tropic.spot_intro q10 q64 0 q17 3031 rfl rfl) q175 q149 q67)) :); have q177 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q64 q66 _ (@Tropic.Mag.times q10 q64 q66 _
                                                             (@Tropic.Mag.strong q10 q64 q66 q55 q17 _ (Tropic.spot_intro q10 q64 0 q17 3031 rfl rfl) q12 _ (Tropic.spot_intro q10 q64 3 q12 3031 rfl rfl) q74 q54) 499) _ q158) _ q176 :);
                                                             have q178 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q64 q66 _ (@Tropic.Mag.plus q10 q64 q66 _ (@Tropic.Mag.times q10 q64 q66 _ (Tropic.Mag.ofUnit _ _ q66 _ q75) 499) _
                                                             (@Tropic.Mag.times q10 q64 q66 _ q131 2)) _ (@Tropic.Mag.plus q10 q64 q66 _ (@Tropic.Mag.times q10 q64 q66 _ (Tropic.Mag.ofUnit _ _ q66 _ q133) 5) _
                                                             (Tropic.Mag.plus _ _ _ _ q148 _ q151))) _ q177 :); have q179 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q64 0 q17 3031 rfl rfl) _ _
                                                             (Tropic.spot_intro q10 q64 3 q12 3031 rfl rfl) q74 q54 _ q178 (@Tropic.checked q10 q64 _ 3031 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
                                                             (Tropic.Mag.joinOut _ _ _ _ q73 q179) :) :); have q182 := (Tropic.X.D.small _ true _ true q17 _ (Tropic.X.NF.one q10) q181 :); have q190 := (fun
                                                             (q184 : Tropic.Cmp q10 q15 q63 q59) => have q185 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q10 q64 q66 _ (@Tropic.Mag.weak q10 q64 q66 q15 q12 _
                                                             (Tropic.spot_intro q10 q64 3 q12 3031 rfl rfl) q13 _ (Tropic.spot_intro q10 q64 6 q13 3031 rfl rfl) q14 q80 q67) 400) _ (@Tropic.Mag.plus q10 q64 q66 _
                                                             (@Tropic.Mag.times q10 q64 q66 _ (@Tropic.Mag.weak q10 q64 q66 q15 q61 _ (Tropic.spot_intro q10 q64 7 q61 3031 rfl rfl) q59 _ (Tropic.spot_intro q10 q64 4 q59 3031 rfl rfl)
                                                             (Classical.byContradiction q124) q127 q67) 4) _ (@Tropic.Mag.weak q10 q64 q66 q15 q63 _ (Tropic.spot_intro q10 q64 10 q63 3031 rfl rfl) q59 _
                                                             (Tropic.spot_intro q10 q64 4 q59 3031 rfl rfl) q184 q149 q67)) :); have q186 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q64 q66 _ (@Tropic.Mag.times q10 q64 q66 _
                                                             (@Tropic.Mag.strong q10 q64 q66 q55 q17 _ (Tropic.spot_intro q10 q64 0 q17 3031 rfl rfl) q12 _ (Tropic.spot_intro q10 q64 3 q12 3031 rfl rfl) q74 q54) 399) _ q158) _ q185 :);
                                                             have q187 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q64 q66 _ (@Tropic.Mag.plus q10 q64 q66 _ (@Tropic.Mag.times q10 q64 q66 _ (Tropic.Mag.ofUnit _ _ q66 _ q75) 400) _
                                                             (@Tropic.Mag.times q10 q64 q66 _ q131 2)) _ (@Tropic.Mag.plus q10 q64 q66 _ (@Tropic.Mag.times q10 q64 q66 _ (Tropic.Mag.ofUnit _ _ q66 _ q133) 4) _
                                                             (Tropic.Mag.plus _ _ _ _ q148 _ q151))) _ q186 :); have q188 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q64 0 q17 3031 rfl rfl) _ _
                                                             (Tropic.spot_intro q10 q64 3 q12 3031 rfl rfl) q74 q54 _ q187 (@Tropic.checked q10 q64 _ 3031 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
                                                             (Tropic.Mag.joinOut _ _ _ _ q73 q188) :) :); have q191 := (Tropic.X.D.small q10 true q63 true q59 q111 (Tropic.X.NF.atom q10 q59) q190 :);
                                                             have q193 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q182 q183) (Tropic.X.D.negate _ _ _ _ _ q191 q117) q192 :); have q319 := (fun
                                                             (q160 : ¬Tropic.Cmp q10 q15 q63 q60) => have q304 := (Tropic.X.D.small q10 true q63 true q60 q169 q168 q160 :); have q311 := (Tropic.X.D.plus _ _ _ _ _ _
                                                             (Tropic.X.D.negate _ _ _ _ _ q304 q305) q303 q310 :); have q317 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q193 q311 q316) q288 q289 :);
                                                             (Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.powSplit q10 q59 2 3) q129 q146 (Tropic.Step.sign_zero _ _ q174 q317) :) :); have q320 := (Tropic.Mag.weak _ _ _ _ _ _
                                                             (Tropic.spot_intro q10 q64 10 q63 3031 rfl rfl) _ _ (Tropic.spot_intro q10 q64 5 q60 3031 rfl rfl) (Classical.byContradiction q319) q149 q67 :);
                                                             have q321 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q10 q64 q66 _ (@Tropic.Mag.weak q10 q64 q66 q15 q61 _ (Tropic.spot_intro q10 q64 7 q61 3031 rfl rfl) q59 _
                                                             (Tropic.spot_intro q10 q64 4 q59 3031 rfl rfl) (Classical.byContradiction q124) q127 q67) 3) _ q320 :); have q322 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q10 q64 q66 _
                                                             (@Tropic.Mag.weak q10 q64 q66 q15 q12 _ (Tropic.spot_intro q10 q64 3 q12 3031 rfl rfl) q13 _ (Tropic.spot_intro q10 q64 6 q13 3031 rfl rfl) q14 q80 q67) 300) _ q321 :);
                                                             have q323 := (Tropic.Mag.plus _ _ _ _ q153 _ (Tropic.Mag.plus _ _ _ _ q159 _ q322) :); have q324 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                             (Tropic.spot_intro q10 q64 0 q17 3031 rfl rfl) _ _ (Tropic.spot_intro q10 q64 3 q12 3031 rfl rfl) q74 q54 _ q323 (@Tropic.checked q10 q64 _ 3031 rfl (@Eq.refl Bool true)) :);
                                                             (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q73 q324) :) :); have q327 := (Tropic.X.D.small q10 true q12 true q13 q86 (Tropic.X.NF.atom q10 q13) q326 :);
                                                             have q337 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q327 q328) (Tropic.X.D.good _ _ q12 _ _ _ q332 q333) q336 :);
                                                             have q338 := (Tropic.X.D.doneNeg _ _ _ _ _ q337 (Tropic.X.NF.atom q10 q12) q329 :);
                                                             (@Iff.mp (0 < q12) (¬Tropic.Good q10 true true q12) (Tropic.Op.ltNot q10 q11 q12) (@And.left _ _ (@Slack_growth _)) q338 :)
                                                           exact Classical.byContradiction q340)
  unfold Gen SumSeed Col Piece Packet Depth Bit
  generalize cols = k at *
  (suffices q0 : ∀ (capture : ℕ), ∀ (x5 : ℕ), (capture ≤ Nat.cast (nat_lit 2) ^ x5) → ∀ (x7 : ℕ), (@LE.le ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ (@OfNat.ofNat ℕ
     (nat_lit 1) One.toOfNat1) (x7 ^ 2)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) x7) x5) x5) (Nat.cast (nat_lit 3) * x5)) → Nat.card (Bool × (Fin x7 ≃ Fin x7) × Bool × Fin x7 × Fin capture × (Fin x5 → Bool)) ≤ Nat.cast
     (nat_lit 2) ^ (Nat.cast (nat_lit 3) * x5) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q15 := 1 + k ^ 2
      let q16 := q15 + 1
      let q17 := q16 + k
      let q18 := q17 + height
      have q37 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
      let q39 := 3 * height
      let q44 := ProdObj (HFin chunks) (Arr (HFin height) (fixed Bool))
      let q45 := ProdObj (HFin k) q44
      let q46 := ProdObj (fixed Bool) q45
      let q47 := ProdObj (HPerm (HFin k)) q46
      let q48 := ProdObj (fixed Bool) q47
      let q49 := GermKit.U.standard Type
      have q93 := fun (q1 : ShelfModel.Stage) => have q91 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 chunks q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q89 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 height q4) => have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 height) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q4
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q5) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 ^ height) _ (fun i =>
        Nat.cast 2 ^ q4 i) q6 q8 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q9 :); have q88 := (fun (q11 : Reidx q1) (q12 : ∀ (i : ShelfModel.Sample), q2 (q11.run i) ≤ Nat.cast 2 ^ q4 (q11.run i)) =>
        have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q11.stage) (@Transfer.tr_std q11.stage ℕ 1) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℕ instMulNat 3 height) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q11.stage) (@Transfer.tr_std _ ℕ _))
        (Rep.reidx q5 q11)) :); have q86 := (fun (q13 : ShelfModel.Sample → ℕ) (q14 : Rep q11.stage k q13) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q13 (@Transfer.Prog.models_empty q11.stage) q14 :);
        have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 2 k) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (k ^ 2) _ (fun i => q13 i ^ 2) q19 q21 :);
        have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat 1 (k ^ 2)) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q15 _ (fun i => 1 + q13 i ^ 2)
        (@Transfer.Prog.models_empty q11.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q24 (@Transfer.tr_std q11.stage ℕ 1) :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℕ instAddNat q15 1) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ (fun i => 1 + q13 i ^ 2 + 1) (@Transfer.Prog.models_empty q11.stage) q26 :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q13 q27 q14 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q16 k) _ q28 :); have q30 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q17 _ (fun i => 1 + q13 i ^ 2 + 1 + q13 i) (@Transfer.Prog.models_empty q11.stage) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ (fun i => q4 (q11.run i)) q30
        (Rep.reidx q5 q11) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q17 height) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q18 _ (fun i =>
        1 + q13 i ^ 2 + 1 + q13 i + q4 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ (fun i => q4 (q11.run i)) q33 (Rep.reidx q5 q11) :);
        have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q18 height) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q18 + height) _ (fun i => 1 + q13 i ^ 2 + 1 + q13 i + q4
        (q11.run i) + q4 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) q35 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q39 _ (fun i => Nat.cast 3 * q4 (q11.run i)) q36 q38 :);
        have q41 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q40 :); have q85 := (fun (q42 : Reidx q11.stage) (q43 : ∀ (i : ShelfModel.Sample), 1 + q13 (q42.run i) ^ 2 + 1 + q13 (q42.run i) + q4 (q11.run (q42.run i)) + q4
        (q11.run (q42.run i)) ≤ Nat.cast 3 * q4 (q11.run (q42.run i))) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q49 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q42.stage)
        (@Transfer.tr_std q42.stage Type Bool) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q13 (q42.run i)) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx q14 q42) :);
        have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q49 _ (HFin k) _ (fun i => Fin (q13 (q42.run i))) (@Transfer.Prog.models_empty q42.stage) q52 :);
        have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q49 _ (HFin k) _ (fun i => Fin (q13 (q42.run i))) q53 q52 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q54 :);
        have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q49 _ (HPerm (HFin k)) _ (fun i => Fin (q13 (q42.run i)) ≃ Fin (q13 (q42.run i))) (@Transfer.Prog.models_empty q42.stage) q55 :); have q57 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ chunks _ (fun i => q2 (q11.run (q42.run i))) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx q3 q11) q42) :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q57 :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q49 _ (HFin chunks) _ (fun i => Fin (q2 (q11.run (q42.run i)))) (@Transfer.Prog.models_empty q42.stage) q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q49 _
        (HFin height) _ (fun i => Fin (q4 (q11.run (q42.run i)))) (@Transfer.Prog.models_empty q42.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q42.stage)
        (@Rep.reidx _ _ _ _ _ (Rep.reidx q5 q11) q42))) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q49 _ (fixed Bool) _ (fun i => Bool) q60 (@Transfer.tr_std q42.stage Type Bool) :);
        have q62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q49 _ (Arr (HFin height) (fixed Bool)) _ (fun i => Fin (q4 (q11.run
        (q42.run i))) → Bool) q59 q62 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q49 _ q44 _ (fun i => Fin (q2 (q11.run (q42.run i))) × (Fin (q4
        (q11.run (q42.run i))) → Bool)) q53 q64 :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q49 _ q45 _ (fun i => Fin (q13 (q42.run i)) × Fin (q2
        (q11.run (q42.run i))) × (Fin (q4 (q11.run (q42.run i))) → Bool)) q50 q66 :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q49 _ q46 _
        (fun i => Bool × Fin (q13 (q42.run i)) × Fin (q2 (q11.run (q42.run i))) × (Fin (q4 (q11.run (q42.run i))) → Bool)) q56 q68 :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q69 :);
        have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q49 _ q47 _ (fun i => (Fin (q13 (q42.run i)) ≃ Fin (q13 (q42.run i))) × Bool × Fin (q13 (q42.run i)) × Fin (q2 (q11.run (q42.run i))) × (Fin (q4 (q11.run
        (q42.run i))) → Bool)) q50 q70 :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q49 _ q48 _ (fun i => Bool × (Fin (q13 (q42.run i)) ≃ Fin (q13
        (q42.run i))) × Bool × Fin (q13 (q42.run i)) × Fin (q2 (q11.run (q42.run i))) × (Fin (q4 (q11.run (q42.run i))) → Bool)) (@Transfer.Prog.models_empty q42.stage) q72 :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _
        (hcard._proof_1 q48) _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard q48) _ (fun i => Nat.card (Bool × (Fin (q13 (q42.run i)) ≃ Fin (q13 (q42.run i))) × Bool × Fin (q13 (q42.run i)) × Fin (q2
        (q11.run (q42.run i))) × (Fin (q4 (q11.run (q42.run i))) → Bool))) (@Transfer.Prog.models_empty q42.stage) q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2)
        (@Transfer.Prog.models_empty q42.stage) (@Transfer.tr_std q42.stage ℕ (Nat.cast 2)) :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 3 height) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q42.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx _ _ _ _ _ (Rep.reidx q5 q11) q42)) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q39 _ (fun i => Nat.cast 3 * q4 (q11.run (q42.run i))) q76 q77 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q39) _ q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (2 ^ q39) _ (fun i => Nat.cast 2 ^ (Nat.cast 3 * q4 (q11.run (q42.run i)))) q75 q79 :); have q81 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q80 :); have q83 := (fun (q82 : ShelfModel.Sample) => q0 _ _
        (q12 (q42.run q82)) _ (q43 q82) :); (Transfer.doneBase q42.stage _ (Transfer.finish _ _ q81 q83) :) :); (Transfer.dischargeProof _ _ _ p _ q41 q85 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q11.stage Type ℕ) q86 :) :); (Transfer.dischargeProof _ _ _ b _ q10 q88 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q89 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q91 :)
      exact Transfer.doneClose _ _ q93); clear b k p; intro capture capture b k p)
  norm_num at *
  apply le_trans _ (Nat.pow_le_pow_right (by decide) p)
  simp [pow_add,mul_assoc]
  gcongr
  · simpa using pen (Fin k)
  · exact Nat.lt_two_pow_self.le

theorem route_size : hcard (Route steps Gen) ≤ 2 ^ ((3*height+1)*steps) := by
  have b := gen_size
  have f : HFinite Gen := inferInstance
  unfold Route Toss Draw Bit
  (suffices q0 : ∀ (capture : ℕ), ∀ (x4 : ℕ), ∀ (x5 : ℕ), (Nat.card (Bool × (Fin capture ≃ Fin capture) × Bool × Fin capture × Fin x4 × (Fin x5 → Bool)) ≤ Nat.cast (nat_lit 2) ^ (Nat.cast (nat_lit 3) * x5)) → (Finite
     (Bool × (Fin capture ≃ Fin capture) × Bool × Fin capture × Fin x4 × (Fin x5 → Bool))) → ∀ (x8 : ℕ), @LE.le ℕ _ (Nat.card ((Fin x8 → Bool × (Fin capture ≃ Fin capture) × Bool × Fin capture × Fin x4 × (Fin x5 → Bool)) × (Fin x8 → Bool)))
     (@HPow.hPow ℕ ℕ ℕ _ (Nat.cast (nat_lit 2)) (@HMul.hMul ℕ ℕ ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ (Nat.cast (nat_lit 3) * x5) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) x8)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q8 := GermKit.U.standard Type
      let q26 := ProdObj Piece (Packet Depth)
      let q29 := ProdObj Col q26
      let q32 := SumSeed Col q26
      let q35 := ProdObj (HPerm Col) q32
      have q41 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q42 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
      let q43 := 3 * height
      let q77 := HFin steps
      let q78 := ProdObj (Arr q77 Gen) (Arr q77 (fixed Bool))
      let q115 := q43 + 1
      let q116 := q115 * steps
      have q144 := fun (q1 : ShelfModel.Stage) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q142 := (fun (q2 : ShelfModel.Sample → ℕ)
        (q3 : Rep q1 cols q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :);
        have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Col _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Col _ (fun i => Fin (q2 i)) q12 q11 :);
        have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (HPerm Col) _ (fun i => Fin (q2 i) ≃ Fin (q2 i)) (@Transfer.Prog.models_empty q1) q14 :);
        have q140 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 chunks q4) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ q4 (@Transfer.Prog.models_empty q1) q5 :);
        have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Piece _ (fun i => Fin (q4 i)) (@Transfer.Prog.models_empty q1) q17 :); have q138 := (fun
        (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 height q6) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Depth _ (fun i => Fin (q6 i)) (@Transfer.Prog.models_empty q1) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i =>
        Bool) q21 (@Transfer.tr_std q1 Type Bool) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Packet Depth) _ (fun i => Fin
        (q6 i) → Bool) q18 q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q26 _ (fun i => Fin (q4 i) × (Fin (q6 i) → Bool)) q12 q25 :);
        have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q29 _ (fun i => Fin (q2 i) × Fin (q4 i) × (Fin (q6 i) → Bool)) q9 q28 :);
        have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q30 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q32 _ (fun i => Bool × Fin (q2 i) × Fin (q4 i) × (Fin (q6 i) → Bool)) q15 q31 :);
        have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q33 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q35 _ (fun i => (Fin (q2 i) ≃ Fin (q2 i)) × Bool × Fin (q2 i) × Fin (q4 i) × (Fin
        (q6 i) → Bool)) q9 q34 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Gen _ (fun i => Bool × (Fin (q2 i) ≃ Fin (q2 i)) × Bool × Fin
        (q2 i) × Fin (q4 i) × (Fin (q6 i) → Bool)) (@Transfer.Prog.models_empty q1) q37 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 Gen) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        (hcard Gen) _ (fun i => Nat.card (Bool × (Fin (q2 i) ≃ Fin (q2 i)) × Bool × Fin (q2 i) × Fin (q4 i) × (Fin (q6 i) → Bool))) (@Transfer.Prog.models_empty q1) q39 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℕ instMulNat 3 height) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q6 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q7) :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q43 _ (fun i => Nat.cast 3 * q6 i) q44 q45 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q43) _ q46 :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 ^ q43) _ (fun i => Nat.cast 2 ^ (Nat.cast 3 * q6 i)) q40 q47 :); have q49 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q48 :); have q137 := (fun
        (q50 : Reidx q1) (q51 : ∀ (i : ShelfModel.Sample), Nat.card (Bool × (Fin (q2 (q50.run i)) ≃ Fin (q2 (q50.run i))) × Bool × Fin (q2 (q50.run i)) × Fin (q4 (q50.run i)) × (Fin (q6 (q50.run i)) → Bool)) ≤ Nat.cast 2 ^ (Nat.cast 3 * q6
        (q50.run i))) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q50.stage) (@Transfer.tr_std q50.stage Type Bool) :); have q53 := (Transfer.Prog.models_push _
        (fun ρ => Type) q8 _ Col _ (fun i => Fin (q2 (q50.run i))) (@Transfer.Prog.models_empty q50.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q50.stage)
        (@Rep.reidx q1 _ _ _ q2 q3 q50))) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Col _ (fun i => Fin (q2 (q50.run i))) q53 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q50.stage) (@Rep.reidx q1 _ _ _ q2 q3 q50))) :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q8 _ (HPerm Col) _ (fun i => Fin (q2 (q50.run i)) ≃ Fin (q2 (q50.run i))) (@Transfer.Prog.models_empty q50.stage) q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Piece _ (fun i => Fin (q4 (q50.run i)))
        (@Transfer.Prog.models_empty q50.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q50.stage) (@Rep.reidx q1 _ _ _ q4 q5 q50))) :);
        have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Depth _ (fun i => Fin (q6 (q50.run i))) (@Transfer.Prog.models_empty q50.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q50.stage) (@Rep.reidx q1 _ _ _ q6 q7 q50))) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i => Bool) q58 (@Transfer.tr_std q50.stage Type Bool) :);
        have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Packet Depth) _ (fun i => Fin (q6 (q50.run i)) → Bool) q57 q60 :);
        have q62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q26 _ (fun i => Fin (q4 (q50.run i)) × (Fin (q6 (q50.run i)) → Bool)) q53 q62 :);
        have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q29 _ (fun i => Fin (q2 (q50.run i)) × Fin (q4 (q50.run i)) × (Fin (q6
        (q50.run i)) → Bool)) q52 q64 :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q32 _ (fun i => Bool × Fin (q2 (q50.run i)) × Fin (q4
        (q50.run i)) × (Fin (q6 (q50.run i)) → Bool)) q56 q66 :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q35 _ (fun i => (Fin (q2
        (q50.run i)) ≃ Fin (q2 (q50.run i))) × Bool × Fin (q2 (q50.run i)) × Fin (q4 (q50.run i)) × (Fin (q6 (q50.run i)) → Bool)) q52 q68 :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q69 :);
        have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Gen _ (fun i => Bool × (Fin (q2 (q50.run i)) ≃ Fin (q2 (q50.run i))) × Bool × Fin (q2 (q50.run i)) × Fin (q4 (q50.run i)) × (Fin (q6 (q50.run i)) → Bool))
        (@Transfer.Prog.models_empty q50.stage) q70 :); have q72 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q71 :); have q135 := (fun (q73 : Reidx q50.stage) (q74 : ∀ (i : ShelfModel.Sample), Finite (Bool × (Fin (q2 (q50.run
        (q73.run i))) ≃ Fin (q2 (q50.run (q73.run i)))) × Bool × Fin (q2 (q50.run (q73.run i))) × Fin (q4 (q50.run (q73.run i))) × (Fin (q6 (q50.run (q73.run i))) → Bool))) => have q82 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q8 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q73.stage) (@Transfer.tr_std q73.stage Type Bool) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q2 (q50.run (q73.run i)))
        (@Transfer.Prog.models_empty q73.stage) (Rep.reidx (Rep.reidx q3 q50) q73) :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Col _ (fun i =>
        Fin (q2 (q50.run (q73.run i)))) (@Transfer.Prog.models_empty q73.stage) q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Col _ (fun i => Fin (q2 (q50.run (q73.run i)))) q85 q84 :);
        have q87 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (HPerm Col) _ (fun i => Fin (q2 (q50.run (q73.run i))) ≃ Fin (q2 (q50.run (q73.run i))))
        (@Transfer.Prog.models_empty q73.stage) q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ (fun i => q4 (q50.run (q73.run i))) (@Transfer.Prog.models_empty q73.stage) (Rep.reidx
        (Rep.reidx q5 q50) q73) :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Piece _ (fun i => Fin (q4 (q50.run (q73.run i))))
        (@Transfer.Prog.models_empty q73.stage) q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ (fun i => q6 (q50.run (q73.run i))) (@Transfer.Prog.models_empty q73.stage) (Rep.reidx
        (Rep.reidx q7 q50) q73) :); have q93 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Depth _ (fun i => Fin (q6 (q50.run (q73.run i))))
        (@Transfer.Prog.models_empty q73.stage) q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i => Bool) q94 (@Transfer.tr_std q73.stage Type Bool) :); have q96 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Packet Depth) _ (fun i => Fin (q6 (q50.run (q73.run i))) → Bool) q91 q96 :); have q98 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q26 _ (fun i => Fin (q4 (q50.run (q73.run i))) × (Fin (q6 (q50.run (q73.run i))) → Bool)) q85 q98 :); have q100 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 × ρ.2) _ _ q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q29 _ (fun i => Fin (q2 (q50.run (q73.run i))) × Fin (q4 (q50.run (q73.run i))) × (Fin (q6 (q50.run
        (q73.run i))) → Bool)) q82 q100 :); have q102 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q32 _ (fun i => Bool × Fin (q2 (q50.run
        (q73.run i))) × Fin (q4 (q50.run (q73.run i))) × (Fin (q6 (q50.run (q73.run i))) → Bool)) q88 q102 :); have q104 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q103 :); have q105 := (Transfer.Prog.models_push _
        (fun ρ => Type) q8 _ q35 _ (fun i => (Fin (q2 (q50.run (q73.run i))) ≃ Fin (q2 (q50.run (q73.run i)))) × Bool × Fin (q2 (q50.run (q73.run i))) × Fin (q4 (q50.run (q73.run i))) × (Fin (q6 (q50.run (q73.run i))) → Bool)) q82 q104 :);
        have q106 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q105 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q73.stage)
        (@Transfer.tr_std q73.stage ℕ (Nat.cast 2)) :); have q118 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 3 height) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q73.stage) (@Transfer.tr_std _ ℕ _)) (Rep.reidx (Rep.reidx q7 q50) q73)) :); have q119 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q43 _ (fun i => Nat.cast 3 * q6
        (q50.run (q73.run i))) (@Transfer.Prog.models_empty q73.stage) q118 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q119 (@Transfer.tr_std q73.stage ℕ 1) :);
        have q121 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q43 1) _ q120 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q115 _ (fun i => Nat.cast 3 * q6 (q50.run (q73.run i)) + 1)
        (@Transfer.Prog.models_empty q73.stage) q121 :); have q133 := (fun (q75 : ShelfModel.Sample → ℕ) (q76 : Rep q73.stage steps q75) => have q79 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ steps _ q75
        (@Transfer.Prog.models_empty q73.stage) q76 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q77 _ (fun i => Fin (q75 i))
        (@Transfer.Prog.models_empty q73.stage) q80 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Gen _ (fun i => Bool × (Fin (q2 (q50.run (q73.run i))) ≃ Fin (q2 (q50.run (q73.run i)))) × Bool × Fin (q2 (q50.run
        (q73.run i))) × Fin (q4 (q50.run (q73.run i))) × (Fin (q6 (q50.run (q73.run i))) → Bool)) q81 q106 :); have q108 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q107 :); have q109 := (Transfer.Prog.models_push _
        (fun ρ => Type) q8 _ (Arr q77 Gen) _ (fun i => Fin (q75 i) → Bool × (Fin (q2 (q50.run (q73.run i))) ≃ Fin (q2 (q50.run (q73.run i)))) × Bool × Fin (q2 (q50.run (q73.run i))) × Fin (q4 (q50.run (q73.run i))) × (Fin (q6 (q50.run
        (q73.run i))) → Bool)) (@Transfer.Prog.models_empty q73.stage) q108 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Arr q77 (fixed Bool)) _ (fun i => Fin (q75 i) → Bool) q109
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q8 _ _ _ _ q81 (@Transfer.tr_std q73.stage Type Bool))) :); have q111 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q110 :);
        have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q78 _ (fun i => (Fin (q75 i) → Bool × (Fin (q2 (q50.run (q73.run i))) ≃ Fin (q2 (q50.run (q73.run i)))) × Bool × Fin (q2 (q50.run (q73.run i))) × Fin (q4 (q50.run
        (q73.run i))) × (Fin (q6 (q50.run (q73.run i))) → Bool)) × (Fin (q75 i) → Bool)) (@Transfer.Prog.models_empty q73.stage) q111 :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q78) _ q112 :);
        have q114 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard q78) _ (fun i => Nat.card ((Fin (q75 i) → Bool × (Fin (q2 (q50.run (q73.run i))) ≃ Fin (q2 (q50.run (q73.run i)))) × Bool × Fin (q2 (q50.run
        (q73.run i))) × Fin (q4 (q50.run (q73.run i))) × (Fin (q6 (q50.run (q73.run i))) → Bool)) × (Fin (q75 i) → Bool))) (@Transfer.Prog.models_empty q73.stage) q113 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ steps _ q75 q122 q76 :); have q124 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q115 steps) _ q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q116 _ (fun i =>
        (Nat.cast 3 * q6 (q50.run (q73.run i)) + 1) * q75 i) q117 q124 :); have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q116) _ q125 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (2 ^ q116) _ (fun i => Nat.cast 2 ^ ((Nat.cast 3 * q6 (q50.run (q73.run i)) + 1) * q75 i)) q114 q126 :); have q128 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q127 :); have q131 := (fun
        (q129 : ShelfModel.Sample) => q0 _ _ _ (q51 (q73.run q129)) (q74 q129) (q75 q129) :); (Transfer.doneBase q73.stage _ (Transfer.finish _ _ q128 q131) :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q73.stage Type ℕ) q133 :) :); (Transfer.dischargeProof _ _ _ f _ (Transfer.tr_fact (IsHFinite Gen) _ q72) q135 :) :); (Transfer.dischargeProof _ _ _ b _ q49 q137 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℕ) q138 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q140 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q142 :)
      exact Transfer.doneClose _ _ q144); clear b f; intro capture capture capture b f capture)
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fun]
  norm_num at *
  rw [pow_mul _ (_+1),pow_succ,←mul_pow]
  gcongr

set_option maxHeartbeats 4000000 in
theorem room (c : Clock G) (large : ledgerD.v ≼ₐ[(c.q:ℝˢ)] 1) :
    Room c Vertex (Route steps Gen) := by
  refine ⟨_,_,?_,?_,?_,vertex_size,route_size⟩
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 : (NSA.Obj.El (fixed ℕ)) := 2 ^ 50
     let q3 := chunks * height
     let q4 := cols * q3
     have q5 := @Nat.le_of_ble_eq_true (Nat.succ 509999999) 510000000 rfl
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 := Q 509999999
     let q9 := Tropic.Step.one q7
     have q10 := @Iff.mp _ (¬Tropic.Cmp q7 q8 (Q 510000000) q9) (@Iff.refl _) (Q_gap q5)
     have q11 := Tropic.Step.cmp_link q7 (Scale.v ledgerD) (Q 510000000) q9 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
     let q13 := Tropic.Step.zero q7
     have q15 := fun (q12 : Tropic.Good q7 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q7 true true q8) (Tropic.Op.ltNot q7 q13 q8) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q8 true q12)
     let q16 := Slack 700000000
     let q17 : (Hy ℝ) := hnatCast chunks
     let q18 : (Hy ℝ) := hnatCast height
     let q19 := q17 * q18
     let q20 : (Hy ℝ) := hnatCast cols
     let q21 : (Hy ℝ) := hnatCast q3
     let q22 := q20 * q21
     let q23 : (Hy ℝ) := hnatCast base
     let q24 := q23 ^ 100
     let q25 := q20 ^ 10
     let q26 := Tropic.Op.pow q7 q20 2
     let q27 := Tropic.Op.pow q7 q20 1
     let q28 := Tropic.Op.pow q7 q20 3
     let q29 := q20 ^ 5
     let q30 : (Tropic.Basis q7) := { base := 9687, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => q8) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q8) fun h => q16))
                                        (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q17) fun h => q18) (Tropic.fork q7 6 (fun h => q19) fun h => q20))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => q21) fun h => q22)
       (Tropic.fork q7 10 (fun h => q23) fun h => q24)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q25) fun h => q26) (Tropic.fork q7 14 (fun h => q27) (Tropic.fork q7 15 (fun h => q28) fun h => q29)))) }
     have q31 := Tropic.spot_intro q7 q30 2 (Tropic.Step.cost q7 q8) 9687 rfl rfl
     let q32 := Tropic.Step.two q7
     let q33 := Tropic.Mag.join q7 q32 q8
     have q34 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q33)
     have q35 := Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q7 q30 1 q8 9687 rfl rfl) _ _ q31 (Tropic.Step.cost_lb q7 q8) q15 q34
     have q36 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ q8 _ (@Tropic.spot_intro q7 _ 2 _ 9687 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q8 (@Tropic.Mag.rootMark q7 _))) _ q35
     have q37 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 0 q9 9687 rfl rfl))) _ q36
     have q38 := @Iff.mp _ (¬Tropic.Cmp q7 q32 q8 q9) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q39 := Tropic.checked q7 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9687 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9687 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9687 0)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9687 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9687 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9687 1))))))) 9687 rfl rfl
     have q40 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 0 q9 9687 rfl rfl) _ _ (Tropic.spot_intro q7 q30 1 q8 9687 rfl rfl) q38 q11 _ q37 q39
     have q41 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q16 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
     have q42 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q30 0 q9 9687 rfl rfl)
     have q43 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q42) 1599
     have q46 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q47 : (Hy ℝ) := 2 ^ 60
     have q49 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
     have q50 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q49 rfl
     let q51 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
     have q52 := Tropic.X.NF.scale q7 q9 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) q51 0 2 1 0 rfl (Tropic.Op.castRow q7 2) (Tropic.X.NF.one q7) q50
     have q53 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
     have q57 := fun (q48 : ¬Tropic.Cmp q7 q32 q9 2) => have q54 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q52 q48) q53 :); have q55 := (Tropic.X.D.donePos _ _ _ _ q54 (Tropic.X.NF.one q7) :);
       (Tropic.Step.cmp_link q7 (Scale.v ledgerD) (Q 510000000) q9 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q55 :)
     have q59 := fun (q45 : Tropic.Good q7 false false q47) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57) q11 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 _ q47 59 rfl) q45)
     have q63 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q64 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
     let q65 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q64
     have q66 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q65
     have q67 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q63 q66
     have q68 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q23 q16) (Tropic.X.NF.atom q7 q23) (Tropic.X.NF.atom q7 q16) q67
     have q69 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q23 q16) base_cast)
     have q71 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q72 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q64 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q73 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
     have q74 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q72 q73
     have q78 := fun (q62 : ¬Tropic.Cmp q7 q32 q16 q23) => have q70 := (Tropic.X.D.small q7 true q16 true q23 q65 (Tropic.X.NF.atom q7 q23) q62 :); have q75 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q70 q71)
       (Tropic.X.D.good _ _ q16 _ _ _ q68 q69) q74 :); have q76 := (Tropic.X.D.doneNeg _ _ _ _ _ q75 (Tropic.X.NF.atom q7 q16) q63 :);
       (@Iff.mp (0 < q16) (¬Tropic.Good q7 true true q16) (Tropic.Op.ltNot q7 q13 q16) (@And.left _ _ (@Slack_growth _)) q76 :)
     have q81 := fun (q79 : Tropic.Good q7 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q7 true true q16) (Tropic.Op.ltNot q7 q13 q16) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q7 q16 true q79)
     have q82 := @Cash.Proof.preB _ (Tropic.X.NF.setup q7) q23 _ _ _ 2 1 q49
     have q83 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q82 rfl
     have q84 := @Cash.Proof.preB _ (Tropic.X.NF.setup q7) q23 _ _ _ 1 1 q49
     have q85 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q84 rfl
     have q86 := Tropic.X.NF.powDouble _ q65 1 _ _ (Tropic.X.NF.powFirst q7 q65) q85
     have q87 := Tropic.X.NF.powStep q7 q65 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q23 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf
       (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q23 (nat_lit 3) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) q86 q83
     have q88 := @Cash.Proof.preB _ (Tropic.X.NF.setup q7) q23 _ _ _ 3 3 q49
     have q89 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q88 rfl
     have q90 := @Cash.Proof.preB _ (Tropic.X.NF.setup q7) q23 _ _ _ 6 6 q49
     have q91 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q90 rfl
     have q92 := Tropic.X.NF.powDouble _ q65 6 _ _ (Tropic.X.NF.powDouble _ q65 3 _ _ q87 q89) q91
     have q93 := @Cash.Proof.preB _ (Tropic.X.NF.setup q7) q23 _ _ _ 12 12 q49
     have q94 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q93 rfl
     have q95 := @Cash.Proof.preB _ (Tropic.X.NF.setup q7) q23 _ _ _ 24 1 q49
     have q96 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q95 rfl
     let q97 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q23 (nat_lit 24) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
     let q98 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q23 (nat_lit 25) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
     have q99 := Tropic.X.NF.powStep q7 q65 24 q97 q98 (Tropic.X.NF.powDouble _ q65 12 _ _ q92 q94) q96
     have q100 := @Cash.Proof.preB _ (Tropic.X.NF.setup q7) q23 _ _ _ 25 25 q49
     have q101 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q100 rfl
     have q102 := @Cash.Proof.preB _ (Tropic.X.NF.setup q7) q23 _ _ _ 50 50 q49
     have q103 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q102 rfl
     have q104 := Tropic.X.NF.powDouble _ q65 50 _ _ (Tropic.X.NF.powDouble _ q65 25 _ _ q99 q101) q103
     let q105 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q23 (nat_lit 100) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
     let q106 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q105
     have q107 := Tropic.X.NF.powEnd q7 q23 q24 100 q65 q106 rfl (Tropic.X.NF.atom q7 q23) q104
     have q108 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q105 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q109 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
     let q110 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q109
     have q111 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q110
     have q112 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q108 q111
     have q113 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q20 q24) (Tropic.X.NF.atom q7 q20) q107 q112
     have q114 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q20 q24) cols_cast)
     have q116 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q109 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q117 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q109 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q118 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q105)
     have q119 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q117 q118
     have q124 := fun (q61 : ¬Tropic.Cmp q7 q32 q24 q20) => have q115 := (Tropic.X.D.small q7 true q24 true q20 q110 (Tropic.X.NF.atom q7 q20) q61 :); have q120 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q115 q116)
       (Tropic.X.D.good _ _ q24 _ _ _ q113 q114) q119 :); have q121 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even q7 q23 q24 50 rfl) (Tropic.X.D.doneNeg _ _ _ _ _ q120 q107 q108) :); have q122 := (@Iff.mp
       (Tropic.Good q7 false false q24) (Tropic.Good q7 false false q23) (Tropic.Step.pow_zero_link q7 q23 q24 99 rfl) q121 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q78) q81 q122 :)
     have q127 := fun (q125 : Tropic.Good q7 false false q24) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q78) q81 (@Iff.mp _ _ (Tropic.Step.pow_zero_link q7 q23 q24 99 rfl) q125)
     have q129 := fun (q60 : Tropic.Good q7 false false q25) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q124) q127 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q20 q25 9 rfl) q60)
     have q130 := @Cash.Proof.preB _ (Tropic.X.NF.setup q7) q20 _ _ _ 2 2 q49
     have q131 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q130 rfl
     have q132 := @Cash.Proof.preB _ (Tropic.X.NF.setup q7) q20 _ _ _ 1 1 q49
     have q133 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q132 rfl
     have q134 := Tropic.X.NF.powDouble _ q110 1 _ _ (Tropic.X.NF.powFirst q7 q110) q133
     have q135 := @Cash.Proof.preB _ (Tropic.X.NF.setup q7) q20 _ _ _ 4 1 q49
     have q136 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q135 rfl
     let q137 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q20 (nat_lit 5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
     let q138 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q137
     have q139 := Tropic.X.NF.powStep q7 q110 4 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q20 (nat_lit 4) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) q138
       (Tropic.X.NF.powDouble _ q110 2 _ _ q134 q131) q136
     have q140 := @Cash.Proof.preB _ (Tropic.X.NF.setup q7) q20 _ _ _ 5 5 q49
     have q141 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q140 rfl
     let q142 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q20 (nat_lit 10) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
     let q143 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q142
     have q144 := Tropic.X.NF.powEnd q7 q20 q25 10 q110 q143 rfl (Tropic.X.NF.atom q7 q20) (Tropic.X.NF.powDouble _ q110 5 _ _ q139 q141)
     have q145 := Tropic.Op.aliasEq _ _ _ (Tropic.Op.powOne q7 q20)
     have q146 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q109
     have q147 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q146 rfl
     have q148 := Tropic.X.NF.scale q7 q20 q27 q110 q110 0 1 0 0 rfl q145 (Tropic.X.NF.atom q7 q20) q147
     have q149 := @Cash.Proof.preB _ (Tropic.X.NF.setup q7) q20 _ _ _ 1 2 q49
     have q150 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q149 rfl
     have q151 := Tropic.X.NF.mul _ _ _ _ _ _ _ (Tropic.Op.powSplit q7 q20 1 2) q148 (@Tropic.X.NF.mul q7 q20 q20 q26 q110 q110 _ (@Tropic.Op.powTwo q7 q20) (Tropic.X.NF.atom q7 q20) (Tropic.X.NF.atom q7 q20) q133) q150
     have q152 := @Cash.Proof.preB _ (Tropic.X.NF.setup q7) q20 _ _ _ 2 3 q49
     have q153 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q152 rfl
     have q154 := Tropic.X.NF.mul _ _ _ _ _ _ _ (Tropic.Op.powSplit q7 q20 2 3) (@Tropic.X.NF.mul q7 q20 q20 q26 q110 q110 _ (@Tropic.Op.powTwo q7 q20) (Tropic.X.NF.atom q7 q20) (Tropic.X.NF.atom q7 q20) q133) q151 q153
     let q155 := Tropic.Op.mul q7 q29 q29
     have q156 := Tropic.X.NF.mul _ _ _ q155 _ _ _ rfl q154 q154 q141
     have q157 := Tropic.X.D.good _ true q25 false _ _ q156 (Tropic.Step.square q7 q29 q155 rfl)
     let q158 := q47 * q25
     have q159 := Tropic.X.D.good q7 true q158 false q25 q143 q144 (Tropic.X.D.donePos _ _ _ _ q157 q144)
     have q160 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q142
     have q161 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1152921504606846976, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1152921504606846976, 0, 0⟩) q160 rfl
     have q162 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q49 rfl
     have q163 := Tropic.X.NF.powDouble _ q51 1 _ _ (Tropic.X.NF.powFirst q7 q51) q162
     have q164 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q49 rfl
     have q165 := Tropic.X.NF.powStep q7 q51 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨4, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨8, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q7))) q163 q164
     have q166 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q49 rfl
     have q167 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨64, 0, 0⟩) (⟨2, 0, 0⟩) (⟨128, 0, 0⟩) q49 rfl
     have q168 := Tropic.X.NF.powStep q7 q51 6 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨64, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨128, 0, 0⟩) (@Cash.Proof.eps
       (Hy ℝ) (Tropic.X.NF.setup q7))) (Tropic.X.NF.powDouble _ q51 3 _ _ q165 q166) q167
     have q169 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨128, 0, 0⟩) (⟨128, 0, 0⟩) (⟨16384, 0, 0⟩) q49 rfl
     have q170 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨16384, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32768, 0, 0⟩) q49 rfl
     have q171 := Tropic.X.NF.powStep q7 q51 14 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨16384, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨32768, 0, 0⟩)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (Tropic.X.NF.powDouble _ q51 7 _ _ q168 q169) q170
     have q172 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨32768, 0, 0⟩) (⟨32768, 0, 0⟩) (⟨1073741824, 0, 0⟩) q49 rfl
     have q173 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1073741824, 0, 0⟩) (⟨1073741824, 0, 0⟩) (⟨1152921504606846976, 0, 0⟩) q49 rfl
     have q174 := Tropic.X.NF.powDouble _ q51 30 _ _ (Tropic.X.NF.powDouble _ q51 15 _ _ q171 q172) q173
     let q175 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1152921504606846976, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
     have q176 := Tropic.X.NF.powEnd q7 2 q47 60 q51 q175 rfl q52 q174
     have q177 := Tropic.X.NF.mul q7 q47 q25 q158 q175 q143 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1152921504606846976, 0, 0⟩) q142) rfl q176 q144 q161
     have q178 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q159 q161) q177
     have q179 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q142 (⟨0, 1152921504606846976, 0⟩) (⟨1152921504606846976, 0, 0⟩) rfl
     let q180 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
     let q181 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q180
     have q182 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q181
     have q183 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q179 q182
     have q184 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q17 q158) (Tropic.X.NF.atom q7 q17) q177 q183
     have q185 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q17 q158) chunks_cast)
     have q186 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 1152921504606846975⟩) (⟨0, 1152921504606846976, 0⟩) (⟨0, 1, 0⟩) q160 rfl
     have q187 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q180
     have q188 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 1152921504606846975⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1152921504606846975⟩) q187 rfl
     let q189 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q142
     let q190 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 1152921504606846975⟩) q180
     have q191 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q189 q190
     have q192 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q186 q188 q191
     have q193 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q25 _ _ _ q184 q185) q192
     have q195 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨0, 1, 1152921504606846975⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1152921504606846975⟩) q187 rfl
     let q196 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 1152921504606846975⟩) q180
     have q198 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q180 (⟨0, 1, 1152921504606846975⟩) (⟨1, 0, 1152921504606846975⟩) rfl
     have q199 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q189
     have q200 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q7) q189 q190 q196 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q189 q198 q199
     have q201 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q142 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q205 := fun (q44 : ¬Tropic.Cmp q7 q32 q25 q17) => have q194 := (Tropic.X.D.small q7 true q25 true q17 q181 (Tropic.X.NF.atom q7 q17) q44 :);
       have q197 := (Tropic.X.D.scale q7 true q25 true 1 1152921504606846975 q181 q196 q194 q195 :); have q202 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q197 q193 q200) q144 q201 :);
       have q203 := (Tropic.Step.prod_sign q7 q47 q25 q158 rfl false true (Tropic.Step.pow_even q7 2 q47 30 rfl) q202 :); (Tropic.Step.prod_nz q7 q47 q25 q158 rfl q59 q129 (Tropic.Step.sign_zero _ _ q178 q203) :)
     have q206 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q205) q129
     have q208 := Tropic.Step.square q7 q20 q26 (Tropic.Op.powTwo q7 q20)
     have q209 := Tropic.X.D.good q7 true q27 false q20 q110 (Tropic.X.NF.atom q7 q20) (Cash.NSARules.nat_nonneg cols)
     have q210 := Tropic.Step.prod_sign _ _ _ _ (Tropic.Op.powSplit q7 q20 1 2) _ false (Tropic.X.D.donePos _ _ _ _ q209 q148) q208
     have q211 := Tropic.Step.prod_sign _ _ _ _ (Tropic.Op.powSplit q7 q20 2 3) false false q208 q210
     have q212 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q137 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q213 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
     let q214 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q213
     have q215 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q214
     have q216 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q212 q215
     have q217 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q18 q29) (Tropic.X.NF.atom q7 q18) q154 q216
     have q218 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q18 q29) height_cast)
     have q220 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q213 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q222 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q213 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q223 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q137)
     have q224 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q222 q223
     have q228 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q142 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q232 := fun (q207 : ¬Tropic.Cmp q7 q32 q29 q18) => have q219 := (Tropic.X.D.small q7 true q29 true q18 q214 (Tropic.X.NF.atom q7 q18) q207 :); have q221 := (Tropic.X.D.negate q7 true q29 q214 (@Cash.Proof.leaf (Hy ℝ)
       (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q213) q219 q220 :); have q225 := (Tropic.X.D.plus _ _ _ _ _ _ q221 (Tropic.X.D.good _ _ q29 _ _ _ q217 q218) q224 :); have q226 := (Tropic.Step.sign_zero _ _ q211
       (Tropic.X.D.doneNeg _ _ _ _ _ q225 q154 q212) :); have q227 := (Tropic.Step.of_zero _ _ true (Tropic.Step.prod_left _ _ q29 q155 rfl q226) :); have q229 := (Tropic.X.D.negate _ _ _ _ _
       (Tropic.X.D.good _ _ q25 _ _ _ q156 q227) q228 :); have q230 := (Tropic.Step.prod_sign q7 q47 q25 q158 rfl false true (Tropic.Step.pow_even q7 2 q47 30 rfl) (Tropic.X.D.doneNeg _ _ _ _ _ q229 q144 q201) :);
       (Tropic.Step.prod_nz q7 q47 q25 q158 rfl q59 q129 (Tropic.Step.sign_zero _ _ q178 q230) :)
     have q238 := fun (q233 : Tropic.Good q7 false false q29) => have q234 := (Tropic.Step.of_zero _ _ true (Tropic.Step.prod_left q7 q29 q29 q155 rfl q233) :); have q235 := (Tropic.X.D.negate _ _ _ _ _
       (Tropic.X.D.good _ _ q25 _ _ _ q156 q234) q228 :); have q236 := (Tropic.Step.prod_sign q7 q47 q25 q158 rfl false true (Tropic.Step.pow_even q7 2 q47 30 rfl) (Tropic.X.D.doneNeg _ _ _ _ _ q235 q144 q201) :);
       (Tropic.Step.prod_nz q7 q47 q25 q158 rfl q59 q129 (Tropic.Step.sign_zero _ _ q178 q236) :)
     have q239 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q232) q238
     have q240 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q30 4 q17 9687 rfl rfl) _ _ (Tropic.spot_intro q7 q30 5 q18 9687 rfl rfl) _ _ (Tropic.spot_intro q7 q30 6 q19 9687 rfl rfl) (@Eq.refl (Hy ℝ) q19)
       (Tropic.Step.prod_nz q7 q17 q18 q19 rfl q206 q239)
     have q241 := Tropic.Mag.ofUnit _ _ q33 _ (Tropic.Mag.negUnit _ _ _ q240)
     have q242 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q124) q127
     have q244 := Tropic.Step.prod_sign q7 q17 q18 q19 rfl false false (Cash.NSARules.nat_nonneg chunks) (Cash.NSARules.nat_nonneg height)
     have q245 := Tropic.Op.aliasEq q7 q21 q19 (Cash.NSARules.nat_mul chunks height)
     have q246 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q213
     have q247 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q17 _ _ _ 1 q246
     have q248 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q247 rfl
     let q249 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q17 (nat_lit 1) q213
     let q250 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q249
     have q251 := Tropic.X.NF.mul q7 q17 q18 q19 q181 q214 q250 (@Eq.refl (Hy ℝ) q19) (Tropic.X.NF.atom q7 q17) (Tropic.X.NF.atom q7 q18) q248
     have q252 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q249
     have q253 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q252 rfl
     have q254 := Tropic.X.NF.scale q7 q19 q21 q250 q250 0 1 0 0 rfl q245 q251 q253
     have q256 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q249 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q257 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q249 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q260 := fun (q243 : Tropic.Good q7 false false q21) => have q255 := (Tropic.X.D.good q7 true q19 true q21 q250 q254 (Tropic.Step.of_zero q7 q21 true q243) :); have q258 := (Tropic.X.D.doneNeg _ _ _ _ _
       (Tropic.X.D.negate _ _ _ _ _ q255 q256) q251 q257 :); (Tropic.Step.prod_nz q7 q17 q18 q19 rfl q206 q239 (Tropic.Step.sign_zero _ _ q244 q258) :)
     have q261 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q30 7 q20 9687 rfl rfl) _ _ (Tropic.spot_intro q7 q30 8 q21 9687 rfl rfl) _ _ (Tropic.spot_intro q7 q30 9 q22 9687 rfl rfl) (@Eq.refl (Hy ℝ) q22)
       (Tropic.Step.prod_nz q7 q20 q21 q22 rfl q242 q260)
     have q262 := Tropic.Mag.ofUnit _ _ q33 _ (Tropic.Mag.negUnit _ _ _ q261)
     have q263 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q78) q81
     have q264 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q7 q30 10 q23 9687 rfl rfl) _ _ (Tropic.spot_intro q7 q30 11 q24 9687 rfl rfl) _ (@Eq.refl (Hy ℝ) q24) q263
     have q265 := Tropic.Mag.negUnit q7 q30 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9687 10)) 100) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9687 11)))) q264
     have q266 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q265) 16
     have q267 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q43 _ q241) _ (Tropic.Mag.plus _ _ _ _ q262 _ q266)
     have q268 := Tropic.Mag.ofUnit _ _ q33 _ (@Tropic.Mag.negUnit q7 q30 _ (@Tropic.Mag.ofPow q7 q30 q20 _ (Tropic.spot_intro q7 q30 7 q20 9687 rfl rfl) q25 _ (@Tropic.spot_intro q7 q30 12 q25 9687 rfl rfl) 10 rfl q242))
     have q275 := fun (q269 : Tropic.Good q7 false false q26) => have q270 := (Tropic.Step.prod_left _ _ _ _ (Tropic.Op.powSplit q7 q20 2 3) q269 :); have q271 := (Tropic.Step.of_zero _ _ true
       (Tropic.Step.prod_left _ _ q29 q155 rfl q270) :); have q272 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q25 _ _ _ q156 q271) q228 :); have q273 := (Tropic.Step.prod_sign q7 q47 q25 q158 rfl false true
       (Tropic.Step.pow_even q7 2 q47 30 rfl) (Tropic.X.D.doneNeg _ _ _ _ _ q272 q144 q201) :); (Tropic.Step.prod_nz q7 q47 q25 q158 rfl q59 q129 (Tropic.Step.sign_zero _ _ q178 q273) :)
     have q276 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q30 7 q20 9687 rfl rfl) _ _ (Tropic.spot_intro q7 q30 7 q20 9687 rfl rfl) _ _ (Tropic.spot_intro q7 q30 13 q26 9687 rfl rfl) (Tropic.Op.powTwo q7 q20) q275
     have q277 := Tropic.Mag.ofUnit _ _ q33 _ (Tropic.Mag.negUnit _ _ _ q276)
     have q278 := Tropic.Mag.plus _ _ _ _ q268 _ (Tropic.Mag.times _ _ _ _ q277 2)
     have q285 := fun (q279 : Tropic.Good q7 false false q28) => have q280 := (Tropic.Step.prod_right _ _ _ _ (Tropic.Op.powSplit q7 q20 2 3) q279 :); have q281 := (Tropic.Step.of_zero _ _ true
       (Tropic.Step.prod_left _ _ q29 q155 rfl q280) :); have q282 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q25 _ _ _ q156 q281) q228 :); have q283 := (Tropic.Step.prod_sign q7 q47 q25 q158 rfl false true
       (Tropic.Step.pow_even q7 2 q47 30 rfl) (Tropic.X.D.doneNeg _ _ _ _ _ q282 q144 q201) :); (Tropic.Step.prod_nz q7 q47 q25 q158 rfl q59 q129 (Tropic.Step.sign_zero _ _ q178 q283) :)
     have q286 := Tropic.Mag.ofMul q7 q30 q27 (Tropic.Pack.spot (Nat.pow 9687 14)) (Tropic.spot_intro q7 q30 14 q27 9687 rfl rfl) q26 (Tropic.Pack.spot (Nat.pow 9687 13)) (Tropic.spot_intro q7 q30 13 q26 9687 rfl rfl) q28 (Tropic.Pack.spot
       (Nat.pow 9687 15)) (Tropic.spot_intro q7 q30 15 q28 9687 rfl rfl) (Tropic.Op.powSplit q7 q20 1 2) q285
     have q287 := Tropic.Mag.ofUnit _ _ q33 _ (Tropic.Mag.negUnit _ _ _ q286)
     have q288 := Tropic.Mag.ofUnit _ _ q33 _ (@Tropic.Mag.negUnit q7 q30 _ (@Tropic.Mag.ofMul q7 q30 q26 _ (Tropic.spot_intro q7 q30 13 q26 9687 rfl rfl) q28 _ (Tropic.spot_intro q7 q30 15 q28 9687 rfl rfl) q29 _
       (@Tropic.spot_intro q7 q30 16 q29 9687 rfl rfl) (Tropic.Op.powSplit q7 q20 2 3) q238))
     have q289 := Tropic.Mag.plus _ _ _ _ q278 _ (Tropic.Mag.plus _ _ _ _ q287 _ q288)
     have q293 := fun (q290 : ¬Tropic.Cmp q7 q32 q19 q21) => have q291 := (Tropic.X.D.small q7 false q19 false q21 q250 q254 q290 :); (Tropic.Step.prod_nz q7 q17 q18 q19 rfl q206 q239 (Tropic.X.D.donePos _ _ _ _ q291 q251) :)
     have q294 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 6 q19 9687 rfl rfl) _ _ (Tropic.spot_intro q7 q30 8 q21 9687 rfl rfl) (Classical.byContradiction q293) (Tropic.Step.prod_nz q7 q17 q18 q19 rfl q206 q239) q34
     have q295 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q30 q33 _ (@Tropic.Mag.strong q7 q30 q33 q8 q9 _ (Tropic.spot_intro q7 q30 0 q9 9687 rfl rfl) q16 _ (Tropic.spot_intro q7 q30 3 q16 9687 rfl rfl) q41 q11) 1599) _ q294
     have q299 := fun (q296 : ¬Tropic.Cmp q7 q32 q20 q27) => have q297 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q148 q296) (Tropic.X.NF.atom q7 q20) :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q124) q127 q297 :)
     have q300 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 7 q20 9687 rfl rfl) _ _ (Tropic.spot_intro q7 q30 14 q27 9687 rfl rfl) (Classical.byContradiction q299) q242 q34
     have q301 := Tropic.Mag.plus _ _ _ _ q300 _ (@Tropic.Mag.times q7 q30 q33 _ (@Tropic.Mag.weak q7 q30 q33 q32 q16 _ (Tropic.spot_intro q7 q30 3 q16 9687 rfl rfl) q23 _ (Tropic.spot_intro q7 q30 10 q23 9687 rfl rfl)
       (Classical.byContradiction q78) q81 q34) 1600)
     have q302 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 16 q29 9687 rfl rfl) _ _ (Tropic.spot_intro q7 q30 5 q18 9687 rfl rfl) (Classical.byContradiction q232) q238 q34
     have q304 := Tropic.X.D.good q7 true q21 false q19 q250 q251 q244
     have q305 := Tropic.Step.prod_sign q7 q20 q21 q22 rfl false false (Cash.NSARules.nat_nonneg cols) (Tropic.X.D.donePos _ _ _ _ q304 q254)
     have q307 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨0, 1125899906842623, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1125899906842623, 0⟩) q49 rfl
     let q308 : (Hy ℝ) := hnatCast q2
     let q309 : (Hy ℝ) := hnatCast 2 ^ 50
     have q310 := Tropic.Op.aliasEq q7 q308 q309 (Cash.NSARules.nat_pow 2 50)
     have q311 := Tropic.Op.aliasEq q7 (hnatCast 2) 2 (@Cash.NSARules.nat_num _ Room._proof_1)
     have q312 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q49 rfl
     have q313 := Tropic.X.NF.scale q7 2 (hnatCast 2) q51 q51 0 1 0 0 rfl q311 q52 q312
     have q314 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (⟨4096, 0, 0⟩) q49 rfl
     have q315 := Tropic.X.NF.powDouble _ q51 6 _ _ (Tropic.X.NF.powDouble _ q51 3 _ _ q165 q166) q314
     have q316 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨4096, 0, 0⟩) (⟨4096, 0, 0⟩) (⟨16777216, 0, 0⟩) q49 rfl
     have q317 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨16777216, 0, 0⟩) (⟨2, 0, 0⟩) (⟨33554432, 0, 0⟩) q49 rfl
     have q318 := Tropic.X.NF.powStep q7 q51 24 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨16777216, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨33554432, 0, 0⟩)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (Tropic.X.NF.powDouble _ q51 12 _ _ q315 q316) q317
     have q319 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨33554432, 0, 0⟩) (⟨33554432, 0, 0⟩) (⟨1125899906842624, 0, 0⟩) q49 rfl
     let q320 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1125899906842624, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
     have q321 := Tropic.X.NF.powEnd q7 (hnatCast 2) q309 50 q51 q320 rfl q313 (Tropic.X.NF.powDouble _ q51 25 _ _ q318 q319)
     have q322 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1125899906842624, 0, 0⟩) (⟨1125899906842624, 0, 0⟩) q49 rfl
     have q323 := Tropic.X.NF.scale q7 q309 q308 q320 q320 0 1 0 0 rfl q310 q321 q322
     let q324 : (Hy ℝ) := hnatCast q4
     have q325 := Tropic.Op.aliasEq q7 q324 q22 (Cash.NSARules.nat_mul cols q3)
     have q326 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q20 _ _ _ 1 q252
     have q327 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q326 rfl
     let q328 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q20 (nat_lit 1) q249
     let q329 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q328
     have q330 := Tropic.X.NF.mul q7 q20 q21 q22 q110 q250 q329 (@Eq.refl (Hy ℝ) q22) (Tropic.X.NF.atom q7 q20) q254 q327
     have q331 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q328
     have q332 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q331 (@Eq.refl Bool true)
     have q333 := Tropic.X.NF.scale q7 q22 q324 q329 q329 0 1 0 0 (@Eq.refl Bool true) q325 q330 q332
     have q334 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q328 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q335 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q320
     let q336 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q328
     have q337 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q7) q320 q336 q329 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q320 q334 q335
     have q338 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q308 q324) q323 q333 q337
     let q339 := Tropic.Op.sub q7 q308 q324
     have q340 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)) (⟨1125899906842623, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1125899906842624, 0, 0⟩) rfl
     have q341 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q320 q336
     let q342 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1125899906842623, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
     have q343 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q7) q342 q336 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) q320 (@Cash.Proof.node (Hy ℝ)
       (Tropic.X.NF.setup q7) q320 q336) q340 q341
     have q344 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q339 q9) q338 (Tropic.X.NF.one q7) q343
     have q345 := Tropic.X.Map.gap q7 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal q2 q4 rfl
     have q350 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)) (⟨0, 1125899906842623, 0⟩) (⟨1125899906842623, 0, 0⟩) rfl
     have q351 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q336
     have q352 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q7) q342 q336 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1125899906842623, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (@Cash.Proof.z (Hy ℝ)
       (Tropic.X.NF.setup q7)) q336 q350 q351
     have q363 := fun (q1 : ¬q2 ≤ q4) => have q348 := (fun (q346 : Tropic.Good q7 true true q339) => q1 (@Iff.mpr _ _ (@Tropic.X.Map.weak q7 _ _ q2 q4) q346) :); have q349 := (Tropic.X.D.good _ true q22 false _ _ q344
       (Tropic.X.Gap.pos q7 q339 q345 q348) :); have q356 := (fun (q303 : ¬Tropic.Cmp q7 q32 q22 q9) => have q306 := (Tropic.X.D.small _ true _ true q9 _ (Tropic.X.NF.one q7) q303 :); have q353 := (Tropic.X.D.plus q7 true q22
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1125899906842623, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q342 q336) q336
       (Tropic.X.D.scale _ _ _ _ _ _ _ _ q306 q307) q349 q352 :); have q354 := (Tropic.Step.sign_zero _ _ q305 (Tropic.X.D.doneNeg _ _ _ _ _ q353 q330 q334) :); (Tropic.Step.prod_nz q7 q20 q21 q22 rfl q242 q260 q354 :) :);
       have q357 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 9 q22 9687 rfl rfl) _ _ (Tropic.spot_intro q7 q30 0 q9 9687 rfl rfl) (Classical.byContradiction q356) (Tropic.Step.prod_nz q7 q20 q21 q22 rfl q242 q260) q34 :);
       have q358 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q30 q33 _ (@Tropic.Mag.times q7 q30 q33 _ (@Tropic.Mag.weak q7 q30 q33 q32 q24 _ (Tropic.spot_intro q7 q30 11 q24 9687 rfl rfl) q20 _
       (Tropic.spot_intro q7 q30 7 q20 9687 rfl rfl) (Classical.byContradiction q124) q127 q34) 16) _ (@Tropic.Mag.weak q7 q30 q33 q32 q25 _ (@Tropic.spot_intro q7 q30 12 q25 9687 rfl rfl) q17 _ (Tropic.spot_intro q7 q30 4 q17 9687 rfl rfl)
       (Classical.byContradiction q205) q129 q34)) _ (Tropic.Mag.plus _ _ _ _ q302 _ q357) :); have q359 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q295 _ q301) _ q358 :); have q360 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q267 _ q289) _ q359 :); have q361 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 0 q9 9687 rfl rfl) _ _ (Tropic.spot_intro q7 q30 3 q16 9687 rfl rfl) q41 q11 _ q360
       (@Tropic.checked q7 q30 _ 9687 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q40 q361) :)
     exact Classical.byContradiction q363)
  · unfold ledgerD at *; (set_option backward.isDefEq.respectTransparency false in
                          let q2 := chunks * height
                          have q3 := @Nat.le_of_ble_eq_true (Nat.succ 509999999) 510000000 rfl
                          have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                          let q6 := Q 509999999
                          let q7 := Q 510000000
                          let q8 := Tropic.Step.one q5
                          have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q7 q8) (@Iff.refl _) (Q_gap q3)
                          let q10 := Scale.v (QS 510000000)
                          have q11 := Tropic.Step.cmp_link q5 q10 q7 q8 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
                          let q12 : (Hy ℝ) := hnatCast (Clock.q c)
                          let q13 := Tropic.Step.cost q5 q12
                          let q14 : (Hy ℝ) := hnatCast chunks
                          let q15 : (Hy ℝ) := hnatCast height
                          let q16 := q14 * q15
                          let q17 : (Hy ℝ) := hnatCast cols
                          let q18 : (Hy ℝ) := hnatCast q2
                          let q19 := q17 * q18
                          let q20 : (Hy ℝ) := hnatCast base
                          let q21 := q20 ^ 100
                          let q22 := q17 ^ 10
                          let q23 := Slack 700000000
                          let q24 := Tropic.Op.mul q5 q15 q15
                          let q25 := Tropic.Step.cost q5 q10
                          let q26 := Slack 0
                          let q27 : (Tropic.Basis q5) := { base := 19367, env := Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q13) fun h => q14) (Tropic.fork q5 2 (fun h => q15) (Tropic.fork q5 3
                                                             (fun h => q16) fun h => q17))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => q18) fun h => q19) (Tropic.fork q5 7 (fun h => q12) (Tropic.fork q5 8 (fun h => q20) fun h => q21))))
                                                             (Tropic.fork q5 14 (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q22) fun h => Tropic.Step.cost q5 q23) (Tropic.fork q5 12 (fun h => q23) (Tropic.fork q5 13 (fun h => q24)
                            fun h => q25))) (Tropic.fork q5 17 (Tropic.fork q5 15 (fun h => q8) (Tropic.fork q5 16 (fun h => q10) fun h => q6)) (Tropic.fork q5 18 (fun h => Tropic.Step.cost q5 q6) (Tropic.fork q5 19 (fun h => q26) fun h =>
                            q7)))) }
                          have q28 := Tropic.spot_intro q5 q27 18 (Tropic.Step.cost q5 q6) 19367 rfl rfl
                          let q29 := Tropic.Step.two q5
                          let q30 := Tropic.Mag.join q5 (Tropic.Mag.join q5 q29 q6) q23
                          have q31 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q30)
                          have q32 := Tropic.Mag.marked _ _ _ _ _ q28 (Tropic.Mag.rightMark _ _ _ _ q31)
                          let q34 := Tropic.Step.zero q5
                          have q36 := fun (q33 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q34 q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q33)
                          have q37 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q5 q27 17 q6 19367 rfl rfl) _ _ q28 (Tropic.Step.cost_lb q5 q6) q36 (Tropic.Mag.leftMark _ _ _ _ q31)
                          have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 15 q8 19367 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q32 _ q37)
                          have q39 := @Iff.mp _ (¬Tropic.Cmp q5 q29 q6 q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                          have q40 := Tropic.checked q5 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19367 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19367 15)))) (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 19367 15)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19367 18))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19367 18)) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 19367 17))))))) 19367 rfl rfl
                          have q41 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q27 15 q8 19367 rfl rfl) _ _ (Tropic.spot_intro q5 q27 17 q6 19367 rfl rfl) q39 q11 _ q38 q40
                          have q42 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q23 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                          have q43 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q27 15 q8 19367 rfl rfl)
                          have q44 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q27 11 _ 19367 rfl rfl) (@Tropic.Mag.rightMark q5 q30 _ q23 (Tropic.Mag.rootMark q5 q30))
                          have q47 := fun (q45 : Tropic.Good q5 false false q23) => @Iff.mp (0 < q23) (¬Tropic.Good q5 true true q23) (Tropic.Op.ltNot q5 q34 q23) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q5 q23 true q45)
                          have q48 := Tropic.spot_intro q5 q27 11 (Tropic.Step.cost q5 q23) 19367 rfl rfl
                          have q49 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q5 q27 12 q23 19367 rfl rfl) _ _ q48 (Tropic.Step.cost_lb q5 q23) q47 (Tropic.Mag.leftMark _ _ _ _ q31)
                          have q50 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q30 _ q43) _ (Tropic.Mag.plus _ _ _ _ q44 _ q49)
                          have q51 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q27 15 q8 19367 rfl rfl) _ _ (Tropic.spot_intro q5 q27 12 q23 19367 rfl rfl) q42 q11 _ q50 (@Tropic.checked q5 q27 _ 19367 rfl rfl)
                          have q52 := Tropic.Mag.ofUnit _ _ q30 _ (Tropic.Mag.negUnit _ _ _ q43)
                          have q54 := Tropic.Mag.ofUnit _ _ q29 _ (Tropic.Mag.negUnit _ _ _ q43)
                          have q57 := fun (q55 : Tropic.Good q5 false false q25) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q55)
                          have q61 := @Iff.mp _ (¬Tropic.Cmp q5 q29 q7 q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                          have q62 := Tropic.checked q5 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19367 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19367 15)))) (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 19367 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19367 20))))) 19367 rfl rfl
                          have q64 := fun (q53 : Tropic.Cmp q5 q29 q25 q8) => have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q27 14 q25 19367 rfl rfl) _ _ (Tropic.spot_intro q5 q27 15 q8 19367 rfl rfl) q53 q57
                            (Tropic.Mag.rootMark q5 q29) :); have q59 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q27 14 q25 19367 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q54 _ q58) (@Tropic.checked q5 q27 _ 19367 rfl rfl) :);
                            have q60 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q27 20 q7 19367 rfl rfl) _ _ (Tropic.spot_intro q5 q27 15 q8 19367 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q59 :);
                            have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q27 15 q8 19367 rfl rfl) _ _ (Tropic.spot_intro q5 q27 20 q7 19367 rfl rfl) q61 q11 _ q60 q62 :); (Tropic.Mag.finish _ _ q63 :)
                          have q65 := Tropic.Step.cmp_link _ q29 _ _ (Tropic.Step.cost_ub _ _ q64) q57
                          have q71 := fun (q69 : Tropic.Good q5 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q69)
                          have q75 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q5 q27 14 q25 19367 rfl rfl) _ _ (Tropic.spot_intro q5 q27 16 q10 19367 rfl rfl) (Tropic.Step.cost_ub _ _ q64) q57 (Tropic.Mag.rootMark q5 q29)
                          have q80 := fun (q68 : Tropic.Cmp q5 q29 q13 q8) => have q72 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q27 0 q13 19367 rfl rfl) _ _ (Tropic.spot_intro q5 q27 15 q8 19367 rfl rfl) q68 q71
                            (Tropic.Mag.rootMark q5 q29) :); have q73 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q27 0 q13 19367 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q54 _ q72) (@Tropic.checked q5 q27 _ 19367 rfl rfl) :);
                            have q74 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q27 16 q10 19367 rfl rfl) _ _ (Tropic.spot_intro q5 q27 15 q8 19367 rfl rfl) large q65 q73 :); have q76 := (Tropic.Mag.plus _ _ _ _ q54 _
                            (Tropic.Mag.plus _ _ _ _ q74 _ q75) :); have q77 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q27 14 q25 19367 rfl rfl) _ q76 (@Tropic.checked q5 q27 _ 19367 rfl rfl) :);
                            have q78 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q27 20 q7 19367 rfl rfl) _ _ (Tropic.spot_intro q5 q27 15 q8 19367 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q77 :);
                            have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q27 15 q8 19367 rfl rfl) _ _ (Tropic.spot_intro q5 q27 20 q7 19367 rfl rfl) q61 q11 _ q78 q62 :); (Tropic.Mag.finish _ _ q79 :)
                          have q81 := Tropic.Op.aliasEq q5 q18 q16 (Cash.NSARules.nat_mul chunks height)
                          let q82 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                          have q83 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q82
                          have q84 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q14 _ _ _ 1 q83
                          have q85 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q84 rfl
                          let q86 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                          let q87 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q86
                          let q88 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q82
                          let q89 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q14 (nat_lit 1) q82
                          let q90 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q89
                          have q91 := Tropic.X.NF.mul q5 q14 q15 q16 q87 q88 q90 (@Eq.refl (Hy ℝ) q16) (Tropic.X.NF.atom q5 q14) (Tropic.X.NF.atom q5 q15) q85
                          have q92 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q89
                          have q93 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q92 rfl
                          have q94 := Tropic.X.NF.scale q5 q16 q18 q90 q90 0 1 0 0 rfl q81 q91 q93
                          have q95 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q17 _ _ _ 1 q92
                          have q96 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q95 rfl
                          let q97 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                          let q98 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q97
                          let q99 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 1) q89
                          let q100 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q99
                          have q101 := Tropic.X.NF.mul q5 q17 q18 q19 q98 q90 q100 (@Eq.refl (Hy ℝ) q19) (Tropic.X.NF.atom q5 q17) q94 q96
                          have q103 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q99 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          let q105 : (Hy ℝ) := hnatCast (cols * q2)
                          have q106 := Tropic.Op.aliasEq q5 q105 q19 (Cash.NSARules.nat_mul cols q2)
                          have q107 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q99
                          have q108 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q107 (@Eq.refl Bool true)
                          have q109 := Tropic.X.NF.scale q5 q19 q105 q100 q100 0 1 0 0 (@Eq.refl Bool true) q106 q101 q108
                          have q110 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q111 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q100
                          have q112 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q110 q111
                          have q113 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q105 q12) q109 (Tropic.X.NF.atom q5 q12) q112
                          have q118 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q99 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q119 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                            (Tropic.X.NF.setup q5))))
                          have q120 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q118 q119
                          have q125 := Tropic.Step.cmp_link _ q29 _ _ (Tropic.Step.cost_ub _ _ q80) q71
                          have q126 := Tropic.Step.prod_sign q5 q14 q15 q16 rfl false false (Cash.NSARules.nat_nonneg chunks) (Cash.NSARules.nat_nonneg height)
                          have q127 := Tropic.X.D.good q5 true q18 false q16 q90 q91 q126
                          have q130 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q89 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q131 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q89 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q148 := Tropic.Mag.scaleLB _ _ q30 _ _ (Tropic.spot_intro q5 q27 0 q13 19367 rfl rfl)
                          let q151 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                          have q152 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q151 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          let q153 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                          let q154 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q153
                          have q155 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q154
                          have q156 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q152 q155
                          have q157 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q20 q23) (Tropic.X.NF.atom q5 q20) (Tropic.X.NF.atom q5 q23) q156
                          have q158 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q20 q23) base_cast)
                          have q160 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q153 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q161 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q153 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q162 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q151)
                          have q163 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q161 q162
                          have q167 := fun (q150 : ¬Tropic.Cmp q5 q29 q23 q20) => have q159 := (Tropic.X.D.small q5 true q23 true q20 q154 (Tropic.X.NF.atom q5 q20) q150 :); have q164 := (Tropic.X.D.plus _ _ _ _ _ _
                            (Tropic.X.D.negate _ _ _ _ _ q159 q160) (Tropic.X.D.good _ _ q23 _ _ _ q157 q158) q163 :); have q165 := (Tropic.X.D.doneNeg _ _ _ _ _ q164 (Tropic.X.NF.atom q5 q23) q152 :);
                            (@Iff.mp (0 < q23) (¬Tropic.Good q5 true true q23) (Tropic.Op.ltNot q5 q34 q23) (@And.left _ _ (@Slack_growth _)) q165 :)
                          have q168 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q167) q47
                          have q169 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q27 8 q20 19367 rfl rfl) _ _ (Tropic.spot_intro q5 q27 9 q21 19367 rfl rfl) _ (@Eq.refl (Hy ℝ) q21) q168
                          have q170 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q30 _ q169) 32
                          have q171 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q27 q30 _ (@Tropic.Mag.weak q5 q27 q30 q29 q13 _ (Tropic.spot_intro q5 q27 0 q13 19367 rfl rfl) q12 _ (@Tropic.spot_intro q5 q27 7 q12 19367 rfl rfl)
                            (Tropic.Step.cost_ub _ _ q80) q71 (Tropic.Mag.leftMark _ _ _ _ q31)) 2) _ q170
                          have q192 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                          have q193 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q17 _ _ _ 1 1 q192
                          have q194 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q193 rfl
                          have q195 := Tropic.X.NF.powDouble _ q98 1 _ _ (Tropic.X.NF.powFirst q5 q98) q194
                          have q196 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q17 _ _ _ 2 2 q192
                          have q197 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q196 rfl
                          have q198 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q17 _ _ _ 4 1 q192
                          have q199 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q198 rfl
                          let q200 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                          have q201 := Tropic.X.NF.powStep q5 q98 4 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 4) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                            (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q200) (Tropic.X.NF.powDouble _ q98 2 _ _ q195 q197) q199
                          have q202 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q17 _ _ _ 5 5 q192
                          have q203 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q202 rfl
                          let q204 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 10) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                          let q205 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q204
                          have q206 := Tropic.X.NF.powEnd q5 q17 q22 10 q98 q205 rfl (Tropic.X.NF.atom q5 q17) (Tropic.X.NF.powDouble _ q98 5 _ _ q201 q203)
                          have q208 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q204
                          have q209 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 1152921504606846976, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1152921504606846976, 0⟩) q208 rfl
                          have q210 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q192 rfl
                          have q211 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          let q212 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                          have q213 := Tropic.X.NF.scale q5 q8 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) q212 0 2 1 0 rfl (Tropic.Op.castRow q5 2)
                            (Tropic.X.NF.one q5) q210
                          have q214 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q192 rfl
                          have q215 := Tropic.X.NF.powDouble _ q212 1 _ _ (Tropic.X.NF.powFirst q5 q212) q214
                          have q216 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q192 rfl
                          have q217 := Tropic.X.NF.powStep q5 q212 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨4, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨8, 0, 0⟩)
                            (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) q215 q216
                          have q218 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q192 rfl
                          have q219 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨64, 0, 0⟩) (⟨2, 0, 0⟩) (⟨128, 0, 0⟩) q192 rfl
                          have q220 := Tropic.X.NF.powStep q5 q212 6 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨64, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨128, 0, 0⟩)
                            (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (Tropic.X.NF.powDouble _ q212 3 _ _ q217 q218) q219
                          have q221 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨128, 0, 0⟩) (⟨128, 0, 0⟩) (⟨16384, 0, 0⟩) q192 rfl
                          have q222 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨16384, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32768, 0, 0⟩) q192 rfl
                          have q223 := Tropic.X.NF.powStep q5 q212 14 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨16384, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5)
                            (⟨32768, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (Tropic.X.NF.powDouble _ q212 7 _ _ q220 q221) q222
                          have q224 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨32768, 0, 0⟩) (⟨32768, 0, 0⟩) (⟨1073741824, 0, 0⟩) q192 rfl
                          have q225 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1073741824, 0, 0⟩) (⟨1073741824, 0, 0⟩) (⟨1152921504606846976, 0, 0⟩) q192 rfl
                          have q226 := Tropic.X.NF.powDouble _ q212 30 _ _ (Tropic.X.NF.powDouble _ q212 15 _ _ q223 q224) q225
                          let q227 : (Hy ℝ) := 2 ^ 60
                          let q228 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1152921504606846976, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                          have q229 := Tropic.X.NF.powEnd q5 2 q227 60 q212 q228 rfl q213 q226
                          have q230 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1152921504606846976, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1152921504606846976, 0, 0⟩) q208 rfl
                          let q231 := q227 * q22
                          let q232 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1152921504606846976, 0, 0⟩) q204
                          have q233 := Tropic.X.NF.mul q5 q227 q22 q231 q228 q205 q232 rfl q229 q206 q230
                          have q234 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q204 (⟨0, 1152921504606846976, 0⟩) (⟨1152921504606846976, 0, 0⟩) rfl
                          have q235 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q87
                          have q236 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1152921504606846976, 0⟩) q204) q87 q232 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q87 q234 q235
                          have q237 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q14 q231) (Tropic.X.NF.atom q5 q14) q233 q236
                          have q238 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q14 q231) chunks_cast)
                          have q239 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q86 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q240 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
                          have q241 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q234 q239 q240
                          have q242 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q14 _ _ _ q237 q238) q241
                          have q243 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q86)
                          have q244 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q234 q243
                          have q246 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q86 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q256 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q14 q231) chunks_cast)
                          have q257 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 1152921504606846975⟩) (⟨0, 1152921504606846976, 0⟩) (⟨0, 1, 0⟩) q208 rfl
                          have q258 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q86
                          have q259 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 1152921504606846975⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1152921504606846975⟩) q258 rfl
                          let q260 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q204
                          let q261 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 1152921504606846975⟩) q86
                          have q262 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q260 q261
                          have q263 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q257 q259 q262
                          have q264 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q24 _ _ _ q237 q256) q263
                          have q266 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 1, 1152921504606846975⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1152921504606846975⟩) q258 rfl
                          let q267 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 1152921504606846975⟩) q86
                          have q269 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q86 (⟨0, 1, 1152921504606846975⟩) (⟨1, 0, 1152921504606846975⟩) rfl
                          have q270 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q260
                          have q271 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q5) q260 q261 q267 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q260 q269 q270
                          have q272 := Tropic.Op.aliasEq _ _ _ (Tropic.Op.powOne q5 q17)
                          have q273 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q97
                          have q274 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q273 rfl
                          let q275 := Tropic.Op.pow q5 q17 1
                          have q276 := Tropic.X.NF.scale q5 q17 q275 q98 q98 0 1 0 0 rfl q272 (Tropic.X.NF.atom q5 q17) q274
                          have q277 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q17 _ _ _ 1 2 q192
                          have q278 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q277 rfl
                          have q279 := Tropic.X.NF.mul _ _ _ _ _ _ _ (Tropic.Op.powSplit q5 q17 1 2) q276 (@Tropic.X.NF.mul q5 q17 q17 _ q98 q98 _ (@Tropic.Op.powTwo q5 q17) (Tropic.X.NF.atom q5 q17) (Tropic.X.NF.atom q5 q17) q194) q278
                          have q280 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q17 _ _ _ 2 3 q192
                          have q281 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q280 rfl
                          have q282 := Tropic.X.NF.mul _ _ _ _ _ _ _ (Tropic.Op.powSplit q5 q17 2 3) (@Tropic.X.NF.mul q5 q17 q17 _ q98 q98 _ (@Tropic.Op.powTwo q5 q17) (Tropic.X.NF.atom q5 q17) (Tropic.X.NF.atom q5 q17) q194) q279 q281
                          let q283 := q17 ^ 5
                          let q284 := Tropic.Op.sub q5 q15 q283
                          let q285 := Tropic.Op.mul q5 q283 q284
                          have q286 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q200 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q287 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q88
                          let q288 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q200
                          have q289 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q5) q88 q288 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q200) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q88 q286 q287
                          have q290 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q15 q283) (Tropic.X.NF.atom q5 q15) q282 q289
                          have q291 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q202 rfl
                          have q292 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q17 _ _ _ 5 q83
                          have q293 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q292 rfl
                          let q294 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 5) q82
                          have q295 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q294) q260
                          have q296 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q293 q291 q295
                          have q297 := Tropic.X.NF.mul _ _ _ q285 _ _ _ (@Eq.refl (Hy ℝ) q285) q282 q290 q296
                          have q298 := Tropic.Step.prod_right _ q283 _ q285 rfl (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q15 q283) height_cast)
                          have q299 := Tropic.X.D.good _ _ q24 _ _ _ q297 (Tropic.Step.of_zero _ _ true q298)
                          have q300 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q208 rfl
                          have q301 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q294
                          have q302 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q301 (@Eq.refl Bool true)
                          let q303 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 2, 0⟩) q294
                          have q304 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) q204) q303
                          have q305 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q300 q302 q304
                          have q306 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q15 _ _ _ 1 1 q192
                          have q307 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q306 rfl
                          have q308 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q5) q82
                          have q309 := @Cash.Proof.preR _ (Tropic.X.NF.setup q5) q17 _ _ _ 5 q308
                          have q310 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q309 rfl
                          let q311 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q15 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                          let q312 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q311
                          let q313 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q294
                          have q314 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q312 q313
                          have q315 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q307 q310 q314
                          have q316 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q292 rfl
                          have q317 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q202 rfl
                          have q318 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) q313 q205
                          have q319 := @Cash.Proof.mulR (Hy ℝ) (Tropic.X.NF.setup q5) q88 q288 q288 q313 q205 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q205 q313) q316 q317 q318
                          have q320 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q312 q205
                          have q321 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q294 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                          have q322 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q312 q205) q303
                          have q323 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q320 q321 q322
                          have q324 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q315 q319 q323
                          have q325 := @Iff.mp _ (Tropic.Good q5 false false q284) (Tropic.Op.eqSub q5 q15 q283) height_cast
                          have q326 := Tropic.Step.prod_left _ _ _ _ (@Eq.refl (Hy ℝ) (Tropic.Op.mul q5 q284 q284)) q325
                          have q327 := Tropic.X.D.good _ _ q24 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q290 q290 q324) (Tropic.Step.of_zero _ _ true q326)
                          have q328 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q294 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q329 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q311 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q330 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q204 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q331 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q329 q330 q240
                          have q332 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q331 q328 q240
                          have q333 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q204 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          let q334 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q311
                          have q335 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q334 q205
                          have q336 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q333 q335
                          let q337 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q334 q205
                          have q338 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q337
                          have q339 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q336 q328 q338
                          have q340 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q299 q305) (Tropic.X.D.negate _ _ _ _ _ q327 q332) q339
                          have q341 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q204 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q342 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q334
                          have q343 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q5) q334 q205 q260 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q334 q341 q342
                          have q345 := Tropic.X.NF.mul _ q15 q15 q24 _ _ _ rfl (Tropic.X.NF.atom q5 q15) (Tropic.X.NF.atom q5 q15) q307
                          have q346 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q311 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q355 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q192 rfl
                          have q359 := fun (q354 : ¬Tropic.Cmp q5 q29 q8 2) => have q356 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q213 q354) q355 :); have q357 := (Tropic.X.D.donePos _ _ _ _ q356
                            (Tropic.X.NF.one q5) :); (Tropic.Step.cmp_link q5 q10 q7 q8 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q357 :)
                          have q361 := fun (q353 : Tropic.Good q5 false false q227) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q359) q11 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 _ q227 59 rfl) q353)
                          have q366 := Tropic.X.D.good _ true q22 false _ _ (@Tropic.X.NF.mul q5 q283 q283 _ _ _ q205 rfl q282 q282 q203) (@Tropic.Step.square q5 q283 _ rfl)
                          have q367 := Tropic.X.D.good q5 true q231 false q22 q205 q206 (Tropic.X.D.donePos _ _ _ _ q366 q206)
                          have q368 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q367 q230) q233
                          have q369 := Tropic.X.D.good q5 true q275 false q17 q98 (Tropic.X.NF.atom q5 q17) (Cash.NSARules.nat_nonneg cols)
                          have q370 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q20 _ _ _ 2 1 q192
                          have q371 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q370 rfl
                          have q372 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q20 _ _ _ 1 1 q192
                          have q373 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q372 rfl
                          have q374 := Tropic.X.NF.powDouble _ q154 1 _ _ (Tropic.X.NF.powFirst q5 q154) q373
                          have q375 := Tropic.X.NF.powStep q5 q154 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ)
                            (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 (nat_lit 3) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) q374 q371
                          have q376 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q20 _ _ _ 3 3 q192
                          have q377 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q376 rfl
                          have q378 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q20 _ _ _ 6 6 q192
                          have q379 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q378 rfl
                          have q380 := Tropic.X.NF.powDouble _ q154 6 _ _ (Tropic.X.NF.powDouble _ q154 3 _ _ q375 q377) q379
                          have q381 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q20 _ _ _ 12 12 q192
                          have q382 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q381 rfl
                          have q383 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q20 _ _ _ 24 1 q192
                          have q384 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q383 rfl
                          let q385 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 (nat_lit 24) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                          let q386 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 (nat_lit 25) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                          have q387 := Tropic.X.NF.powStep q5 q154 24 q385 q386 (Tropic.X.NF.powDouble _ q154 12 _ _ q380 q382) q384
                          have q388 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q20 _ _ _ 25 25 q192
                          have q389 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q388 rfl
                          have q390 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q20 _ _ _ 50 50 q192
                          have q391 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q390 rfl
                          have q392 := Tropic.X.NF.powDouble _ q154 50 _ _ (Tropic.X.NF.powDouble _ q154 25 _ _ q387 q389) q391
                          let q393 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 (nat_lit 100) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                          let q394 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q393
                          have q395 := Tropic.X.NF.powEnd q5 q20 q21 100 q154 q394 rfl (Tropic.X.NF.atom q5 q20) q392
                          have q397 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q393 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q398 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q393 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q399 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q98
                          have q400 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q398 q399
                          have q401 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q17 q21) (Tropic.X.NF.atom q5 q17) q395 q400
                          have q402 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q17 q21) cols_cast)
                          have q403 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q97 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q404 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q398 q403 q240
                          have q405 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q17 _ _ _ q401 q402) q404
                          have q406 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q97)
                          have q407 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q398 q406
                          have q409 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q97 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q424 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q20 q23) base_cast)
                          have q425 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q152 q160 q240
                          have q426 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q20 _ _ _ q157 q424) q425
                          have q427 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q151 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q429 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q153)
                          have q430 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q152 q429
                          have q435 := fun (q423 : ¬Tropic.Cmp q5 q29 q20 q23) => have q428 := (Tropic.X.D.small q5 true q20 true q23 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q151) (Tropic.X.NF.atom q5 q23) q423 :);
                            have q431 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q428 q427) q426 q430 :); have q432 := (Tropic.X.D.doneNeg _ _ _ _ _ q431 (Tropic.X.NF.atom q5 q20) q161 :);
                            have q433 := (Tropic.Step.sign_zero q5 q20 (Cash.NSARules.nat_nonneg (SlackN 700000000)) q432 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q167) q47 q433 :)
                          have q436 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q27 8 q20 19367 rfl rfl) _ _ (Tropic.spot_intro q5 q27 12 q23 19367 rfl rfl) (Classical.byContradiction q435) q168 (Tropic.Mag.leftMark _ _ _ _ q31)
                          have q441 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q5 q27 14 q25 19367 rfl rfl) _ _ (Tropic.spot_intro q5 q27 16 q10 19367 rfl rfl) (Tropic.Step.cost_ub _ _ q64) q57 (Tropic.Mag.leftMark _ _ _ _ q31)
                          have q446 := And.right (And.right (And.right (Slack_growth 0)))
                          have q447 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 q26 q7)) (Tropic.Op.eqSub q5 q26 q7) q446
                          let q448 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                          have q449 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q448 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          let q450 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                          have q451 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q450)
                          have q452 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q449 q451
                          have q453 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q26 q7) (Tropic.X.NF.atom q5 q26) (Tropic.X.NF.atom q5 q7) q452
                          have q454 := Tropic.X.D.good _ _ q26 _ _ _ q453 (Tropic.Step.of_zero _ _ true q447)
                          have q455 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q450 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q456 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q455 q449 q240
                          have q457 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q448 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q459 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q450)
                          have q460 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q449 q459
                          have q462 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q450 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q465 := fun (q445 : ¬Tropic.Cmp q5 q29 q26 q7) => have q458 := (Tropic.X.D.small q5 true q26 true q7 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q448) (Tropic.X.NF.atom q5 q7) q445 :);
                            have q461 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q458 q457) (Tropic.X.D.negate _ _ _ _ _ q454 q456) q460 :); have q463 := (Tropic.X.D.doneNeg _ _ _ _ _ q461
                            (Tropic.X.NF.atom q5 q26) q462 :); (@Iff.mp (0 < q26) (¬Tropic.Good q5 true true q26) (Tropic.Op.ltNot q5 q34 q26) (@And.left _ _ (@Slack_growth _)) q463 :)
                          have q466 := @Nat.le_of_ble_eq_true (Nat.succ 0) 700000000 rfl
                          have q467 := @Iff.mp _ (¬Tropic.Cmp q5 q23 q26 q8) (@Iff.refl _) (Slack_gap q466)
                          have q468 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q27 19 q26 19367 rfl rfl) _ _ (Tropic.spot_intro q5 q27 20 q7 19367 rfl rfl) (Classical.byContradiction q465) (Tropic.Step.cmp_z _ _ _ _ q467)
                            (Tropic.Mag.leftMark _ _ _ _ q31)
                          have q469 := Tropic.checked q5 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19367 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19367 15)))) (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 19367 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19367 20)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19367 20)) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 19367 19)))))) 19367 rfl rfl
                          have q472 := fun (q1 : ¬cols * q2 ≤ Clock.q c) => have q116 := (fun (q114 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q105 q12)) => q1 (@Iff.mpr _ _ (@Tropic.X.Map.weak q5 _ _ _ _)
                            (@Tropic.Step.sign_cover q5 _ q114)) :); have q117 := (Tropic.X.D.good _ _ q12 _ _ _ q113 (Classical.byContradiction q116) :); have q124 := (fun (q67 : ¬Tropic.Cmp q5 q29 q12 q19) =>
                            have q102 := (Tropic.X.D.small q5 true q12 true q19 q100 q101 q67 :); have q104 := (Tropic.X.D.negate q5 true q12 q100 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q99) q102 q103 :);
                            have q121 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q104 q117 q120) (Tropic.X.NF.atom q5 q12) q110 :); have q122 := (Tropic.Step.sign_zero q5 q12 (Cash.NSARules.nat_nonneg
                            (Clock.q c)) q121 :); (Tropic.Step.cmp_link _ q29 _ _ (Tropic.Step.cost_ub _ _ q80) q71 q122 :) :); have q135 := (fun (q66 : Tropic.Good q5 false false q14) =>
                            have q128 := (Tropic.Step.prod_sign q5 q14 q15 q16 rfl true false (Tropic.Step.of_zero q5 q14 true q66) (Cash.NSARules.nat_nonneg height) :); have q129 := (Tropic.X.D.good q5 true q18 true q16 q90 q91 q128 :);
                            have q132 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q129 q130) q94 q131 :); have q133 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q127 q94) q132 :); (Tropic.Step.cmp_link _ _ _ _
                            (Classical.byContradiction q124) q125 (Tropic.Step.prod_right q5 q17 q18 q19 rfl q133) :) :); have q142 := (fun (q136 : Tropic.Good q5 false false q15) =>
                            have q137 := (Tropic.Step.prod_sign q5 q14 q15 q16 rfl false true (Cash.NSARules.nat_nonneg chunks) (Tropic.Step.of_zero q5 q15 true q136) :); have q138 := (Tropic.X.D.good q5 true q18 true q16 q90 q91 q137 :);
                            have q139 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q138 q130) q94 q131 :); have q140 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q127 q94) q139 :); (Tropic.Step.cmp_link _ _ _ _
                            (Classical.byContradiction q124) q125 (Tropic.Step.prod_right q5 q17 q18 q19 rfl q140) :) :); have q143 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q27 1 q14 19367 rfl rfl) _ _
                            (Tropic.spot_intro q5 q27 2 q15 19367 rfl rfl) _ _ (Tropic.spot_intro q5 q27 3 q16 19367 rfl rfl) (@Eq.refl (Hy ℝ) q16) (Tropic.Step.prod_nz q5 q14 q15 q16 rfl q135 q142) :);
                            have q144 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q30 _ q143) 2 :); have q145 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q124) q125 :); have q146 := (Tropic.Mag.ofMul _ _ _ _
                            (Tropic.spot_intro q5 q27 4 q17 19367 rfl rfl) _ _ (Tropic.spot_intro q5 q27 5 q18 19367 rfl rfl) _ _ (Tropic.spot_intro q5 q27 6 q19 19367 rfl rfl) (@Eq.refl (Hy ℝ) q19) q145 :);
                            have q147 := (Tropic.Mag.ofUnit q5 q27 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19367 4)) (Tropic.Pack.spot (Nat.pow 19367 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 19367 6)))) q146 :); have q149 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q147 2) _ q148 :); have q174 := (fun (q172 : Tropic.Good q5 false false q17) => Tropic.Step.cmp_link _ _ _ _
                            (Classical.byContradiction q124) q125 (Tropic.Step.prod_left q5 q17 q18 q19 rfl q172) :); have q175 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q27 4 q17 19367 rfl rfl) _ _
                            (Tropic.spot_intro q5 q27 10 q22 19367 rfl rfl) _ rfl q174 :); have q176 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q30 _ q175) 3 :); have q177 := (Tropic.Mag.plus _ _ _ _ q176 _
                            (Tropic.Mag.times _ _ _ _ q44 3200) :); have q178 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q144 _ q149) _ (Tropic.Mag.plus _ _ _ _ q171 _ q177) :); have q179 := (Tropic.Mag.ofUnit _ _ q30 _
                            (@Tropic.Mag.negUnit q5 q27 _ (@Tropic.Mag.ofMul q5 q27 q15 _ (Tropic.spot_intro q5 q27 2 q15 19367 rfl rfl) q15 _ (Tropic.spot_intro q5 q27 2 q15 19367 rfl rfl) q24 _
                            (@Tropic.spot_intro q5 q27 13 q24 19367 rfl rfl) rfl (@Tropic.Step.prod_nz q5 q15 q15 q24 rfl q142 q142))) :); have q180 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q27 q30 _ q49 3200) _ q179 :);
                            have q185 := (fun (q181 : ¬Tropic.Cmp q5 q29 q18 q16) => have q182 := (Tropic.X.D.small q5 false q18 false q16 q90 q91 q181 :); have q183 := (Tropic.Step.prod_right q5 q17 q18 q19 rfl
                            (Tropic.X.D.donePos _ _ _ _ q182 q94) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q124) q125 q183 :) :); have q188 := (fun (q186 : Tropic.Good q5 false false q18) => Tropic.Step.cmp_link _ _ _ _
                            (Classical.byContradiction q124) q125 (Tropic.Step.prod_right q5 q17 q18 q19 rfl q186) :); have q189 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q27 5 q18 19367 rfl rfl) _ _
                            (Tropic.spot_intro q5 q27 3 q16 19367 rfl rfl) (Classical.byContradiction q185) q188 (Tropic.Mag.leftMark _ _ _ _ q31) :); have q190 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q189 2) _
                            (@Tropic.Mag.times q5 q27 q30 _ (@Tropic.Mag.weak q5 q27 q30 q29 q12 _ (@Tropic.spot_intro q5 q27 7 q12 19367 rfl rfl) q19 _ (Tropic.spot_intro q5 q27 6 q19 19367 rfl rfl) (Classical.byContradiction q124) q125
                            (Tropic.Mag.leftMark _ _ _ _ q31)) 2) :); have q253 := (fun (q191 : ¬Tropic.Cmp q5 q29 q14 q22) => have q207 := (Tropic.X.D.small q5 true q14 true q22 q205 q206 q191 :); have q245 := (Tropic.X.D.plus _ _ _ _ _ _
                            (Tropic.X.D.scale _ _ _ _ _ _ _ _ q207 q209) q242 q244 :); have q247 := (Tropic.X.D.doneNeg _ _ _ _ _ q245 (Tropic.X.NF.atom q5 q14) q246 :); have q248 := (Tropic.Step.prod_sign q5 q14 q15 q16 rfl true false q247
                            (Cash.NSARules.nat_nonneg height) :); have q249 := (Tropic.X.D.good q5 true q18 true q16 q90 q91 q248 :); have q250 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q249 q130) q94 q131 :);
                            have q251 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q127 q94) q250 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q124) q125 (Tropic.Step.prod_right q5 q17 q18 q19 rfl q251) :) :);
                            have q254 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q27 1 q14 19367 rfl rfl) _ _ (Tropic.spot_intro q5 q27 10 q22 19367 rfl rfl) (Classical.byContradiction q253) q135
                            (Tropic.Mag.leftMark _ _ _ _ q31) :); have q349 := (fun (q255 : ¬Tropic.Cmp q5 q29 q24 q14) => have q265 := (Tropic.X.D.small q5 true q24 true q14 q87 (Tropic.X.NF.atom q5 q14) q255 :);
                            have q268 := (Tropic.X.D.scale q5 true q24 true 1 1152921504606846975 q87 q267 q265 q266 :); have q344 := (Tropic.X.D.plus q5 true q24 q260 q337 q334 (Tropic.X.D.plus _ _ _ _ _ _ q268 q264 q271) q340 q343 :);
                            have q347 := (Tropic.Step.sign_zero _ _ (Tropic.Step.square q5 q15 q24 rfl) (Tropic.X.D.doneNeg _ _ _ _ _ q344 q345 q346) :); (Tropic.Step.prod_nz q5 q15 q15 q24 (@Eq.refl (Hy ℝ) q24) q142 q142 q347 :) :);
                            have q350 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q27 13 q24 19367 rfl rfl) _ _ (Tropic.spot_intro q5 q27 1 q14 19367 rfl rfl) (Classical.byContradiction q349)
                            (Tropic.Step.prod_nz q5 q15 q15 q24 rfl q142 q142) (Tropic.Mag.leftMark _ _ _ _ q31) :); have q351 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q254 3) _ q350 :); have q365 := (fun
                            (q362 : Tropic.Good q5 false false q22) => have q363 := (Tropic.Step.prod_left q5 q17 q18 q19 rfl (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 q17 q22 9 rfl) q362) :); (Tropic.Step.cmp_link _ _ _ _
                            (Classical.byContradiction q124) q125 q363 :) :); have q421 := (fun (q352 : ¬Tropic.Cmp q5 q29 q17 q21) => have q396 := (Tropic.X.D.small q5 true q17 true q21 q394 q395 q352 :);
                            have q408 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q396 q397) q405 q407 :); have q410 := (Tropic.X.D.doneNeg _ _ _ _ _ q408 (Tropic.X.NF.atom q5 q17) q409 :);
                            have q411 := (Tropic.X.D.good _ _ q275 _ _ q98 (Tropic.X.NF.atom q5 q17) q410 :); have q412 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q411 q403) q276 q409 :);
                            have q413 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q369 q276) q412 :); have q414 := (Tropic.Step.prod_left _ _ _ _ (Tropic.Op.powSplit q5 q17 1 2) q413 :);
                            have q415 := (Tropic.Step.prod_right _ _ _ _ (Tropic.Op.powSplit q5 q17 2 3) q414 :); have q416 := (Tropic.Step.prod_left _ _ q283 (Tropic.Op.mul q5 q283 q283) rfl q415 :);
                            have q417 := (Tropic.X.D.good _ _ q22 _ _ _ (@Tropic.X.NF.mul q5 q283 q283 _ _ _ q205 rfl q282 q282 q203) (Tropic.Step.of_zero _ _ true q416) :); have q418 := (Tropic.X.D.doneNeg _ _ _ _ _
                            (Tropic.X.D.negate _ _ _ _ _ q417 q330) q206 q341 :); have q419 := (Tropic.Step.prod_sign q5 q227 q22 q231 rfl false true (Tropic.Step.pow_even q5 2 q227 30 rfl) q418 :);
                            (Tropic.Step.prod_nz q5 q227 q22 q231 rfl q361 q365 (Tropic.Step.sign_zero _ _ q368 q419) :) :); have q422 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q27 4 q17 19367 rfl rfl) _ _
                            (Tropic.spot_intro q5 q27 9 q21 19367 rfl rfl) (Classical.byContradiction q421) q174 (Tropic.Mag.leftMark _ _ _ _ q31) :); have q437 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q422 32) _
                            (Tropic.Mag.times _ _ _ _ q436 3200) :); have q438 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q180 _ q190) _ (Tropic.Mag.plus _ _ _ _ q351 _ q437) :); have q439 := (Tropic.Mag.forceMark _ _ _ _ _
                            (Tropic.spot_intro q5 q27 0 q13 19367 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q178 _ q438) (@Tropic.checked q5 q27 _ 19367 rfl (@Eq.refl Bool true)) :); have q440 := (Tropic.Mag.weak _ _ _ _ _ _
                            (Tropic.spot_intro q5 q27 16 q10 19367 rfl rfl) _ _ (Tropic.spot_intro q5 q27 15 q8 19367 rfl rfl) large q65 q439 :); have q442 := (Tropic.Mag.plus _ _ _ _ q52 _ (Tropic.Mag.plus _ _ _ _ q440 _ q441) :);
                            have q443 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q27 14 q25 19367 rfl rfl) _ q442 (@Tropic.checked q5 q27 _ 19367 rfl (@Eq.refl Bool true)) :); have q444 := (Tropic.Mag.weak _ _ _ _ _ _
                            (Tropic.spot_intro q5 q27 20 q7 19367 rfl rfl) _ _ (Tropic.spot_intro q5 q27 15 q8 19367 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q443 :); have q470 := (Tropic.Mag.forceOut _ _ _ _ _ _
                            (Tropic.spot_intro q5 q27 15 q8 19367 rfl rfl) _ _ (Tropic.spot_intro q5 q27 19 q26 19367 rfl rfl) q467 q11 _ (Tropic.Mag.plus _ _ _ _ q444 _ q468) q469 :); have q471 := (Tropic.Mag.joinOut _ _ _ _
                            (Tropic.Mag.joinOut _ _ _ _ q41 q51) q470 :); (Tropic.Mag.finish _ _ q471 :)
                          exact Classical.byContradiction q472)
  · rw [← hnatCast_le (α:=ℝ)]; push_cast
    rw [← mul_assoc (cols:ℝˢ), show (cols:ℝˢ)*chunks = 2^60*steps from by
      rw [chunks_cast, steps_cast]; ring, mul_right_comm ((2:ℝˢ)^60), ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by (set_option backward.isDefEq.respectTransparency false in
                                            have q2 := fun (q1 : @Not (@LE.le (Hy ℝ) _ 0 (hnatCast steps))) => q1 (trop_hnatCast steps)
                                            exact Classical.byContradiction q2)); linarith only [show (1:ℝˢ) ≤ height by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                          have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                          let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                                                                          let q4 := Q 509999999
                                                                                                                          let q5 := Slack 700000000
                                                                                                                          let q6 := Tropic.Step.one q3
                                                                                                                          have q7 := @Iff.mp _ (¬Tropic.Cmp q3 q4 q5 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                                                                                          have q8 := @Nat.le_of_ble_eq_true (Nat.succ 509999999) 510000000 rfl
                                                                                                                          have q9 := @Iff.mp _ (¬Tropic.Cmp q3 q4 (Q 510000000) q6) (@Iff.refl _) (Q_gap q8)
                                                                                                                          have q10 := Tropic.Step.cmp_link q3 (Scale.v ledgerD) (Q 510000000) q6 (@And.right _ _ (@QS_cmp _))
                                                                                                                            (Tropic.Step.cmp_z _ _ _ _ q9)
                                                                                                                          let q11 : (Hy ℝ) := hnatCast cols ^ 5
                                                                                                                          let q12 : (Hy ℝ) := hnatCast base ^ 100
                                                                                                                          let q13 : (Tropic.Basis q3) := { base := 3023, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q6) fun h => q5) (Tropic.fork q3 2 (fun h => hnatCast cols) (Tropic.fork q3 3 (fun h => q11) fun h => hnatCast base))) (Tropic.fork q3 7
                                                                                                                            (Tropic.fork q3 5 (fun h => q12) (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 (hnatCast cols) q12) fun h =>
                                                                                                                            Tropic.Op.sub q3 (hnatCast base) q5)) (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 q6 (hnatCast height))
                                                                                                                            (Tropic.fork q3 9 (fun h => hnatCast height) fun h => Tropic.Op.sub q3 (hnatCast height) q11))) }
                                                                                                                          have q14 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q3 q13 0 q6 3023 rfl rfl)
                                                                                                                          have q15 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q4 _ q14) 499
                                                                                                                          have q16 := Tropic.spot_intro q3 q13 2 (hnatCast cols) 3023 rfl rfl
                                                                                                                          let q18 := Tropic.Step.two q3
                                                                                                                          have q19 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzNeg q3 q13 _ (@Tropic.Lin.radd q3 q13 _ _
                                                                                                                            (@Tropic.spot_intro q3 q13 6 _ 3023 rfl rfl) q12 _ (Tropic.spot_intro q3 q13 5 q12 3023 rfl rfl) _ _ q16
                                                                                                                            (@Tropic.Op.subRow q3 _ q12)))
                                                                                                                          have q20 := Tropic.spot_intro q3 q13 6 (Tropic.Op.sub q3 (hnatCast cols) q12) 3023 rfl rfl
                                                                                                                          have q21 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q3 _ q12) cols_cast)
                                                                                                                          have q25 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzNeg q3 q13 _ (@Tropic.Lin.radd q3 q13 _ _
                                                                                                                            (@Tropic.spot_intro q3 q13 7 _ 3023 rfl rfl) q5 _ (Tropic.spot_intro q3 q13 1 q5 3023 rfl rfl) _ _
                                                                                                                            (@Tropic.spot_intro q3 q13 4 _ 3023 rfl rfl) (@Tropic.Op.subRow q3 _ q5)))
                                                                                                                          have q26 := Tropic.spot_intro q3 q13 4 (hnatCast base) 3023 rfl rfl
                                                                                                                          have q27 := Tropic.spot_intro q3 q13 7 (Tropic.Op.sub q3 (hnatCast base) q5) 3023 rfl rfl
                                                                                                                          have q28 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q3 _ q5) base_cast)
                                                                                                                          have q31 := fun (q24 : ¬Tropic.Cmp q3 q18 q5 (hnatCast base)) => have q29 := (Tropic.Lin.plus _ _ _ _
                                                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3023 4))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q26 q24)
                                                                                                                            (Tropic.Pack.spot (Nat.pow 3023 7)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q27 q28) :);
                                                                                                                            (Tropic.Lin.finish q3 q13 true q5 true (Tropic.Pack.spot (Nat.pow 3023 1))
                                                                                                                               (Tropic.spot_intro q3 q13 1 q5 3023 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3023 7)) (Tropic.Pack.spot (Nat.pow 3023 1))) (Tropic.Pack.swap
                                                                                                                               (Tropic.Pack.spot (Nat.pow 3023 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3023 4)))
                                                                                                                               (Tropic.Pack.spot (Nat.pow 3023 7)))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q29) 0
                                                                                                                               (@Tropic.checked q3 q13 _ 3023 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q3 _ q5) (@And.left _ _
                                                                                                                            (@Slack_growth _))) :)
                                                                                                                          have q34 := fun (q32 : Tropic.Good q3 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q3 true true q5)
                                                                                                                            (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q5) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q3 q5 true q32)
                                                                                                                          have q36 := fun (q23 : Tropic.Good q3 true true q12) => Tropic.Step.cmp_link _ _ _ _
                                                                                                                            (Classical.byContradiction q31) q34 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q3 _ q12 99 rfl)
                                                                                                                            (@Tropic.Step.sign_zero q3 q12 (@Tropic.Step.pow_even q3 _ q12 50 rfl) q23))
                                                                                                                          have q38 := fun (q17 : ¬Tropic.Cmp q3 q18 q12 (hnatCast cols)) => have q22 := (Tropic.Lin.plus _ _ _ _
                                                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3023 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q16 q17)
                                                                                                                            (Tropic.Pack.spot (Nat.pow 3023 6)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q20 q21) :);
                                                                                                                            (Tropic.Lin.finish q3 q13 true q12 true (Tropic.Pack.spot (Nat.pow 3023 5))
                                                                                                                               (Tropic.spot_intro q3 q13 5 q12 3023 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3023 6)) (Tropic.Pack.spot (Nat.pow 3023 5))) (Tropic.Pack.swap
                                                                                                                               (Tropic.Pack.spot (Nat.pow 3023 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3023 2)))
                                                                                                                               (Tropic.Pack.spot (Nat.pow 3023 6)))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q22) 0
                                                                                                                               (@Tropic.checked q3 q13 _ 3023 rfl rfl) q36 :)
                                                                                                                          have q41 := fun (q39 : Tropic.Good q3 false false q12) => Tropic.Step.cmp_link _ _ _ _
                                                                                                                            (Classical.byContradiction q31) q34 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q3 _ q12 99 rfl) q39)
                                                                                                                          have q42 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q41
                                                                                                                          have q43 := Tropic.Mag.ofPow _ _ _ _ q16 _ _ (Tropic.spot_intro q3 q13 3 q11 3023 rfl rfl) _ rfl q42
                                                                                                                          have q44 := Tropic.Mag.ofUnit _ _ q4 _ (Tropic.Mag.negUnit _ _ _ q43)
                                                                                                                          have q45 := Tropic.Mag.ofUnit _ _ q4 _ (@Tropic.Mag.negUnit q3 q13 _ (@Tropic.Mag.ofPow q3 q13 _ _ q26 q12 _
                                                                                                                            (Tropic.spot_intro q3 q13 5 q12 3023 rfl rfl) 100 rfl (@Tropic.Step.cmp_link q3 q18 q5 _
                                                                                                                            (Classical.byContradiction q31) q34)))
                                                                                                                          have q46 := Tropic.Mag.plus _ _ _ _ q44 _ (Tropic.Mag.times _ _ _ _ q45 5)
                                                                                                                          have q47 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q3 q13 q4 _ (@Tropic.Mag.strong q3 q13 q4 q4 q6 _
                                                                                                                            (Tropic.spot_intro q3 q13 0 q6 3023 rfl rfl) q5 _ (Tropic.spot_intro q3 q13 1 q5 3023 rfl rfl) q7 q10) 499) _
                                                                                                                            (@Tropic.Mag.times q3 q13 q4 _ (@Tropic.Mag.weak q3 q13 q4 q18 q5 _
                                                                                                                            (Tropic.spot_intro q3 q13 1 q5 3023 rfl rfl) _ _ q26 (Classical.byContradiction q31) q34
                                                                                                                            (@Tropic.Mag.twoMark q3 q4)) 500)
                                                                                                                          have q49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q13 _ (@Tropic.Lin.radd q3 q13 _ _
                                                                                                                            (@Tropic.spot_intro q3 q13 8 _ 3023 rfl rfl) _ _ (@Tropic.spot_intro q3 q13 9 _ 3023 rfl rfl) q6 _
                                                                                                                            (Tropic.spot_intro q3 q13 0 q6 3023 rfl rfl) (@Tropic.Op.subRow q3 q6 _))) _ (@Tropic.Lin.rzNeg q3 q13 _
                                                                                                                            (@Tropic.Lin.radd q3 q13 _ _ (@Tropic.spot_intro q3 q13 10 _ 3023 rfl rfl) q11 _
                                                                                                                            (Tropic.spot_intro q3 q13 3 q11 3023 rfl rfl) _ _ (@Tropic.spot_intro q3 q13 9 _ 3023 rfl rfl)
                                                                                                                            (@Tropic.Op.subRow q3 _ q11)))
                                                                                                                          have q56 := Tropic.spot_intro q3 q13 10 (Tropic.Op.sub q3 (hnatCast height) q11) 3023 rfl rfl
                                                                                                                          have q57 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q3 _ q11) height_cast)
                                                                                                                          have q60 := Tropic.Step.pow_zero_link q3 (hnatCast cols) q11 4 rfl
                                                                                                                          have q61 := Tropic.Step.pow_odd q3 (hnatCast cols) q11 2 rfl false
                                                                                                                          have q65 := fun (q59 : Tropic.Good q3 true true q11) => have q62 := (Tropic.Step.sign_zero _ _ (Iff.mpr q61
                                                                                                                            (trop_hnatCast cols)) q59 :); have q63 := (@Iff.mp (Tropic.Good q3 false false q11) (Tropic.Good q3 false false
                                                                                                                            (hnatCast cols)) q60 q62 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q41 q63 :)
                                                                                                                          have q70 := fun (q68 : Tropic.Good q3 false false q11) => Tropic.Step.cmp_link _ _ _ _
                                                                                                                            (Classical.byContradiction q38) q41 (@Iff.mp _ _ q60 q68)
                                                                                                                          have q75 := fun (q1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ 1 (hnatCast height))) => have q54 := (fun
                                                                                                                            (q52 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 q6 (hnatCast height))) => q1 (@Iff.mpr _ _
                                                                                                                            (@Tropic.Op.leSub q3 q6 _) (@Tropic.Step.sign_cover q3 _ q52)) :); have q55 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _
                                                                                                                            (@Tropic.spot_intro q3 q13 8 _ 3023 rfl rfl) (Classical.byContradiction q54) :);
                                                                                                                            have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 3023 8)) q55 (Tropic.Pack.spot (Nat.pow 3023 10))
                                                                                                                            (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q56 q57) :); have q67 := (fun (q48 : ¬Tropic.Cmp q3 q18 q11 q6) =>
                                                                                                                            have q50 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q3 q13 0 q6 3023 rfl rfl) q48 :);
                                                                                                                            have q51 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q49) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                            (Nat.pow 3023 0))) q50 :); (Tropic.Lin.finish q3 q13 true q11 true (Tropic.Pack.spot (Nat.pow 3023 3))
                                                                                                                            (Tropic.spot_intro q3 q13 3 q11 3023 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3023 8)) (Tropic.Pack.spot
                                                                                                                            (Nat.pow 3023 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3023 0))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3023 10)) (Tropic.Pack.spot (Nat.pow 3023 3))) (Tropic.Pack.swap
                                                                                                                            (Tropic.Pack.spot (Nat.pow 3023 9)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3023 0)))) (Tropic.Pack.plus
                                                                                                                            (Tropic.Pack.spot (Nat.pow 3023 8)) (Tropic.Pack.spot (Nat.pow 3023 10)))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q58) 0
                                                                                                                            (@Tropic.checked q3 q13 _ 3023 rfl rfl) q65 :) :); have q71 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                                            (Tropic.spot_intro q3 q13 3 q11 3023 rfl rfl) _ _ (Tropic.spot_intro q3 q13 0 q6 3023 rfl rfl)
                                                                                                                            (Classical.byContradiction q67) q70 (Tropic.Mag.twoMark q3 q4) :); have q72 := (Tropic.Mag.plus _ _ _ _
                                                                                                                            (@Tropic.Mag.times q3 q13 q4 _ (@Tropic.Mag.weak q3 q13 q4 q18 q12 _
                                                                                                                            (Tropic.spot_intro q3 q13 5 q12 3023 rfl rfl) _ _ q16 (Classical.byContradiction q38) q41
                                                                                                                            (@Tropic.Mag.twoMark q3 q4)) 5) _ q71 :); have q73 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q15 _ q46) _
                                                                                                                            (Tropic.Mag.plus _ _ _ _ q47 _ q72) :); have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                                            (@Tropic.spot_intro _ _ 0 _ 3023 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 3023 rfl rfl) q7 q10 _ q73
                                                                                                                            (@Tropic.checked q3 q13 _ 3023 rfl rfl) :); (Tropic.Mag.finish _ _ q74 :)
                                                                                                                          exact Classical.byContradiction q75)]
