-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Clock
public import OAI.NumberTheory.EllipticRank.SAM.Balance
public import OAI.NumberTheory.RankCircuits.NSA.Step
import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale}

variable (c : Clock G)
open scoped Clock
variable {n : ℕˢ}

theorem descend (f : ℕˢ → G.R) (hn : (n : ℝˢ) ≼ₐ[(c.q : ℝˢ)] 1)
    (step : ∀ i < n, f (i+1) ≤ₐ[c.d] f i) (lf : Legal f) :
    f n ≤ₐ[c.d] f 0 := by
  have := Scale.small_hFin (G:=G) (n:=n) (by (set_option backward.isDefEq.respectTransparency false in
                                              have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                              let q4 := Tropic.Step.one q3
                                              have q7 := @Iff.mp _ (¬Tropic.Cmp q3 (hnatCast (Clock.q c)) (Scale.v G) q4) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
                                              have q8 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v G) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Scale.v G)) fun h =>
                                                hnatCast n) }) 1 (Scale.v G) 7 rfl rfl
                                              have q9 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v G) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Scale.v G)) fun h =>
                                                hnatCast n) }) 2 (Tropic.Step.cost q3 (Scale.v G)) 7 rfl rfl
                                              have q10 := Tropic.Mag.twoMark q3 (Tropic.Mag.join q3 (hnatCast (Clock.q c)) (Scale.v G))
                                              have q11 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q3) _ _ q8 _ _ q9 (Tropic.Step.cost_lb q3 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q7) q10
                                              have q12 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 _ _ _ _ (@Tropic.spot_intro q3 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q3 _ _ _ (@Tropic.Mag.rootMark q3 _))) _ q11
                                              have q13 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ (@Tropic.spot_intro q3 _ 0 q4 7 rfl rfl))) _ q12
                                              have q14 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v G) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Scale.v G)) fun h =>
                                                hnatCast n) }) 0 q4 7 rfl rfl
                                              have q15 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v G) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Scale.v G)) fun h =>
                                                hnatCast n) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                                              have q17 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v G) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Scale.v G)) fun h =>
                                                hnatCast n) }) 3 (hnatCast n) 7 rfl rfl
                                              have q18 := Tropic.Mag.rootMark q3 (Tropic.Mag.join q3 (hnatCast (Clock.q c)) (Scale.v G))
                                              have q20 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v G) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Scale.v G)) fun h =>
                                                hnatCast n) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
                                              have q23 := fun (q1 : ¬Scale.Mod G (hnatCast n)) => have q5 := (Tropic.Step.cmp_z q3 (Scale.v G) (hnatCast n) q4 q1 :); have q6 := (Tropic.Step.cmp_link q3 (hnatCast (Clock.q c))
                                                (hnatCast n) q4 hn q5 :); have q16 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q8 q7 q6 _ q13 q15 :); have q19 := (Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ q14 hn q5
                                                (Tropic.Mag.leftMark _ _ _ _ q18) :); have q21 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q17 q1 q6 _ q19 q20 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q16 q21) :)
                                              exact Classical.byContradiction q23))
  suffices f n - f 0 ≤ₐ[c.d] 0 by (set_option backward.isDefEq.respectTransparency false in
                                   have q3 := @Scale.instIsStrictOrderedRingR G
                                   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
                                   let q5 := f n - f 0
                                   let q6 := max q5 0
                                   let q7 := Tropic.Step.zero q4
                                   let q8 := Tropic.Op.sub q4 q6 q7
                                   let q9 : (Tropic.Basis q4) := { base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => max (q5 - 0) 0) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q6) fun h => q8))
                                                                     (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 q6 q5) fun h => q5) (Tropic.fork q4 6 (fun h => q7) (Tropic.fork q4 7 (fun h => q5 - 0) fun h =>
                                     Tropic.Op.sub q4 (max (q5 - 0) 0) (q5 - 0)))) }
                                   have q10 := Tropic.spot_intro q4 q9 4 (Tropic.Op.sub q4 q6 q5) 17 rfl rfl
                                   have q11 := Tropic.Lin.radd _ _ _ _ q10 _ _ (Tropic.spot_intro q4 q9 5 q5 17 rfl rfl) _ _ (Tropic.spot_intro q4 q9 2 q6 17 rfl rfl) (Tropic.Op.subRow q4 q6 q5)
                                   have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q9 3 q8 17 rfl rfl) _ _ (Tropic.spot_intro q4 q9 6 q7 17 rfl rfl) _ _ (Tropic.spot_intro q4 q9 2 q6 17 rfl rfl) (Tropic.Op.subRow q4 q6 q7)
                                   have q13 := Tropic.Lin.rzPlus _ _ _ q11 _ (Tropic.Lin.rzNeg _ _ _ q12)
                                   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q9 7 (q5 - 0) 17 rfl rfl) _ _ (Tropic.spot_intro q4 q9 6 q7 17 rfl rfl) _ _ (Tropic.spot_intro q4 q9 5 q5 17 rfl rfl) (Tropic.Op.subRow q4 q5 q7)
                                   have q15 := Tropic.Lin.rzPlus _ _ _ q14 _ (@Tropic.Lin.rzNeg q4 q9 _ (@Tropic.Lin.radd q4 q9 _ _ (@Tropic.spot_intro q4 q9 8 _ 17 rfl rfl) _ _ (Tropic.spot_intro q4 q9 7 (q5 - 0) 17 rfl rfl) _ _
                                     (@Tropic.spot_intro q4 q9 0 _ 17 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
                                   have q16 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q13 _ q15)
                                   let q19 := Tropic.Step.two q4
                                   have q23 := Tropic.Lin.ofGood _ _ false q6 false _ _ (Tropic.spot_intro q4 q9 6 q7 17 rfl rfl) rfl
                                   have q27 := Tropic.checked q4 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 6)))
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                     (Nat.pow 17 2)) 1))) 17 rfl rfl
                                   have q35 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q4 q9 8 _ 17 rfl rfl) (Tropic.Op.maxX q4 (q5 - 0) q7)
                                   have q45 := Tropic.spot_intro q4 q9 1 (Tropic.Step.one q4) 17 rfl rfl
                                   have q46 := Tropic.Mag.rootMark q4 (Scale.res G (hnatCast (Clock.q c)))
                                   have q49 := Tropic.spot_intro q4 q9 0 (max (q5 - 0) 0) 17 rfl rfl
                                   have q50 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.res G (hnatCast (Clock.q c))) (Tropic.Step.one q4) (max (q5 - 0) 0)) (@Iff.refl _) this
                                   have q51 := Tropic.checked q4 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))))) 17 rfl rfl
                                   have q53 := fun (q1 : ¬AlmostLE (Clock.d c) (f n) (f 0)) => have q21 := (fun (q20 : ¬Tropic.Cmp q4 (Scale.res G (hnatCast (Clock.q c))) (Tropic.Step.one q4) q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q20) :);
                                     have q22 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) (@Tropic.Step.cmp_z q4 _ _ _ (@Iff.mp _ _ (@Iff.refl _) this)) :); have q29 := (fun (q18 : ¬Tropic.Cmp q4 q19 q6 q8) =>
                                     have q24 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q9 3 q8 17 rfl rfl) q18 :); have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 6)) q23 (Tropic.Pack.spot
                                     (Nat.pow 17 3)) q24 :); have q26 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q9 _ q6 _ (Tropic.Lin.rzNeg _ _ _ q12)) _ q25 :); (Tropic.Lin.finish q4 q9 false q6 false (Tropic.Pack.spot
                                     (Nat.pow 17 2)) (Tropic.spot_intro q4 q9 2 q6 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 6)))
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 3)))) q26 0 q27 q22 :) :); have q31 := (fun
                                     (q17 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 q6 q5)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q22 (Tropic.Op.maxComp q4 q5 q7 q17) :);
                                     have q32 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q31) :); have q33 := (Tropic.Lin.plus _ _ _ _ _ q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))
                                     (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q10 q32) :); have q40 := (fun (q37 : Tropic.Good q4 true true q8) => have q38 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.maxY q4 q5 q7) q37 :);
                                     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q22 q38 :) :); have q42 := (fun (q2 : ¬Tropic.Promo q4 true q8 (max (q5 - 0) 0)) => have q34 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                     (@Tropic.spot_intro q4 q9 0 _ 17 rfl rfl) q2 :); have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) q34 (Tropic.Pack.spot (Nat.pow 17 8)) q35 :);
                                     (Tropic.Lin.finish q4 q9 true q8 true (Tropic.Pack.spot (Nat.pow 17 3)) (@Tropic.spot_intro q4 _ 3 q8 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8))
                                     (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 17 0))) (Tropic.Pack.spot (Nat.pow 17 8)))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q36) 0 (@Tropic.checked q4 q9 _ 17 rfl rfl) q40 :) :); have q43 := (Tropic.Step.promo_cmp _ _ _ _
                                     (Classical.byContradiction q42) :); have q44 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q22 :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _ q45 _ _
                                     (Tropic.spot_intro q4 q9 2 q6 17 rfl rfl) (Classical.byContradiction q21) (@Tropic.Step.cmp_z q4 _ _ _ (@Iff.mp _ _ (@Iff.refl _) this)) q46 :); have q48 := (Tropic.Mag.plus _ _ _ _ q47 _
                                     (@Tropic.Mag.plus q4 q9 _ _ (@Tropic.Mag.weak q4 q9 _ q19 q6 _ (Tropic.spot_intro q4 q9 2 q6 17 rfl rfl) q8 _ (Tropic.spot_intro q4 q9 3 q8 17 rfl rfl) (Classical.byContradiction q29) q22
                                     (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q9 _ q19 q8 _ (Tropic.spot_intro q4 q9 3 q8 17 rfl rfl) _ _ (@Tropic.spot_intro q4 q9 0 _ 17 rfl rfl) q43 q44 (@Tropic.Mag.twoMark q4 _))) :);
                                     have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ q49 _ _ q45 q50 (Tropic.Step.cmp_link _ q19 _ _ q43 q44) _ q48 q51 :); (Tropic.Mag.finish _ _ q52 :)
                                   exact Classical.byContradiction q53)
  rw [←lf.sum_step]
  (focus (suffices q00 : (∀ (i : Obj.El (HFin n)), AlmostLE (Clock.d c) (f (hval i + 1) - f (hval i)) 0) ∧ (Legal fun (i : Obj.El (HFin n)) => f (hval i + OfNat.ofNat (nat_lit 1)) - f (hval i)) ∧ (@Grow (Scale.R G) _ _ (Clock.d c)
            (@moderateRes G (hnatCast (hcard (HFin n))) (@instDisplayRElRevalCountUnivModerateResHnatCastRealHcard._proof_1 (HFin n) G (Scale.small_hFinite G (HFin n)) (@Scale.instModMassCountOfLight (HFin n) G (@HFinset.univ (HFin n)
            (Scale.small_hFinite G (HFin n))) Scale.sum._proof_1))) 1) from (by
      obtain ⟨q0, q01, q02⟩ := q00
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Scale.small_hFinite _ _ this
      have q2 := @testable_sub _ (HFinset.pred (HFinset.univ (HFin n))) (@Scale.Small.testable _ _ this)
      have q3 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q2
      have q4 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ this)
      have q5 := @Sums.zero (Scale.R G) Scale.instFieldR (Obj.El (HFin n)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (HFin n))))
      have q6 := @instSupportCount (HFin n) (HFinset.univ (HFin n))
      have q7 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q3 q4 _ q6
      have q8 := @Scale.instIsStrictOrderedRingR G
      have q9 := @instDisplayRElRevalCountUnivModerateResHnatCastRealHcard._proof_1 _ _ q1 q4
      have q10 := @instDisplayRElRevalCountUnivModerateResHnatCastRealHcard _ _ q1 (@Scale.Small.testable _ _ this) q4
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostLEOfDisplay Scale.sum false (Clock.d c)) _ _ _ _ (@Sums.self _ _ _ _ _ _ q01) q5 q02 q0); refine ⟨?_, ?_, ?_⟩))
  · (set_option backward.isDefEq.respectTransparency false in
     have q25 := @Scale.instIsStrictOrderedRingR G
     let q26 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q25 }
     let q27 := Tropic.Step.one q26
     have q41 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) (Tropic.Step.zero q26))
     let q45 := Tropic.Step.two q26
     have q73 := Tropic.Mag.rootMark q26 (Scale.res G (hnatCast (Clock.q c)))
     have q79 : (∀ (q1 : Obj.El (HFin n)), AlmostLE (Clock.d c) (f (hval q1 + 1) - f (hval q1)) 0) := fun (q1 : Obj.El (HFin n)) => let q3 := (f (hval q1 + 1) - f (hval q1) :); have q24 := (fun (q4 : ShelfModel.Stage) => have q22 := (fun
       (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q4 n q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q5 (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :);
       have q21 := (fun (q9 : Reidx q4) (q10 : (i : ShelfModel.Sample) → Fin (q5 (q9.run i))) (q11 : Rep q9.stage q1 q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q5 (q9.run i))
       (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q6 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ q1 _ q10 q12 q11 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n q1) _ q13 :);
       have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q1) _ (fun i => (q10 i).val) (@Transfer.Prog.models_empty q9.stage) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q5
       (q9.run i)) q15 (Rep.reidx q6 q9) :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q16 :); have q19 := (fun (q18 : ShelfModel.Sample) => @Fin.isLt (q5 (q9.run q18)) (q10 q18) :); (Transfer.doneBase q9.stage _
       (Transfer.finish _ _ q17 q19) :) :); (Transfer.discharge _ _ (HFin n) _ _ q8 q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type ℕ) q22 :) :); let q28 := (max q3 0 :); have q29 := (@Iff.mp _ (¬Tropic.Cmp q26
       (Scale.res G (hnatCast (Clock.q c))) q27 q28) (@Iff.refl _) (step _ (Transfer.doneClose _ _ q24)) :); let q31 := (q3 - 0 :); let q32 := (max q31 0 :); let q33 := (Tropic.Op.sub q26 q32 (Tropic.Step.zero q26) :);
       let q34 : (Tropic.Basis q26) := (({ base := 19, env := Tropic.fork q26 3 (Tropic.fork q26 1 (Tropic.fork q26 0 (fun h => q28) fun h => q27) (Tropic.fork q26 2 (fun h => q32) fun h => q33)) (Tropic.fork q26 5 (Tropic.fork q26 4
       (fun h => q31) fun h => Tropic.Step.zero q26) (Tropic.fork q26 6 (fun h => q3) (Tropic.fork q26 7 (fun h => Tropic.Op.sub q26 q32 q31) fun h => Tropic.Op.sub q26 q28 q3))) } : (Tropic.Basis q26)) :);
       have q35 := (Tropic.spot_intro q26 q34 5 (Tropic.Step.zero q26) 19 rfl rfl :); have q36 := (Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q26 q34 4 q31 19 rfl rfl) _ _ q35 _ _ (Tropic.spot_intro q26 q34 6 q3 19 rfl rfl)
       (Tropic.Op.subRow q26 q3 (Tropic.Step.zero q26)) :); have q37 := (Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q26 q34 7 _ 19 rfl rfl) _ _ (Tropic.spot_intro q26 q34 4 q31 19 rfl rfl) _ _ (Tropic.spot_intro q26 q34 2 q32 19 rfl rfl)
       (Tropic.Op.subRow q26 q32 q31) :); have q38 := (Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q36) _ q37 :); have q39 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q26 q34 _ (@Tropic.Lin.radd q26 q34 q33 _
       (@Tropic.spot_intro q26 q34 3 q33 19 rfl rfl) _ _ q35 q32 _ (Tropic.spot_intro q26 q34 2 q32 19 rfl rfl) (@Tropic.Op.subRow q26 q32 _))) _ (@Tropic.Lin.rzNeg q26 q34 _ (@Tropic.Lin.radd q26 q34 _ _
       (@Tropic.spot_intro q26 q34 8 _ 19 rfl rfl) q3 _ (Tropic.spot_intro q26 q34 6 q3 19 rfl rfl) q28 _ (@Tropic.spot_intro q26 q34 0 q28 19 rfl rfl) (@Tropic.Op.subRow q26 q28 q3))) :); have q40 := (Tropic.Lin.ofZero _ _ true q33 _
       (Tropic.Lin.rzPlus _ _ _ q38 _ q39) :); have q42 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Lin.ofGood _ _ _ q33 _ _ _ q35 q41) 2 :); have q46 := (Tropic.Lin.ofZero _ _ false q32 _
       (@Tropic.Lin.rzNeg q26 q34 _ (@Tropic.Lin.radd q26 q34 q33 _ (@Tropic.spot_intro q26 q34 3 q33 19 rfl rfl) _ _ q35 q32 _ (Tropic.spot_intro q26 q34 2 q32 19 rfl rfl) (@Tropic.Op.subRow q26 q32 _))) :);
       have q47 := (Tropic.Lin.ofGood _ _ false q32 false _ _ q35 rfl :); have q61 := (Tropic.Lin.ofGood _ _ true q33 false _ _ (@Tropic.spot_intro q26 q34 8 _ 19 rfl rfl) (Tropic.Op.maxX q26 q3 (Tropic.Step.zero q26)) :);
       have q76 := (Tropic.checked q26 q34 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))))) 19 rfl rfl :); have q78 := (fun (q2 : ¬AlmostLE (Clock.d c) q3 0) => have q51 := (fun (q50 : ¬Tropic.Cmp q26 (Scale.res G (hnatCast (Clock.q c))) q27 q32) => q2 (@Iff.mpr _ _
       (@Iff.refl _) q50) :); have q52 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q51) (Tropic.Step.cmp_z _ _ _ _ q29) :); have q54 := (fun (q44 : ¬Tropic.Cmp q26 q45 q32 q33) =>
       have q48 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q26 q34 3 q33 19 rfl rfl) q44 :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 5)) q47 (Tropic.Pack.spot (Nat.pow 19 3)) q48 :);
       (Tropic.Lin.finish q26 q34 false q32 false (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q26 q34 2 q32 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3))
       (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q49) 0
       (@Tropic.checked q26 q34 _ 19 rfl rfl) q52 :) :); have q57 := (fun (q43 : ¬Tropic.Good q26 false false (Tropic.Op.sub q26 q32 q31)) => have q55 := (Tropic.Op.maxComp q26 q31 (Tropic.Step.zero q26) q43 :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q54) q52 q55 :) :); have q58 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q57) :); have q59 := (Tropic.Lin.ofGood _ _ _ q33 _ _ _
       (@Tropic.spot_intro q26 q34 7 _ 19 rfl rfl) q58 :); have q68 := (fun (q65 : Tropic.Good q26 true true q33) => have q66 := (Tropic.Step.sign_zero _ q33 (Tropic.Op.maxY q26 q31 (Tropic.Step.zero q26)) q65 :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q54) q52 q66 :) :); have q70 := (fun (q30 : ¬Tropic.Promo q26 true q33 q28) => have q60 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q26 q34 0 q28 19 rfl rfl) q30 :); have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q60 (Tropic.Pack.spot (Nat.pow 19 8)) q61 :); have q63 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q59 _ q62 :); have q64 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q40 _ q42) _ q63 :); (Tropic.Lin.finish q26 q34 true q33 true (Tropic.Pack.spot (Nat.pow 19 3))
       (@Tropic.spot_intro q26 _ 3 q33 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot
       (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 5)) 2)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.spot (Nat.pow 19 8))))) q64 0 (@Tropic.checked q26 q34 _ 19 rfl rfl) q68 :) :);
       have q71 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q70) :); have q72 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q54) q52 :); have q74 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q26 q34 1 q27 19 rfl rfl) _ _ (Tropic.spot_intro q26 q34 2 q32 19 rfl rfl) (Classical.byContradiction q51) (Tropic.Step.cmp_z _ _ _ _ q29) q73 :); have q75 := (Tropic.Mag.plus _ _ _ _ q74 _
       (@Tropic.Mag.plus q26 q34 _ _ (@Tropic.Mag.weak q26 q34 _ q45 q32 _ (Tropic.spot_intro q26 q34 2 q32 19 rfl rfl) q33 _ (Tropic.spot_intro q26 q34 3 q33 19 rfl rfl) (Classical.byContradiction q54) q52 (@Tropic.Mag.twoMark q26 _)) _
       (@Tropic.Mag.weak q26 q34 _ q45 q33 _ (Tropic.spot_intro q26 q34 3 q33 19 rfl rfl) q28 _ (Tropic.spot_intro q26 q34 0 q28 19 rfl rfl) q71 q72 (@Tropic.Mag.twoMark q26 _))) :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q26 q34 0 q28 19 rfl rfl) _ _ (Tropic.spot_intro q26 q34 1 q27 19 rfl rfl) q29 (Tropic.Step.cmp_link _ q45 _ _ q71 q72) _ q75 q76 :); (Tropic.Mag.finish _ _ q77 :) :); (Classical.byContradiction q78 :)
     exact q79)
  all_goals first | (exact fun I => plot_fun fun J r x a => (Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (lf J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push
                                                               ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read
                                                               ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
                                                               (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) a))) (legal_auto (1 : Obj.El (fixed ℕ)) J))) :) :) (Plot.app (lf J) (Transfer.Prog.plot_read
                      ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                      (fixed ℕ) Transfer.Prog.empty n) J) a)) :) :)) | (
                             change G.res _ ≼ₐ[c.d] _; rw [hcard_hFin]; (set_option backward.isDefEq.respectTransparency false in
                                                                         let q2 : (Hy ℝ) := hnatCast n
                                                                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                         let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                         let q6 := Tropic.Step.one q5
                                                                         let q8 : (Hy ℝ) := hnatCast (Clock.q c)
                                                                         let q9 := Scale.R.val (Scale.res G q8)
                                                                         let q10 := Scale.R.val (Scale.res G q2)
                                                                         have q13 := @Iff.mp _ (¬Tropic.Cmp q5 q8 (Scale.v G) q6) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
                                                                         let q14 := Tropic.Step.two q5
                                                                         let q15 := q8 - q9
                                                                         let q16 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q2 - q10) fun h => q6) (Tropic.fork q5 2 (fun h =>
                                                                                                            q10) (Tropic.fork q5 3 (fun h => Scale.v G) fun h => Tropic.Step.cost q5 (Scale.v G)))) (Tropic.fork q5 7 (Tropic.fork q5 5
                                                                           (fun h => q2) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 q8) fun h => Tropic.Step.cost q5 q9)) (Tropic.fork q5 8 (fun h => q9) (Tropic.fork q5 9 (fun h => q8)
                                                                           fun h => q15))) }
                                                                         have q17 := Tropic.spot_intro q5 q16 4 (Tropic.Step.cost q5 (Scale.v G)) 9 rfl rfl
                                                                         have q18 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q8 (Scale.v G))
                                                                         have q19 := Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q5 q16 3 (Scale.v G) 9 rfl rfl) _ _ q17 (Tropic.Step.cost_lb q5 (Scale.v G))
                                                                           (Tropic.Step.cmp_z _ _ _ _ q13) q18
                                                                         have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 4 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 _ q8 _
                                                                           (@Tropic.Mag.rootMark q5 _))) _ q19
                                                                         have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 1 q6 9 rfl rfl))) _ q20
                                                                         have q22 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                           (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))))) 9 rfl rfl
                                                                         have q24 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 q8 (Scale.v G))
                                                                         have q26 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) 9 rfl rfl
                                                                         have q33 := Tropic.Lin.ofZero _ _ false q10 _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 0 _ 9 rfl rfl) q10 _
                                                                           (Tropic.spot_intro q5 q16 2 q10 9 rfl rfl) q2 _ (Tropic.spot_intro q5 q16 5 q2 9 rfl rfl) (@Tropic.Op.subRow q5 q2 q10)))
                                                                         have q36 := Tropic.spot_intro q5 q16 6 (Tropic.Step.cost q5 q8) 9 rfl rfl
                                                                         have q37 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q16 7 _ 9 rfl rfl) (Tropic.Mag.rootMark q5 q9)
                                                                         have q42 := @Iff.mp _ (¬Tropic.Cmp q5 q14 q8 q6) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
                                                                         have q43 := Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q5 q16 9 q8 9 rfl rfl) _ _ q36 (Tropic.Step.cost_lb q5 q8) (Tropic.Step.cmp_z _ _ _ _ q42) q18
                                                                         have q44 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q16 _ q8 _ q36 (Tropic.Mag.leftMark _ _ _ _ q24)) _ q43
                                                                         have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q16 _ _ (@Tropic.Mag.ofOne q5 q16 _ (Tropic.spot_intro q5 q16 1 q6 9 rfl rfl))) _ q44
                                                                         have q54 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 10))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                           (Nat.pow 9 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 9)))))) 9 rfl rfl
                                                                         have q62 := fun (q60 : Tropic.Good q5 true true q8) => have q61 := (Tropic.Step.sign_zero q5 q8 (trop_hnatCast (Clock.q c)) q60 :);
                                                                           (Tropic.Step.cmp_z _ _ _ _ q42 q61 :)
                                                                         have q69 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q16 1 q6 9 rfl rfl)
                                                                         have q70 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q69)
                                                                         have q71 := Tropic.Step.cmp_link _ q14 _ _ (Tropic.Step.cost_lb q5 q8) (Tropic.Step.cmp_z _ _ _ _ q42)
                                                                         have q92 := fun (q1 : ¬Grow (Clock.d c) (Scale.res G q2) 1) => have q11 := (fun (q7 : Tropic.Cmp q5 q9 q10 q6) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q7) :);
                                                                           have q12 := (Tropic.Step.cmp_link q5 (Scale.v G) q10 q6 (@Scale.R.mod G (Scale.res G q2)) (Tropic.Step.cmp_z _ _ _ _ q11) :);
                                                                           have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q16 3 (Scale.v G) 9 rfl rfl) q13 q12 _ q21 q22 :);
                                                                           have q29 := (fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) => have q25 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 5 q2 9 rfl rfl) _ _
                                                                           (Tropic.spot_intro q5 q16 1 q6 9 rfl rfl) hn (Tropic.Step.cmp_z _ _ _ _ q3) (Tropic.Mag.leftMark _ _ _ _ q24) :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                           (Tropic.spot_intro q5 q16 1 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q16 5 q2 9 rfl rfl) q3 q12 _ q25 q26 :); (Tropic.Mag.finish _ _
                                                                           (Tropic.Mag.joinOut _ _ _ _ q23 q27) :) :); have q30 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q29) :); have q31 := (@Iff.mp _
                                                                           (¬Tropic.Cmp q5 (Scale.v G) q6 (q2 - q10)) (@Iff.refl _) q30 :); have q48 := (fun (q41 : ¬Tropic.Cmp q5 (Scale.v G) q8 q6) =>
                                                                           have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q16 9 q8 9 rfl rfl) q41 q12 _ q45
                                                                           (@Tropic.checked q5 q16 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q23 q46) :) :); have q49 := (Tropic.Op.impApp _ _
                                                                           (@Scale.res_approx G q8) (Classical.byContradiction q48) :); have q50 := (@Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q15) (@Iff.refl _) q49 :);
                                                                           have q52 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q16 1 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q16 9 q8 9 rfl rfl) q42 q12 :);
                                                                           have q56 := (fun (q40 : Tropic.Promo q5 true q8 q15) => have q51 := (Tropic.Step.cmp_link _ q14 _ _ (Tropic.Step.promo_cmp _ _ _ _ q40)
                                                                           (Tropic.Step.cmp_z _ _ _ _ q42) :); have q53 := (Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q5 q16 9 q8 9 rfl rfl) _ _
                                                                           (Tropic.spot_intro q5 q16 10 q15 9 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q40) (Tropic.Step.cmp_z _ _ _ _ q42) (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                                                                           have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 10 q15 9 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q6 9 rfl rfl) q50 q51 _
                                                                           (Tropic.Mag.plus _ _ _ _ q52 _ q53) q54 :); (Tropic.Mag.finish _ _ q55 :) :); have q57 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                           (Tropic.spot_intro q5 q16 10 q15 9 rfl rfl) q56 :); have q64 := (fun (q38 : ¬Tropic.Promo q5 true q8 q9) => have q39 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                           (Tropic.spot_intro q5 q16 8 q9 9 rfl rfl) q38 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))) q39 (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 9 10))) q57 :); have q59 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q16 _ q8 _ (@Tropic.Lin.radd q5 q16 q15 _
                                                                           (@Tropic.spot_intro q5 q16 10 q15 9 rfl rfl) q9 _ (Tropic.spot_intro q5 q16 8 q9 9 rfl rfl) q8 _ (Tropic.spot_intro q5 q16 9 q8 9 rfl rfl)
                                                                           (@Tropic.Op.subRow q5 q8 q9))) _ q58 :); (Tropic.Lin.finish q5 q16 true q8 true (Tropic.Pack.spot (Nat.pow 9 9)) (Tropic.spot_intro q5 q16 9 q8 9 rfl rfl)
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 10)) (Tropic.Pack.spot (Nat.pow 9 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                           (Nat.pow 9 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 10))))) q59 0
                                                                           (@Tropic.checked q5 q16 _ 9 rfl rfl) q62 :) :); have q65 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q64) :);
                                                                           have q66 := (Tropic.Step.cmp_link _ q14 _ _ q65 (Tropic.Step.cmp_z _ _ _ _ q42) :); have q67 := (Tropic.Mag.weak _ _ _ q14 _ _
                                                                           (Tropic.spot_intro q5 q16 8 q9 9 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 7 _ 9 rfl rfl) (Tropic.Step.cost_lb q5 q9) q66 (Tropic.Mag.twoMark q5 q9) :);
                                                                           have q79 := (Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q5 q16 9 q8 9 rfl rfl) _ _ (Tropic.spot_intro q5 q16 8 q9 9 rfl rfl) q65
                                                                           (Tropic.Step.cmp_z _ _ _ _ q42) (Tropic.Mag.twoMark q5 q9) :); have q84 := (fun (q34 : Tropic.Cmp q5 q14 q10 q2) => have q35 := (Tropic.Step.cmp_link _ _ _ _ q34
                                                                           (Tropic.Step.cmp_z _ _ _ _ q11) :); have q75 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 2 q10 9 rfl rfl) _ _
                                                                           (Tropic.spot_intro q5 q16 5 q2 9 rfl rfl) q34 (Tropic.Step.cmp_z _ _ _ _ q11) (Tropic.Mag.twoMark q5 q9) :); have q77 := (fun (q68 : Tropic.Cmp q5 q14
                                                                           (Tropic.Step.cost q5 q8) q6) => have q72 := (Tropic.Mag.weak _ _ _ _ _ _ q36 _ _ (Tropic.spot_intro q5 q16 1 q6 9 rfl rfl) q68 q71 (Tropic.Mag.twoMark q5 q9) :);
                                                                           have q73 := (Tropic.Mag.forceMark _ _ _ _ _ q36 _ (Tropic.Mag.plus _ _ _ _ q70 _ q72) (@Tropic.checked q5 q16 _ 9 rfl rfl) :);
                                                                           have q74 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 5 q2 9 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q6 9 rfl rfl) hn q35 q73 :);
                                                                           have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q16 2 q10 9 rfl rfl) q11 q12 _
                                                                           (Tropic.Mag.plus _ _ _ _ q74 _ q75) (@Tropic.checked q5 q16 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q76 :) :); have q78 := (Tropic.Mag.weak _ _ _ q14 _ _ q36 _ _
                                                                           (Tropic.spot_intro q5 q16 9 q8 9 rfl rfl) (Tropic.Step.cost_ub _ _ q77) q71 (Tropic.Mag.twoMark q5 q9) :); have q80 := (Tropic.Mag.plus _ _ _ _
                                                                           (Tropic.Mag.plus _ _ _ _ q37 _ q67) _ (Tropic.Mag.plus _ _ _ _ q78 _ q79) :); have q81 := (Tropic.Mag.forceMark _ _ _ _ _ q36 _ q80
                                                                           (@Tropic.checked q5 q16 _ 9 rfl rfl) :); have q82 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 5 q2 9 rfl rfl) _ _
                                                                           (Tropic.spot_intro q5 q16 1 q6 9 rfl rfl) hn q35 q81 :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q6 9 rfl rfl) _ _
                                                                           (Tropic.spot_intro q5 q16 2 q10 9 rfl rfl) q11 q12 _ (Tropic.Mag.plus _ _ _ _ q82 _ q75) (@Tropic.checked q5 q16 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q83 :) :);
                                                                           have q85 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q16 5 q2 9 rfl rfl) q84 :); have q89 := (fun (q32 : ¬Tropic.Cmp q5 q14 q10 (q2 - q10)) =>
                                                                           have q86 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q5 q16 0 _ 9 rfl rfl) q32 :); have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 9 5))) q85 (Tropic.Pack.spot (Nat.pow 9 0)) q86 :); (Tropic.Lin.finish q5 q16 false q10 true (Tropic.Pack.spot (Nat.pow 9 2))
                                                                           (Tropic.spot_intro q5 q16 2 q10 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot
                                                                           (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.spot
                                                                           (Nat.pow 9 0)))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q87) 0 (@Tropic.checked q5 q16 _ 9 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q11) :) :);
                                                                           have q90 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q89) (Tropic.Step.cmp_z _ _ _ _ q11) :); have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                           (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 9 rfl rfl) q31 q90 _ (@Tropic.Mag.plus q5 q16 _ _ (@Tropic.Mag.strong q5 q16 _ q9 q6 _
                                                                           (Tropic.spot_intro q5 q16 1 q6 9 rfl rfl) q10 _ (Tropic.spot_intro q5 q16 2 q10 9 rfl rfl) q11 q12) _ (@Tropic.Mag.weak q5 q16 _ q14 q10 _
                                                                           (Tropic.spot_intro q5 q16 2 q10 9 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 0 _ 9 rfl rfl) (Classical.byContradiction q89) (Tropic.Step.cmp_z _ _ _ _ q11)
                                                                           (Tropic.Mag.twoMark q5 (Scale.v G)))) (@Tropic.checked q5 q16 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q91 :)
                                                                         exact Classical.byContradiction q92))

theorem ascend (f : ℕˢ → G.R) (hn : (n : ℝˢ) ≼ₐ[(c.q : ℝˢ)] 1)
    (step : ∀ i < n, f i ≤ₐ[c.d] f (i+1)) (lf : Legal f) :
    f 0 ≤ₐ[c.d] f n := by
  (set_option backward.isDefEq.respectTransparency false in
   have q6 := @Scale.instIsStrictOrderedRingR G
   let q7 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q6 }
   let q8 := Scale.res G (hnatCast (Clock.q c))
   let q9 := Tropic.Step.one q7
   let q14 := Tropic.Step.zero q7
   have q26 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q14)
   let q31 := Tropic.Step.two q7
   have q62 : (∀ q2 < n, AlmostLE (Clock.d c) (-f (q2 + 1)) (-f q2)) := fun (q2 : Obj.El (fixed ℕ)) (q3 : q2 < n) => let q5 := (-f (q2 + 1) :); let q10 := (max (f q2 - f (q2 + 1)) 0 :); have q11 := (@Iff.mp _ (¬Tropic.Cmp q7 q8 q9 q10)
     (@Iff.refl _) (step _ q3) :); let q13 := (max (q5 - -f q2) 0 :); let q15 := (Tropic.Op.sub q7 q13 q14 :);
     let q16 : (Tropic.Basis q7) := (({ base := 27, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q10) (Tropic.fork q7 1 (fun h => q9) fun h => q13)) (Tropic.fork q7 3 (fun h => q15) (Tropic.fork q7 4 (fun h => q5)
                                          fun h => f (q2 + 1)))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => q14) (Tropic.fork q7 7 (fun h => -f q2) fun h => f q2)) (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q5 - -f q2) fun h =>
     Tropic.Op.sub q7 q13 (q5 - -f q2)) (Tropic.fork q7 11 (fun h => f q2 - f (q2 + 1)) fun h => Tropic.Op.sub q7 q10 (f q2 - f (q2 + 1))))) } : (Tropic.Basis q7)) :); have q17 := (Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q16 7
     (-f q2) 27 rfl rfl) _ _ (Tropic.spot_intro q7 q16 8 (f q2) 27 rfl rfl) _ _ (Tropic.spot_intro q7 q16 6 q14 27 rfl rfl) (Tropic.Op.negRow q7 (f q2)) :); have q18 := (Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 q16 _ _
     (@Tropic.spot_intro q7 q16 9 _ 27 rfl rfl) _ _ (Tropic.spot_intro q7 q16 7 (-f q2) 27 rfl rfl) q5 _ (@Tropic.spot_intro q7 q16 4 q5 27 rfl rfl) (@Tropic.Op.subRow q7 q5 _)) :); have q19 := (Tropic.Lin.rzPlus _ _ _
     (@Tropic.Lin.rzNeg q7 _ _ (@Tropic.Lin.radd q7 _ q5 _ (@Tropic.spot_intro q7 _ 4 q5 27 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 5 _ 27 rfl rfl) q14 _ (@Tropic.spot_intro q7 _ 6 q14 27 rfl rfl) (@Tropic.Op.negRow q7 _))) _
     (Tropic.Lin.rzPlus _ _ _ q17 _ q18) :); have q20 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q16 _ _ (@Tropic.spot_intro q7 q16 10 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 9 _ 27 rfl rfl) q13 _
     (@Tropic.spot_intro q7 q16 2 q13 27 rfl rfl) (@Tropic.Op.subRow q7 q13 _)) _ (@Tropic.Lin.rzNeg q7 q16 _ (@Tropic.Lin.radd q7 q16 q15 _ (@Tropic.spot_intro q7 q16 3 q15 27 rfl rfl) q14 _
     (Tropic.spot_intro q7 q16 6 q14 27 rfl rfl) q13 _ (@Tropic.spot_intro q7 q16 2 q13 27 rfl rfl) (@Tropic.Op.subRow q7 q13 q14))) :); have q21 := (Tropic.spot_intro q7 q16 11 (f q2 - f (q2 + 1)) 27 rfl rfl :);
     have q22 := (Tropic.spot_intro q7 q16 5 (f (q2 + 1)) 27 rfl rfl :); have q23 := (Tropic.Lin.radd _ _ _ _ q21 _ _ q22 _ _ (Tropic.spot_intro q7 q16 8 (f q2) 27 rfl rfl) (Tropic.Op.subRow q7 (f q2) (f (q2 + 1))) :);
     have q24 := (Tropic.Lin.rzPlus _ _ _ q23 _ (@Tropic.Lin.rzNeg q7 q16 _ (@Tropic.Lin.radd q7 q16 _ _ (@Tropic.spot_intro q7 q16 12 _ 27 rfl rfl) _ _ q21 q10 _ (@Tropic.spot_intro q7 q16 0 q10 27 rfl rfl)
     (@Tropic.Op.subRow q7 q10 _))) :); have q25 := (Tropic.Lin.rzPlus _ _ _ q19 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q24) :); have q27 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q7 q16 6 q14 27 rfl rfl) q26 :);
     have q28 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q25) (Tropic.Pack.spot (Nat.pow 27 6)) q27 :); have q32 := (Tropic.Lin.ofZero _ _ false q13 _ (@Tropic.Lin.rzNeg q7 q16 _ (@Tropic.Lin.radd q7 q16 q15 _
     (@Tropic.spot_intro q7 q16 3 q15 27 rfl rfl) q14 _ (Tropic.spot_intro q7 q16 6 q14 27 rfl rfl) q13 _ (Tropic.spot_intro q7 q16 2 q13 27 rfl rfl) (@Tropic.Op.subRow q7 q13 q14))) :);
     have q33 := (Tropic.Lin.ofGood _ _ false q13 false _ _ (Tropic.spot_intro q7 q16 6 q14 27 rfl rfl) rfl :); have q46 := (Tropic.Lin.ofGood _ _ true q15 false _ _ (@Tropic.spot_intro q7 q16 12 _ 27 rfl rfl) (Tropic.Op.maxX q7 (f q2 - f
     (q2 + 1)) q14) :); have q59 := (Tropic.checked q7 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))))) 27 rfl rfl :); have q61 := (fun (q4 : ¬AlmostLE (Clock.d c) q5 (-f q2)) => have q37 := (fun (q36 : ¬Tropic.Cmp q7 q8 q9 q13) => q4 (@Iff.mpr _ _
     (@Iff.refl _) q36) :); have q38 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q11) :); have q40 := (fun (q30 : ¬Tropic.Cmp q7 q31 q13 q15) =>
     have q34 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q16 3 q15 27 rfl rfl) q30 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 6)) q33 (Tropic.Pack.spot (Nat.pow 27 3)) q34 :);
     (Tropic.Lin.finish q7 q16 false q13 false (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q7 q16 2 q13 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3))
     (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q35) 0
     (@Tropic.checked q7 q16 _ 27 rfl rfl) q38 :) :); have q42 := (fun (q29 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q13 (q5 - -f q2))) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q38
     (@Tropic.Op.maxComp q7 _ q14 q29) :); have q43 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q42) :); have q44 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q7 q16 10 _ 27 rfl rfl) q43 :); have q52 := (fun
     (q49 : Tropic.Good q7 true true q15) => have q50 := (Tropic.Step.sign_zero _ q15 (@Tropic.Op.maxY q7 _ q14) q49 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q38 q50 :) :); have q54 := (fun
     (q12 : ¬Tropic.Promo q7 true q15 q10) => have q45 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q16 0 q10 27 rfl rfl) q12 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q45
     (Tropic.Pack.spot (Nat.pow 27 12)) q46 :); have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) q44 _ q47 :); (Tropic.Lin.finish q7 q16 true q15 true (Tropic.Pack.spot (Nat.pow 27 3))
     (@Tropic.spot_intro q7 _ 3 q15 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot
     (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 0)))))))) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.spot
     (Nat.pow 27 12))))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q48) 0 (@Tropic.checked q7 q16 _ 27 rfl rfl) q52 :) :); have q55 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q54) :); have q56 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q40) q38 :); have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q16 1 q9 27 rfl rfl) _ _ (Tropic.spot_intro q7 q16 2 q13 27 rfl rfl) (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q11)
     (Tropic.Mag.rootMark q7 q8) :); have q58 := (Tropic.Mag.plus _ _ _ _ q57 _ (@Tropic.Mag.plus q7 q16 q8 _ (@Tropic.Mag.weak q7 q16 q8 q31 q13 _ (Tropic.spot_intro q7 q16 2 q13 27 rfl rfl) q15 _
     (Tropic.spot_intro q7 q16 3 q15 27 rfl rfl) (Classical.byContradiction q40) q38 (@Tropic.Mag.twoMark q7 q8)) _ (@Tropic.Mag.weak q7 q16 q8 q31 q15 _ (Tropic.spot_intro q7 q16 3 q15 27 rfl rfl) q10 _
     (Tropic.spot_intro q7 q16 0 q10 27 rfl rfl) q55 q56 (@Tropic.Mag.twoMark q7 q8))) :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q16 0 q10 27 rfl rfl) _ _ (Tropic.spot_intro q7 q16 1 q9 27 rfl rfl) q11
     (Tropic.Step.cmp_link _ q31 _ _ q55 q56) _ q58 q59 :); (Tropic.Mag.finish _ _ q60 :) :); (Classical.byContradiction q61 :)
   have q71 := fun (q63 : Probe) => have q69 := (fun (q64 : Probe) (q65 : Obj.El (Arr q64.obj q63.obj)) (q66 : Obj.El q64.obj → Obj.El (fixed ℕ)) (q67 : Plot q66) => Plot.app (@Scale.legal_neg G q64) (Plot.app (lf q64) q67) :);
     (@plot_fun q63 (fun i => Obj.El (fixed ℕ)) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn (fixed ℕ)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 =>
        -f i_1) q69 :)
   let q72 := max (-f n - -f 0) 0
   have q73 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q9 q72) (@Iff.refl _) (@descend G c n (fun i => -f i) hn q62 q71)
   let q75 := max (f 0 - f n) 0
   let q76 := Tropic.Op.sub q7 q75 q14
   let q77 : (Tropic.Basis q7) := { base := 27, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q72) (Tropic.fork q7 1 (fun h => q9) fun h => q75)) (Tropic.fork q7 3 (fun h => q76) (Tropic.fork q7 4 (fun h =>
                                      f 0 - f n) fun h => f n))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => f 0) (Tropic.fork q7 7 (fun h => Tropic.Op.sub q7 q75 (f 0 - f n)) fun h => q14)) (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h =>
     -f n) fun h => -f 0) (Tropic.fork q7 11 (fun h => -f n - -f 0) fun h => Tropic.Op.sub q7 q72 (-f n - -f 0)))) }
   have q78 := Tropic.spot_intro q7 q77 7 (Tropic.Op.sub q7 q75 (f 0 - f n)) 27 rfl rfl
   have q79 := Tropic.spot_intro q7 q77 4 (f 0 - f n) 27 rfl rfl
   have q80 := Tropic.Lin.radd _ _ _ _ q78 _ _ q79 _ _ (Tropic.spot_intro q7 q77 2 q75 27 rfl rfl) (Tropic.Op.subRow q7 q75 (f 0 - f n))
   have q81 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q77 3 q76 27 rfl rfl) _ _ (Tropic.spot_intro q7 q77 8 q14 27 rfl rfl) _ _ (Tropic.spot_intro q7 q77 2 q75 27 rfl rfl) (Tropic.Op.subRow q7 q75 q14)
   have q82 := Tropic.Lin.rzPlus _ _ _ q80 _ (Tropic.Lin.rzNeg _ _ _ q81)
   have q83 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 _ _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 4 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 5 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 6 _ 27 rfl rfl)
     (@Tropic.Op.subRow q7 _ _))) _ q82
   have q84 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q77 9 (-f n) 27 rfl rfl) _ _ (Tropic.spot_intro q7 q77 5 (f n) 27 rfl rfl) _ _ (Tropic.spot_intro q7 q77 8 q14 27 rfl rfl) (Tropic.Op.negRow q7 (f n))
   have q85 := Tropic.Lin.rzPlus _ _ _ q84 _ (@Tropic.Lin.rzNeg q7 q77 _ (@Tropic.Lin.radd q7 q77 _ _ (@Tropic.spot_intro q7 q77 10 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q77 6 _ 27 rfl rfl) q14 _
     (Tropic.spot_intro q7 q77 8 q14 27 rfl rfl) (@Tropic.Op.negRow q7 _)))
   have q86 := Tropic.spot_intro q7 q77 11 (-f n - -f 0) 27 rfl rfl
   have q87 := Tropic.Lin.radd _ _ _ _ q86 _ _ (Tropic.spot_intro q7 q77 10 (-f 0) 27 rfl rfl) _ _ (Tropic.spot_intro q7 q77 9 (-f n) 27 rfl rfl) (Tropic.Op.subRow q7 (-f n) (-f 0))
   have q88 := Tropic.Lin.rzPlus _ _ _ q87 _ (@Tropic.Lin.rzNeg q7 q77 _ (@Tropic.Lin.radd q7 q77 _ _ (@Tropic.spot_intro q7 q77 12 _ 27 rfl rfl) _ _ q86 q72 _ (@Tropic.spot_intro q7 q77 0 q72 27 rfl rfl) (@Tropic.Op.subRow q7 q72 _)))
   have q89 := Tropic.Lin.rzPlus _ _ _ q83 _ (Tropic.Lin.rzPlus _ _ _ q85 _ q88)
   have q90 := Tropic.Lin.ofGood _ _ _ q76 _ _ _ (Tropic.spot_intro q7 q77 8 q14 27 rfl rfl) q26
   have q91 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q76 _ q89) (Tropic.Pack.spot (Nat.pow 27 8)) q90
   have q97 := Tropic.Lin.ofGood _ _ false q75 false _ _ (Tropic.spot_intro q7 q77 8 q14 27 rfl rfl) rfl
   have q101 := Tropic.checked q7 q77 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 2)) 1))) 27 rfl rfl
   have q108 := Tropic.Lin.ofGood _ _ true q76 false _ _ (@Tropic.spot_intro q7 q77 12 _ 27 rfl rfl) (Tropic.Op.maxX q7 (-f n - -f 0) q14)
   have q121 := Tropic.checked q7 q77 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))))) 27 rfl rfl
   have q123 := fun (q1 : ¬AlmostLE (Clock.d c) (f 0) (f n)) => have q95 := (fun (q94 : ¬Tropic.Cmp q7 q8 q9 q75) => q1 (@Iff.mpr _ _ (@Iff.refl _) q94) :); have q96 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q95)
     (Tropic.Step.cmp_z _ _ _ _ q73) :); have q103 := (fun (q93 : ¬Tropic.Cmp q7 q31 q75 q76) => have q98 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q77 3 q76 27 rfl rfl) q93 :); have q99 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 27 8)) q97 (Tropic.Pack.spot (Nat.pow 27 3)) q98 :); have q100 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q77 _ q75 _ (Tropic.Lin.rzNeg _ _ _ q81)) _ q99 :);
     (Tropic.Lin.finish q7 q77 false q75 false (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q7 q77 2 q75 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3))
     (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 3)))) q100 0 q101 q96 :) :); have q105 := (fun
     (q92 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q75 (f 0 - f n))) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q103) q96 (Tropic.Op.maxComp q7 (f 0 - f n) q14 q92) :); have q106 := (Tropic.Step.of_zero _ _ true
     (Classical.byContradiction q105) :); have q114 := (fun (q111 : Tropic.Good q7 true true q76) => have q112 := (Tropic.Step.sign_zero _ q76 (Tropic.Op.maxY q7 (f 0 - f n) q14) q111 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q103) q96 q112 :) :); have q116 := (fun (q74 : ¬Tropic.Promo q7 true q76 q72) => have q107 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q77 0 q72 27 rfl rfl) q74 :);
     have q109 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q107 (Tropic.Pack.spot (Nat.pow 27 12)) q108 :); have q110 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))
     (Tropic.Lin.ofGood _ _ _ q76 _ _ _ q78 q106) _ q109 :); (Tropic.Lin.finish q7 q77 true q76 true (Tropic.Pack.spot (Nat.pow 27 3)) (@Tropic.spot_intro q7 _ 3 q76 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3))
     (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))))))) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.spot (Nat.pow 27 12))))) (Tropic.Lin.plus _ _ _ _ _ q91 _ q110) 0 (@Tropic.checked q7 q77 _ 27 rfl rfl) q114 :) :);
     have q117 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q116) :); have q118 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q103) q96 :); have q119 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q77 1 q9 27 rfl rfl) _ _ (Tropic.spot_intro q7 q77 2 q75 27 rfl rfl) (Classical.byContradiction q95) (Tropic.Step.cmp_z _ _ _ _ q73) (Tropic.Mag.rootMark q7 q8) :); have q120 := (Tropic.Mag.plus _ _ _ _ q119 _
     (@Tropic.Mag.plus q7 q77 q8 _ (@Tropic.Mag.weak q7 q77 q8 q31 q75 _ (Tropic.spot_intro q7 q77 2 q75 27 rfl rfl) q76 _ (Tropic.spot_intro q7 q77 3 q76 27 rfl rfl) (Classical.byContradiction q103) q96 (@Tropic.Mag.twoMark q7 q8)) _
     (@Tropic.Mag.weak q7 q77 q8 q31 q76 _ (Tropic.spot_intro q7 q77 3 q76 27 rfl rfl) q72 _ (Tropic.spot_intro q7 q77 0 q72 27 rfl rfl) q117 q118 (@Tropic.Mag.twoMark q7 q8))) :); have q122 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q77 0 q72 27 rfl rfl) _ _ (Tropic.spot_intro q7 q77 1 q9 27 rfl rfl) q73 (Tropic.Step.cmp_link _ q31 _ _ q117 q118) _ q120 q121 :); (Tropic.Mag.finish _ _ q122 :)
   exact Classical.byContradiction q123)

private theorem power_range {a : ℝˢ} (i : ℕˢ) (l : 0 ≤ a) (r : a ≤ 1) :
    0 ≤ a^i ∧ a^i ≤ 1 := by (suffices q0 : ∀ {a : ℝ}, 0 ≤ a → a ≤ 1 → ∀ (i : ℕ), 0 ≤ a ^ i ∧ a ^ i ≤ 1 from (by
                                set_option backward.isDefEq.respectTransparency false in
                                have q32 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q30 := (fun
                                  (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 a q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q5 :);
                                  have q29 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 ≤ q2 (q7.run i)) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ (fun i => q2 (q7.run i))
                                  (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q9 (@Transfer.tr_std q7.stage ℝ 1) :);
                                  have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q10 :); have q28 := (fun (q12 : Reidx q7.stage) (q13 : ∀ (i : ShelfModel.Sample), q2 (q7.run (q12.run i)) ≤ 1) =>
                                  have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q12.stage) (@Transfer.tr_std q12.stage ℝ 0) :); have q26 := (fun (q14 : ShelfModel.Sample → ℕ)
                                  (q15 : Rep q12.stage i q14) => have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℝ ℕ NPow.toPow a i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ q14 (@Transfer.Prog.models_push _
                                  (PUnit.{1}) _ _ _ a _ _ (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx _ _ _ a _ (Rep.reidx q3 q7) q12)) q15) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (a ^ i :) _ (fun i =>
                                  q2 (q7.run (q12.run i)) ^ q14 i :) q16 q17 :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (a ^ i :) _
                                  (fun i => q2 (q7.run (q12.run i)) ^ q14 i :) (@Transfer.Prog.models_empty q12.stage) q17 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q20
                                  (@Transfer.tr_std q12.stage ℝ 1) :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q21 :); have q24 := (fun (q23 : ShelfModel.Sample) => q0 (q8 (q12.run q23)) (q13 q23) (q14 q23) :);
                                  have q25 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q19 q22) q24 :); (Transfer.doneBase q12.stage _ q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type ℕ) q26 :) :);
                                  (Transfer.dischargeProof _ _ _ r _ q11 q28 :) :); (Transfer.dischargeProof _ _ _ l _ q6 q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q30 :)
                                exact Transfer.doneClose _ _ q32); clear a i l r; intro a l r i); exact ⟨pow_nonneg l _,pow_le_one₀ l r⟩

set_option maxHeartbeats 4000000 in
/-- Telescope polynomially many steps each with negligible additive error. -/
theorem decay (f : ℕˢ → G.R) (a : ℝˢ) (l : 0 ≤ a) (r : a ≤ 1)
    (hn : (n : ℝˢ) ≼ₐ[(c.q : ℝˢ)] 1)
    (step : ∀ i < n, f (i+1) ≤ₐ[c.d] G.res a * f i) (lf : Legal f) :
    f n ≤ₐ[c.d] G.res (a^n) * f 0 := by
  let g i := G.res (a^(n-i))
  have lg : Legal g := Scale.legal_res_of_mod (by exact fun I => plot_fun fun J r x a_1 => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℕ) (fun ρ => ℝ) (fun ρ => ρ.1.2 ^ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ =>
    ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty a) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ)
    (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) a_1)))) (
                                                          fun i => by (set_option backward.isDefEq.respectTransparency false in
                                                                       let q2 := a ^ (n - i)
                                                                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                       let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                       let q6 := Tropic.Step.one q5
                                                                       have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                                       have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) 2
                                                                         (Tropic.Op.sub q5 q2 q6) 7 rfl rfl
                                                                       have q11 := @Iff.mp (q2 ≤ 1) (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 q6)) (Tropic.Op.leSub q5 q2 q6) (And.right (power_range (n - i) l r))
                                                                       have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) 0 q6 7 rfl rfl
                                                                       have q20 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) 1 q2 7 rfl rfl
                                                                       have q22 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) (Tropic.Pack.plus
                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                                                                       have q24 := fun (q1 : ¬Scale.Mod G q2) => have q17 := (fun (q15 : Tropic.Good q5 true true q2) => have q16 := (Tropic.Step.sign_zero q5 q2 (And.left (power_range
                                                                         (n - i) l r)) q15 :); (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1 q16 :) :); have q19 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 q6) =>
                                                                         have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q9) (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q10 q11) :); have q14 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _
                                                                         (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q6 _ (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl)
                                                                         (@Tropic.Op.subRow q5 q2 q6))) _ q13 :); (Tropic.Lin.finish q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h =>
                                                                         Tropic.Op.sub q5 q2 q6) }) true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q14 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q17 :) :);
                                                                         have q21 := (Tropic.Mag.weak _ _ _ _ _ _ q20 _ _ q12 (Classical.byContradiction q19) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5
                                                                         (Scale.v G)) :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q20 q1 q8 _ q21 q22 :); (Tropic.Mag.finish _ _ q23 :)
                                                                       exact Classical.byContradiction q24))
  suffices g n * f n ≤ₐ[c.d] g 0 * f 0 by
    unfold g at this
    rw [show a^(n-n) = 1 by (suffices q0 : ∀ (a : ℝ) {n : ℕ}, a ^ (n - n) = 1 from (by
                                set_option backward.isDefEq.respectTransparency false in
                                have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 a q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ q2
                                  (@Transfer.Prog.models_empty q1) q3 :); have q16 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4
                                  (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q7 q5 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
                                  (@instSubHy._proof_1 ℕ instSubNat n n) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n - n) _ (fun i => q4 i - q4 i) q6 q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
                                  (@instPowHy._proof_1 ℝ ℕ NPow.toPow a (n - n)) _ q10 :); have q12 := (Transfer.tr_eq _ _ _ _ _ _ q11 (@Transfer.tr_std q1 ℝ 1) :); have q14 := (fun (q13 : ShelfModel.Sample) => @q0 (q2 q13) (q4 q13) :);
                                  (Transfer.doneBase q1 _ (Transfer.finish _ _ q12 q14) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q18 :)
                                exact Transfer.doneClose _ _ q20); clear n decay a l r hn step g lg this; intro a n); simp,
        show n-0 = n by (suffices q0 : ∀ {x14 : ℕ}, @Eq ℕ (@HSub.hSub ℕ ℕ ℕ _ x14 (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0)) x14 from (by
                            set_option backward.isDefEq.respectTransparency false in
                            have q11 := fun (q1 : ShelfModel.Stage) => have q9 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                              (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) q4 (@Transfer.tr_std q1 ℕ 0) :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
                              (@instSubHy._proof_1 ℕ instSubNat n 0) _ q5 :); have q8 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q6 q3) (fun (q7 : ShelfModel.Sample) => @q0 (q2 q7)) :); (Transfer.doneBase q1 _ q8 :) :);
                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q9 :)
                            exact Transfer.doneClose _ _ q11); clear n decay hn step g lg this; intro n); simp] at this
    simpa using this
  refine descend (lf := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (lg J) a)) (Plot.app (lf J) a)) c (fun i => g i * f i) hn ?_
  intro i h
  have p := power_range (n-(i+1)) l r
  have eq : g i = g (i+1) * G.res a := by
    unfold g; rw [←Scale.res_mul (by (set_option backward.isDefEq.respectTransparency false in
                                      let q2 := a ^ (n - (i + 1))
                                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                      let q6 := Tropic.Step.one q5
                                      have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                      have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) 0 q6 7 rfl rfl
                                      have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) 2 (Tropic.Op.sub q5 q2 q6) 7 rfl rfl
                                      have q12 := @Iff.mp (q2 ≤ 1) (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 q6)) (Tropic.Op.leSub q5 q2 q6) (@And.right _ _ p)
                                      have q20 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) 1 q2 7 rfl rfl
                                      have q22 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                                      have q24 := fun (q1 : ¬Scale.Mod G q2) => have q17 := (fun (q15 : Tropic.Good q5 true true q2) => have q16 := (Tropic.Step.sign_zero q5 q2 (@And.left _ _ p) q15 :); (Tropic.Step.cmp_z q5
                                        (Scale.v G) q2 q6 q1 q16 :) :); have q19 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 q6) => have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                                        (Tropic.Lin.ofSmall _ _ true _ true _ _ q10 q9) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q11 q12) :); have q14 := (Tropic.Lin.plus _ _ _ _ _
                                        (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q6 _ (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl)
                                        (@Tropic.Op.subRow q5 q2 q6))) _ q13 :); (Tropic.Lin.finish q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) true q2 true
                                        (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0)))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q14 0
                                        (@Tropic.checked q5 _ _ 7 rfl rfl) q17 :) :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _ q20 _ _ q10 (Classical.byContradiction q19) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5
                                        (Scale.v G)) :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q20 q1 q8 _ q21 q22 :); (Tropic.Mag.finish _ _ q23 :)
                                      exact Classical.byContradiction q24)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                 let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                 let q5 := Tropic.Step.one q4
                                                                                 have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                                                 have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => a) fun h =>
                                                                                   Tropic.Op.sub q4 a q5) }) 0 q5 7 rfl rfl
                                                                                 have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => a) fun h => Tropic.Op.sub q4 a q5) }) 2
                                                                                   (Tropic.Op.sub q4 a q5) 7 rfl rfl
                                                                                 have q11 := @Iff.mp (a ≤ 1) (Tropic.Good q4 true true (Tropic.Op.sub q4 a q5)) (Tropic.Op.leSub q4 a q5) r
                                                                                 have q19 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => a) fun h =>
                                                                                   Tropic.Op.sub q4 a q5) }) 1 a 7 rfl rfl
                                                                                 have q21 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => a) fun h => Tropic.Op.sub q4 a q5) })
                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                   (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                                                                                 have q23 := fun (q1 : ¬Scale.Mod G a) => have q16 := (fun (q14 : Tropic.Good q4 true true a) => Tropic.Step.cmp_z q4 (Scale.v G) a q5 q1
                                                                                   (Tropic.Step.sign_zero q4 a l q14) :); have q18 := (fun (q8 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) a q5) => have q12 := (Tropic.Lin.plus _ _ _ _
                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q9 q8) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
                                                                                   (Tropic.Lin.ofGood _ _ _ a _ _ _ q10 q11) :); have q13 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ a _ (@Tropic.Lin.radd q4 _ _ _
                                                                                   (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) q5 _ (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) a _ (@Tropic.spot_intro q4 _ 1 a 7 rfl rfl)
                                                                                   (@Tropic.Op.subRow q4 a q5))) _ q12 :); (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => a) fun h =>
                                                                                   Tropic.Op.sub q4 a q5) }) true a true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q4 _ 1 a 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus
                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q13 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q16 :) :);
                                                                                   have q20 := (Tropic.Mag.weak _ _ _ _ _ _ q19 _ _ q9 (Classical.byContradiction q18) (Tropic.Step.cmp_z q4 (Scale.v G) a q5 q1) (Tropic.Mag.twoMark q4
                                                                                   (Scale.v G)) :); have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q19 q1 q7 _ q20 q21 :); (Tropic.Mag.finish _ _ q22 :)
                                                                                 exact Classical.byContradiction q23))]
    congr 1; (suffices q0 : ∀ (x16 : ℕ), ∀ {x17 : ℕ}, (x16 < x17) → ∀ (x19 : ℝ), @Eq ℝ (x19 ^ (x17 - x16)) (@HMul.hMul ℝ ℝ ℝ _ (@HPow.hPow ℝ ℕ ℝ _ x19 (@HSub.hSub ℕ ℕ ℕ _ x17 (@HAdd.hAdd ℕ ℕ ℕ _ x16 (@OfNat.ofNat ℕ
                (nat_lit 1) One.toOfNat1)))) x19) from (by
                 set_option backward.isDefEq.respectTransparency false in
                 let q19 := n - (i + 1)
                 have q40 := fun (q1 : ShelfModel.Stage) => have q38 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 i q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                   have q36 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                   ρ.1.2 < ρ.2) _ _ q7 :); have q35 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run i))
                   (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ (fun i => q2 (q9.run i)) q14 (Rep.reidx q3 q9) :);
                   have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat n i) _ q15 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ (fun i => q2 (q9.run i))
                   (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q20 (@Transfer.tr_std q9.stage ℕ 1) :);
                   have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat i 1) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (i + 1) _ (fun i => q2 (q9.run i) + 1) q14 q22 :);
                   have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat n (i + 1)) _ q23 :); have q33 := (fun (q11 : ShelfModel.Sample → ℝ) (q12 : Rep q9.stage a q11) => have q13 := (Transfer.Prog.models_push _
                   (fun ρ => ℝ) (fixed ℝ) _ a _ q11 (@Transfer.Prog.models_empty q9.stage) q12 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n - i) _ (fun i => q4 (q9.run i) - q2 (q9.run i)) q13 q16 :);
                   have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℝ ℕ NPow.toPow a (n - i)) _ q17 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q19 _ (fun i => q4 (q9.run i) - (q2
                   (q9.run i) + 1)) q13 q24 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℝ ℕ NPow.toPow a q19) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (a ^ q19 :) _ (fun i =>
                   q11 i ^ (q4 (q9.run i) - (q2 (q9.run i) + 1)) :) (@Transfer.Prog.models_empty q9.stage) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ q11 q27 q12 :);
                   have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul (a ^ q19 :) a) _ q28 :); have q31 := (fun (q30 : ShelfModel.Sample) => q0 _ (q10 q30) (q11 q30) :); have q32 := (Transfer.finish _ _
                   (Transfer.tr_eq _ _ _ _ _ _ q18 q29) q31 :); (Transfer.doneBase q9.stage _ q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℝ) q33 :) :); (Transfer.dischargeProof _ _ _ h _ q8 q35 :) :);
                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q38 :)
                 exact Transfer.doneClose _ _ q40); clear n decay a l r hn step g lg i h p; intro i n h a); rw [←pow_succ]; congr 1; omega

  rw [eq,mul_assoc]
  have bd : 0 ≤ g (i+1) ∧ g (i+1) ≤ 1 := by unfold g; (set_option backward.isDefEq.respectTransparency false in
                                                       let q2 := a ^ (n - (i + 1))
                                                       let q3 := Scale.res G q2
                                                       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                       let q7 := Tropic.Step.one q6
                                                       have q10 := fun (q8 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
                                                       let q12 := Tropic.Step.two q6
                                                       let q13 := Scale.R.val q3
                                                       let q14 := q2 - q13
                                                       let q15 := @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q13
                                                       let q16 := Tropic.Op.sub q6 q13 q7
                                                       let q17 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q14) fun h => q7) (Tropic.fork q6 2 (fun h => q15) fun h => q13))
                                                                                          (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Op.sub q6 q2 q7) fun h => q2) (Tropic.fork q6 6 (fun h => q16) fun h => Tropic.Step.zero q6)) }
                                                       have q19 := Tropic.spot_intro q6 q17 4 (Tropic.Op.sub q6 q2 q7) 13 rfl rfl
                                                       have q20 := @Iff.mp (q2 ≤ 1) (Tropic.Good q6 true true (Tropic.Op.sub q6 q2 q7)) (Tropic.Op.leSub q6 q2 q7) (@And.right _ _ p)
                                                       have q30 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q2 q7) => have q25 := (fun (q23 : Tropic.Good q6 true true q2) => have q24 := (Tropic.Step.sign_zero q6 q2 (@And.left _ _ p) q23 :);
                                                         (Tropic.Step.cmp_z _ _ _ _ q4 q24 :) :); have q27 := (fun (q11 : ¬Tropic.Cmp q6 q12 q2 q7) => have q18 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                         (Tropic.spot_intro q6 q17 1 q7 13 rfl rfl) q11 :); have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) q18 (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 13 4))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q19 q20) :); have q22 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q2 _ (@Tropic.Lin.radd q6 _ _ _
                                                         (@Tropic.spot_intro q6 _ 4 _ 13 rfl rfl) q7 _ (@Tropic.spot_intro q6 _ 1 q7 13 rfl rfl) q2 _ (@Tropic.spot_intro q6 _ 5 q2 13 rfl rfl) (@Tropic.Op.subRow q6 q2 q7))) _ q21 :);
                                                         (Tropic.Lin.finish q6 q17 true q2 true (Tropic.Pack.spot (Nat.pow 13 5)) (@Tropic.spot_intro q6 _ 5 q2 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) q22 0 (@Tropic.checked q6 q17 _ 13 rfl rfl) q25 :) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _
                                                         (Tropic.spot_intro q6 q17 5 q2 13 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q7 13 rfl rfl) (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q4) (Tropic.Mag.twoMark q6
                                                         (Scale.v G)) :); have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 q7 13 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 5 q2 13 rfl rfl) q4 q10 _ q28
                                                         (@Tropic.checked q6 q17 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q29 :)
                                                       have q31 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q30)
                                                       have q32 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q14) (@Iff.refl _) q31
                                                       have q34 := Tropic.Lin.ofGood _ _ true q13 false _ _ (Tropic.spot_intro q6 q17 5 q2 13 rfl rfl) (@And.left _ _ p)
                                                       have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q17 _ _ q19 q7 _ (Tropic.spot_intro q6 q17 1 q7 13 rfl rfl) q2 _ (Tropic.spot_intro q6 q17 5 q2 13 rfl rfl)
                                                         (@Tropic.Op.subRow q6 q2 q7)) _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q14 _ (Tropic.spot_intro q6 q17 0 q14 13 rfl rfl) q13 _
                                                         (Tropic.spot_intro q6 q17 3 q13 13 rfl rfl) q2 _ (Tropic.spot_intro q6 q17 5 q2 13 rfl rfl) (@Tropic.Op.subRow q6 q2 q13)))
                                                       have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q16 _ (Tropic.spot_intro q6 q17 6 q16 13 rfl rfl) q7 _
                                                         (Tropic.spot_intro q6 q17 1 q7 13 rfl rfl) q13 _ (Tropic.spot_intro q6 q17 3 q13 13 rfl rfl) (@Tropic.Op.subRow q6 q13 q7))) _ q40
                                                       have q82 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q16 _ (Tropic.spot_intro q6 q17 6 q16 13 rfl rfl) q7 _
                                                         (Tropic.spot_intro q6 q17 1 q7 13 rfl rfl) q13 _ (Tropic.spot_intro q6 q17 3 q13 13 rfl rfl) (@Tropic.Op.subRow q6 q13 q7))) _ (@Tropic.Lin.rzNeg q6 q17 _
                                                         (@Tropic.Lin.radd q6 q17 q14 _ (Tropic.spot_intro q6 q17 0 q14 13 rfl rfl) q13 _ (Tropic.spot_intro q6 q17 3 q13 13 rfl rfl) q2 _ (Tropic.spot_intro q6 q17 5 q2 13 rfl rfl)
                                                         (@Tropic.Op.subRow q6 q2 q13)))
                                                       have q102 := fun (q39 : ¬Tropic.Good q6 true true q16) => have q62 := (fun (q60 : ¬Tropic.Promo q6 false q16 q14) => Tropic.Lin.finish q6 q17 true q16 true (Tropic.Pack.spot
                                                         (Nat.pow 13 6)) (Tropic.spot_intro q6 q17 6 q16 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6))
                                                         (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4))
                                                         (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
                                                         (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.spot
                                                         (Nat.pow 13 0)))) (@Tropic.Lin.plus q6 q17 _ q16 _ (Tropic.Lin.ofZero _ _ true q16 _ q41) _ (@Tropic.Lin.plus q6 q17 _ q16 _ (@Tropic.Lin.ofGood q6 q17 _ q16 _ _ _ q19 q20) _
                                                         (@Tropic.Lin.ofNotPromo q6 q17 q16 _ q14 _ (Tropic.spot_intro q6 q17 0 q14 13 rfl rfl) q60))) 0 (@Tropic.checked q6 q17 _ 13 rfl rfl) q39 :);
                                                         have q63 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q62) :); have q65 := (fun (q64 : Tropic.Good q6 false false q16) => q39 (Tropic.Step.of_zero _ _ true q64) :);
                                                         have q69 := (fun (q67 : @Eq (Obj.El (fixed ℝ)) q13 (@Scale.R.val G 1)) => have q68 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q13 q7) q67) :); (q39 q68 :) :);
                                                         have q70 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q3 1) (Iff.mpr (@Iff.refl _) q69) :); have q72 := (fun (q66 : ¬Tropic.Cmp q6 (Scale.v G) q7 q16) => @Iff.mp _ (@Not (@Not (@Grow
                                                         (Obj.El (fixed ℝ)) _ _ (Scale.v G) 1 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ q13 (@Scale.R.val G 1))))) (@Iff.refl _) q70 (@Iff.mpr _ _
                                                         (@Iff.refl _) q66) :); have q73 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q7 13 rfl rfl) _ _ (Tropic.spot_intro q6 q17 6 q16 13 rfl rfl)
                                                         (Classical.byContradiction q72) q10 (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q74 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q6 q17 6 q16 13 rfl rfl) _ _
                                                         (Tropic.spot_intro q6 q17 0 q14 13 rfl rfl) q63 q65 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q76 := (fun (q44 : ¬Tropic.Good q6 false false q2) => have q52 := (fun
                                                         (q50 : Tropic.Good q6 true true q2) => have q51 := (Tropic.Step.sign_zero q6 q2 (@And.left _ _ p) q50 :); (q44 q51 :) :); have q54 := (fun (q46 : ¬Tropic.Cmp q6 q12 q2 q7) =>
                                                         have q47 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q17 1 q7 13 rfl rfl) q46 :); have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 13 1))) q47 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q19 q20) :); have q49 := (Tropic.Lin.plus _ _ _ _ _
                                                         (@Tropic.Lin.ofZero q6 q17 _ q2 _ (@Tropic.Lin.radd q6 q17 _ _ q19 q7 _ (Tropic.spot_intro q6 q17 1 q7 13 rfl rfl) q2 _ (Tropic.spot_intro q6 q17 5 q2 13 rfl rfl)
                                                         (@Tropic.Op.subRow q6 q2 q7))) _ q48 :); (Tropic.Lin.finish q6 q17 true q2 true (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.spot_intro q6 q17 5 q2 13 rfl rfl) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) q49 0 (@Tropic.checked q6 q17 _ 13 rfl rfl) q52 :) :);
                                                         have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 5 q2 13 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q7 13 rfl rfl) (Classical.byContradiction q54) q44
                                                         (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q57 := (fun (q45 : ¬Tropic.Cmp q6 (Scale.v G) q2 q7) => have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                         (Tropic.spot_intro q6 q17 1 q7 13 rfl rfl) _ _ (Tropic.spot_intro q6 q17 5 q2 13 rfl rfl) q45 q10 _ q55 (@Tropic.checked q6 q17 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q56 :) :);
                                                         have q58 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q57) :); have q59 := (@Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q14) (@Iff.refl _) q58 :);
                                                         have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q14 13 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q7 13 rfl rfl) q59 (Tropic.Step.cmp_link _ q12 _ _ q63 q65) _
                                                         (Tropic.Mag.plus _ _ _ _ q73 _ q74) (@Tropic.checked q6 q17 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q75 :) :); have q78 := (fun (q43 : ¬Tropic.Cmp q6 (Scale.v G) q2 q7) =>
                                                         Tropic.Step.cmp_z _ _ _ _ q43 (Classical.byContradiction q76) :); have q79 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q78) :); have q80 := (@Iff.mp _
                                                         (¬Tropic.Cmp q6 (Scale.v G) q7 q14) (@Iff.refl _) q79 :); have q84 := (fun (q83 : ¬Tropic.Good q6 true false q16) => q39 (Tropic.Step.sign_cover _ _ q83) :);
                                                         have q85 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q17 6 q16 13 rfl rfl) (Classical.byContradiction q84) :); have q86 := (Tropic.Lin.plus _ _ _ _ _
                                                         (Tropic.Lin.ofZero _ _ true q7 _ q82) (Tropic.Pack.spot (Nat.pow 13 6)) q85 :); have q89 := (fun (q87 : Tropic.Cmp q6 q12 q7 q2) => Tropic.Step.cmp_link _ _ _ _ q87 q10
                                                         (Classical.byContradiction q76) :); have q90 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q17 5 q2 13 rfl rfl) q89 :); have q94 := (fun
                                                         (q81 : ¬Tropic.Promo q6 false q7 q14) => have q91 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q14 13 rfl rfl) q81 :); have q92 := (Tropic.Lin.plus _ _ _ _
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q90 (Tropic.Pack.spot (Nat.pow 13 0)) q91 :); (Tropic.Lin.finish q6 q17 true q7 true (Tropic.Pack.spot (Nat.pow 13 1))
                                                         (Tropic.spot_intro q6 q17 1 q7 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                         (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                         (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))))) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Lin.plus _ _ _ _ _ q86 _ q92) 0 (@Tropic.checked q6 q17 _ 13 rfl rfl) (Tropic.Step.pos_one q6) :) :);
                                                         have q95 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q94) :); have q97 := (fun (q42 : Tropic.Promo q6 false q16 q14) => have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                         (Tropic.spot_intro q6 q17 0 q14 13 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q7 13 rfl rfl) q80 (Tropic.Step.cmp_link _ q12 _ _ q95 q10) _ (@Tropic.Mag.plus q6 q17 _ _ q73 _
                                                         (@Tropic.Mag.weak q6 q17 _ q12 q16 _ (Tropic.spot_intro q6 q17 6 q16 13 rfl rfl) q14 _ (Tropic.spot_intro q6 q17 0 q14 13 rfl rfl) (@Tropic.Step.promo_cmp q6 q16 q14 _ q42) q65
                                                         (Tropic.Mag.twoMark q6 (Scale.v G)))) (@Tropic.checked q6 q17 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q96 :) :); have q98 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                         (Tropic.spot_intro q6 q17 0 q14 13 rfl rfl) q97 :); have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))
                                                         (@Tropic.Lin.ofGood q6 q17 _ q16 _ _ _ q19 q20) (Tropic.Pack.spot (Nat.pow 13 0)) q98 :); have q100 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q41) _ q99 :);
                                                         (Tropic.Lin.finish q6 q17 true q16 true (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.spot_intro q6 q17 6 q16 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.swap
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))))) (Tropic.Pack.plus
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.spot (Nat.pow 13 0)))) q100 0 (@Tropic.checked q6 q17 _ 13 rfl rfl) q39 :)
                                                       have q103 := @Iff.mpr (@LE.le (Obj.El (fixed ℝ)) _ q13 (@Scale.R.val G 1)) (Tropic.Good q6 true true q16) (Tropic.Op.leSub q6 q13 q7) (Classical.byContradiction q102)
                                                       have q126 := Tropic.Lin.ofZero _ _ false q15 _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q15 _ (Tropic.spot_intro q6 q17 2 q15 13 rfl rfl) q13 _
                                                         (Tropic.spot_intro q6 q17 3 q13 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 7 _ 13 rfl rfl) (@Tropic.Op.subRow q6 _ q13)))
                                                       have q127 := Tropic.spot_intro q6 q17 7 (Tropic.Step.zero q6) 13 rfl rfl
                                                       have q128 := Tropic.Lin.ofGood _ _ false q15 true _ _ q127 rfl
                                                       have q136 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
                                                       have q138 := fun (q1 : ¬(0 ≤ q3 ∧ q3 ≤ 1)) => have q106 := (fun (q38 : Tropic.Good q6 true false q13) => have q104 := (@Iff.mpr _ (Tropic.Good q6 true false q13)
                                                         (@RTrop.le G 0 q3) q38 :); (q1 (And.intro q104 (Iff.mpr (@RTrop.le G q3 1) q103)) :) :); have q108 := (fun (q33 : ¬Tropic.Promo q6 true q13 q14) =>
                                                         have q35 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q14 13 rfl rfl) q33 :); have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 5)) q34
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q17 _ q13 _ (@Tropic.Lin.radd q6 q17 q14 _
                                                         (@Tropic.spot_intro q6 q17 0 q14 13 rfl rfl) q13 _ (Tropic.spot_intro q6 q17 3 q13 13 rfl rfl) q2 _ (Tropic.spot_intro q6 q17 5 q2 13 rfl rfl)
                                                         (@Tropic.Op.subRow q6 q2 q13))) _ q36 :); (Tropic.Lin.finish q6 q17 true q13 false (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q6 q17 3 q13 13 rfl rfl) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) q37 0 (@Tropic.checked q6 q17 _ 13 rfl rfl) q106 :) :);
                                                         have q109 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q108) :); have q113 := (fun (q110 : Tropic.Good q6 false false q13) => have q111 := (@Iff.mpr _
                                                         (Tropic.Good q6 true false q13) (@RTrop.le G 0 q3) (Tropic.Step.of_zero q6 q13 false q110) :); (q1 (And.intro q111 (Iff.mpr (@RTrop.le G q3 1) q103)) :) :); have q119 := (fun
                                                         (q115 : @Eq (Obj.El (fixed ℝ)) (@Scale.R.val G 0) q13) => have q116 := (Tropic.Step.of_zero q6 q13 false (@Iff.mp _ _ (@Tropic.Op.eqZero q6 q13) q115) :); have q117 := (@Iff.mpr _
                                                         (Tropic.Good q6 true false q13) (@RTrop.le G 0 q3) q116 :); (q1 (And.intro q117 (Iff.mpr (@RTrop.le G q3 1) q103)) :) :); have q120 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0 q3)
                                                         (Iff.mpr (@Iff.refl _) q119) :); have q122 := (fun (q114 : ¬Tropic.Cmp q6 (Scale.v G) q7 q15) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q15) (@Iff.refl _) q120 (@Iff.mpr _ _
                                                         (@Iff.refl _) q114) :); have q123 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q7 13 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 q15 13 rfl rfl)
                                                         (Classical.byContradiction q122) q10 (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q124 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q6 q17 3 q13 13 rfl rfl) _ _
                                                         (Tropic.spot_intro q6 q17 0 q14 13 rfl rfl) q109 q113 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q131 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q122) q10 :);
                                                         have q133 := (fun (q125 : ¬Tropic.Cmp q6 q12 q15 q13) => have q129 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q17 3 q13 13 rfl rfl) q125 :);
                                                         have q130 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))) q128 (Tropic.Pack.spot (Nat.pow 13 3)) q129 :); (Tropic.Lin.finish q6 q17 false q15 true
                                                         (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q6 q17 2 q15 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
                                                         (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.spot
                                                         (Nat.pow 13 3)))) (Tropic.Lin.plus _ _ _ _ _ q126 _ q130) 0 (@Tropic.checked q6 q17 _ 13 rfl rfl) q131 :) :); have q134 := (Tropic.Mag.weak _ _ _ _ _ _
                                                         (Tropic.spot_intro q6 q17 2 q15 13 rfl rfl) _ _ (Tropic.spot_intro q6 q17 3 q13 13 rfl rfl) (Classical.byContradiction q133) q131 (Tropic.Mag.twoMark q6 (Scale.v G)) :);
                                                         have q135 := (Tropic.Mag.plus _ _ _ _ q123 _ (Tropic.Mag.plus _ _ _ _ q124 _ q134) :); have q137 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q14 13 rfl rfl) _ _
                                                         (Tropic.spot_intro q6 q17 1 q7 13 rfl rfl) q32 (Tropic.Step.cmp_link _ q12 _ _ q109 q113) _ q135 q136 :); (Tropic.Mag.finish _ _ q137 :)
                                                       exact Classical.byContradiction q138)
  exact (step i h).mul_left_nonneg bd.1 (by (set_option backward.isDefEq.respectTransparency false in
                                             let q2 := g (i + 1)
                                             have q4 := @Scale.instIsStrictOrderedRingR G
                                             let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
                                             let q6 := Tropic.Step.one q5
                                             have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                             have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) 0 q6 7 rfl rfl
                                             have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) 2 (Tropic.Op.sub q5 q2 q6) 7 rfl rfl
                                             have q12 := @Iff.mp (q2 ≤ 1) (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 q6)) (Tropic.Op.leSub q5 q2 q6) (And.right bd)
                                             have q14 := Tropic.Lin.ofGood q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) true q2 true (Tropic.Op.sub q5 q2 q6)
                                               (Tropic.Pack.spot (Nat.pow 7 2)) q11 q12
                                             let q18 := Scale.res G (hnatCast (Clock.q c))
                                             have q23 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) 1 q2 7 rfl rfl
                                             have q25 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 7 1))))) 7 rfl rfl
                                             have q27 := fun (q1 : ¬Grow (Clock.d c) q2 1) => have q20 := (fun (q17 : Tropic.Good q5 true true q2) => Tropic.Step.cmp_z q5 q18 q2 q6 q1 (Tropic.Step.sign_zero q5 q2 (And.left bd) q17) :);
                                               have q22 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 q6) => have q13 := (Tropic.Lin.ofSmall q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2)
                                               fun h => Tropic.Op.sub q5 q2 q6) }) true q2 true q6 (Tropic.Pack.spot (Nat.pow 7 0)) q10 q9 :); have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q13
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q14 :); have q16 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _
                                               (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q6 _ (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 q6))) _ q15 :);
                                               (Tropic.Lin.finish q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) true q2 true (Tropic.Pack.spot (Nat.pow 7 1))
                                               (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q16 0
                                               (@Tropic.checked q5 _ _ 7 rfl rfl) q20 :) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ q10 (Classical.byContradiction q22) (Tropic.Step.cmp_z q5 q18 q2 q6 q1)
                                               (Tropic.Mag.twoMark q5 q18) :); have q26 := (Tropic.Mag.forceOut q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h =>
                                               Tropic.Op.sub q5 q2 q6) }) q18 q18 q6 (Tropic.Pack.spot (Nat.pow 7 0)) q10 q2 (Tropic.Pack.spot (Nat.pow 7 1)) q23 q1 q8 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 7 1)))) q24 q25 :); (Tropic.Mag.finish _ _ q26 :)
                                             exact Classical.byContradiction q27))

theorem ascend_decay (f : ℕˢ → G.R) (a : ℝˢ) (l : 0 ≤ a) (r : a ≤ 1)
    (hn : (n : ℝˢ) ≼ₐ[(c.q : ℝˢ)] 1)
    (step : ∀ i < n, G.res a * f i ≤ₐ[c.d] f (i+1)) (lf : Legal f) :
    G.res (a^n) * f 0 ≤ₐ[c.d] f n := by
  have h := decay (lf := by exact fun I => plot_fun fun J r x a => Plot.app (Scale.legal_neg J) (Plot.app (lf J) a)) c (fun i => -f i) a l r hn (
                                              fun i w => by rw [mul_neg]; (set_option backward.isDefEq.respectTransparency false in
                                                                           have q2 := @Scale.instIsStrictOrderedRingR G
                                                                           let q3 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 }
                                                                           let q4 := Tropic.Step.one q3
                                                                           let q5 := max (Scale.res G a * f i - f (i + 1)) 0
                                                                           have q6 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.res G (hnatCast (Clock.q c))) q4 q5) (@Iff.refl _) (step _ w)
                                                                           let q8 := -f (i + 1) - -(Scale.res G a * f i)
                                                                           let q9 := max q8 0
                                                                           let q10 := Tropic.Op.sub q3 q9 (Tropic.Step.zero q3)
                                                                           let q11 : (Tropic.Basis q3) := { base := 27, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => q4) fun h => q9))
                                                                                                              (Tropic.fork q3 3 (fun h => q10) (Tropic.fork q3 4 (fun h => -f (i + 1)) fun h => f (i + 1)))) (Tropic.fork q3 8 (Tropic.fork q3 6
                                                                             (fun h => Tropic.Step.zero q3) (Tropic.fork q3 7 (fun h => -(Scale.res G a * f i)) fun h => Scale.res G a * f i)) (Tropic.fork q3 10 (Tropic.fork q3 9 (fun h =>
                                                                             q8) fun h => Tropic.Op.sub q3 q9 q8) (Tropic.fork q3 11 (fun h => Scale.res G a * f i - f (i + 1)) fun h => Tropic.Op.sub q3 q5 (Scale.res G a * f i - f
                                                                             (i + 1))))) }
                                                                           have q12 := Tropic.spot_intro q3 q11 7 (-(Scale.res G a * f i)) 27 rfl rfl
                                                                           have q13 := Tropic.spot_intro q3 q11 8 (Scale.res G a * f i) 27 rfl rfl
                                                                           have q14 := Tropic.spot_intro q3 q11 6 (Tropic.Step.zero q3) 27 rfl rfl
                                                                           have q15 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 (Tropic.Op.negRow q3 (Scale.res G a * f i))
                                                                           have q16 := Tropic.spot_intro q3 q11 4 (-f (i + 1)) 27 rfl rfl
                                                                           have q17 := Tropic.Op.subRow q3 (-f (i + 1)) (-(Scale.res G a * f i))
                                                                           have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q11 9 q8 27 rfl rfl) _ _ q12 _ _ q16 q17
                                                                           have q19 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzNeg _ _ _ q18)
                                                                           have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 4 _ 27 rfl rfl) _ _
                                                                             (@Tropic.spot_intro q3 _ 5 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 6 _ 27 rfl rfl) (@Tropic.Op.negRow q3 _))) _ q19
                                                                           have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q11 _ _ (@Tropic.spot_intro q3 q11 10 _ 27 rfl rfl) q8 _ (Tropic.spot_intro q3 q11 9 q8 27 rfl rfl) q9 _
                                                                             (@Tropic.spot_intro q3 q11 2 q9 27 rfl rfl) (@Tropic.Op.subRow q3 q9 q8)) _ (@Tropic.Lin.rzNeg q3 q11 _ (@Tropic.Lin.radd q3 q11 q10 _
                                                                             (@Tropic.spot_intro q3 q11 3 q10 27 rfl rfl) _ _ q14 q9 _ (@Tropic.spot_intro q3 q11 2 q9 27 rfl rfl) (@Tropic.Op.subRow q3 q9 _)))
                                                                           have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q11 _ _ (@Tropic.spot_intro q3 q11 11 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q3 q11 5 _ 27 rfl rfl) _ _ q13
                                                                             (@Tropic.Op.subRow q3 _ _)) _ (@Tropic.Lin.rzNeg q3 q11 _ (@Tropic.Lin.radd q3 q11 _ _ (@Tropic.spot_intro q3 q11 12 _ 27 rfl rfl) _ _
                                                                             (@Tropic.spot_intro q3 q11 11 _ 27 rfl rfl) q5 _ (@Tropic.spot_intro q3 q11 0 q5 27 rfl rfl) (@Tropic.Op.subRow q3 q5 _)))
                                                                           have q23 := Tropic.Lin.rzPlus _ _ _ q20 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q22)
                                                                           have q24 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) (Tropic.Step.zero q3))
                                                                           have q25 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q23) (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q14 q24)
                                                                           let q28 := Tropic.Step.two q3
                                                                           have q29 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q3 q11 _ (@Tropic.Lin.radd q3 q11 q10 _ (@Tropic.spot_intro q3 q11 3 q10 27 rfl rfl) _ _ q14 q9 _
                                                                             (Tropic.spot_intro q3 q11 2 q9 27 rfl rfl) (@Tropic.Op.subRow q3 q9 _)))
                                                                           have q31 := Tropic.Lin.ofGood _ _ false q9 false _ _ q14 rfl
                                                                           have q44 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q3 q11 12 _ 27 rfl rfl) (@Tropic.Op.maxX q3 _ _)
                                                                           have q55 := Tropic.Mag.rootMark q3 (Scale.res G (hnatCast (Clock.q c)))
                                                                           have q58 := Tropic.checked q3 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                             (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap
                                                                             (Tropic.Pack.spot (Nat.pow 27 3))))))) 27 rfl rfl
                                                                           have q60 := fun (q1 : ¬AlmostLE (Clock.d c) (-f (i + 1)) (-(Scale.res G a * f i))) => have q34 := (fun (q33 : ¬Tropic.Cmp q3 (Scale.res G (hnatCast
                                                                             (Clock.q c))) q4 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q33) :); have q35 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34)
                                                                             (Tropic.Step.cmp_z _ _ _ _ q6) :); have q37 := (fun (q27 : ¬Tropic.Cmp q3 q28 q9 q10) => have q30 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                             (Tropic.spot_intro q3 q11 3 q10 27 rfl rfl) q27 :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 6)) q31 (Tropic.Pack.spot
                                                                             (Nat.pow 27 3)) q30 :); (Tropic.Lin.finish q3 q11 false q9 false (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q3 q11 2 q9 27 rfl rfl) (Tropic.Pack.plus
                                                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                             (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q32) 0
                                                                             (@Tropic.checked q3 q11 _ 27 rfl rfl) q35 :) :); have q40 := (fun (q26 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q9 q8)) =>
                                                                             have q38 := (Tropic.Op.maxComp q3 q8 (Tropic.Step.zero q3) q26 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q35 q38 :) :);
                                                                             have q41 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q40) :); have q42 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _
                                                                             (@Tropic.spot_intro q3 q11 10 _ 27 rfl rfl) q41 :); have q50 := (fun (q47 : Tropic.Good q3 true true q10) => have q48 := (Tropic.Step.sign_zero _ q10
                                                                             (Tropic.Op.maxY q3 q8 (Tropic.Step.zero q3)) q47 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q35 q48 :) :); have q52 := (fun
                                                                             (q7 : ¬Tropic.Promo q3 true q10 q5) => have q43 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q11 0 q5 27 rfl rfl) q7 :);
                                                                             have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q43 (Tropic.Pack.spot (Nat.pow 27 12)) q44 :);
                                                                             have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) q42 _ q45 :); (Tropic.Lin.finish q3 q11 true q10 true (Tropic.Pack.spot
                                                                             (Nat.pow 27 3)) (@Tropic.spot_intro q3 _ 3 q10 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))))
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                             (Nat.pow 27 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap
                                                                             (Tropic.Pack.spot (Nat.pow 27 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot
                                                                             (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3))
                                                                             (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                             (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                             (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))))))) (Tropic.Pack.spot (Nat.pow 27 6)))
                                                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.spot
                                                                             (Nat.pow 27 12))))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q46) 0 (@Tropic.checked q3 q11 _ 27 rfl rfl) q50 :) :); have q53 := (Tropic.Step.promo_cmp _ _ _ _
                                                                             (Classical.byContradiction q52) :); have q54 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q35 :); have q56 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                             (Tropic.spot_intro q3 q11 1 q4 27 rfl rfl) _ _ (Tropic.spot_intro q3 q11 2 q9 27 rfl rfl) (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q6) q55 :);
                                                                             have q57 := (Tropic.Mag.plus _ _ _ _ q56 _ (@Tropic.Mag.plus q3 q11 _ _ (@Tropic.Mag.weak q3 q11 _ q28 q9 _ (Tropic.spot_intro q3 q11 2 q9 27 rfl rfl) q10 _
                                                                             (Tropic.spot_intro q3 q11 3 q10 27 rfl rfl) (Classical.byContradiction q37) q35 (@Tropic.Mag.twoMark q3 _)) _ (@Tropic.Mag.weak q3 q11 _ q28 q10 _
                                                                             (Tropic.spot_intro q3 q11 3 q10 27 rfl rfl) q5 _ (Tropic.spot_intro q3 q11 0 q5 27 rfl rfl) q53 q54 (@Tropic.Mag.twoMark q3 _))) :);
                                                                             have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q11 0 q5 27 rfl rfl) _ _ (Tropic.spot_intro q3 q11 1 q4 27 rfl rfl) q6
                                                                             (Tropic.Step.cmp_link _ q28 _ _ q53 q54) _ q57 q58 :); (Tropic.Mag.finish _ _ q59 :)
                                                                           exact Classical.byContradiction q60))
  rw [mul_neg] at h
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
   let q5 := Scale.res G (a ^ n) * f 0 - f n
   let q6 := max q5 0
   let q7 := Tropic.Op.sub q4 q6 (Tropic.Step.zero q4)
   let q8 : (Tropic.Basis q4) := { base := 27, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => max (-f n - -(Scale.res G (a ^ n) * f 0)) 0) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6))
                                     (Tropic.fork q4 3 (fun h => q7) (Tropic.fork q4 4 (fun h => q5) fun h => f n))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => Scale.res G (a ^ n) * f 0) (Tropic.fork q4 7 (fun h =>
     Tropic.Op.sub q4 q6 q5) fun h => Tropic.Step.zero q4)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => -f n) fun h => -(Scale.res G (a ^ n) * f 0)) (Tropic.fork q4 11 (fun h => -f n - -(Scale.res G (a ^ n) * f 0)) fun h =>
     Tropic.Op.sub q4 (max (-f n - -(Scale.res G (a ^ n) * f 0)) 0) (-f n - -(Scale.res G (a ^ n) * f 0))))) }
   have q9 := Tropic.spot_intro q4 q8 7 (Tropic.Op.sub q4 q6 q5) 27 rfl rfl
   have q10 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro q4 q8 4 q5 27 rfl rfl) _ _ (Tropic.spot_intro q4 q8 2 q6 27 rfl rfl) (Tropic.Op.subRow q4 q6 q5)
   have q11 := Tropic.spot_intro q4 q8 8 (Tropic.Step.zero q4) 27 rfl rfl
   have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 3 q7 27 rfl rfl) _ _ q11 _ _ (Tropic.spot_intro q4 q8 2 q6 27 rfl rfl) (Tropic.Op.subRow q4 q6 (Tropic.Step.zero q4))
   have q13 := Tropic.Lin.rzPlus _ _ _ q10 _ (Tropic.Lin.rzNeg _ _ _ q12)
   have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ q5 _ (@Tropic.spot_intro q4 _ 4 q5 27 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 5 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 6 _ 27 rfl rfl)
     (@Tropic.Op.subRow q4 _ _))) _ q13
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 9 (-f n) 27 rfl rfl) _ _ (Tropic.spot_intro q4 q8 5 (f n) 27 rfl rfl) _ _ q11 (Tropic.Op.negRow q4 (f n))
   have q16 := Tropic.Lin.rzPlus _ _ _ q15 _ (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 _ _ (@Tropic.spot_intro q4 q8 10 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q8 6 _ 27 rfl rfl) _ _ q11 (@Tropic.Op.negRow q4 _)))
   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q8 _ _ (@Tropic.spot_intro q4 q8 11 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q8 10 _ 27 rfl rfl) _ _ (Tropic.spot_intro q4 q8 9 (-f n) 27 rfl rfl) (@Tropic.Op.subRow q4 _ _)) _
     (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 _ _ (@Tropic.spot_intro q4 q8 12 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q8 11 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q8 0 _ 27 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
   have q18 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
   have q19 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) (Tropic.Step.zero q4))
   have q20 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q18) (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q11 q19)
   let q23 := Tropic.Step.two q4
   have q28 := Tropic.Lin.ofGood _ _ false q6 false _ _ q11 rfl
   have q31 := Tropic.checked q4 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 2)) 1))) 27 rfl rfl
   have q39 := Tropic.Lin.ofGood _ _ true q7 false _ _ (@Tropic.spot_intro q4 q8 12 _ 27 rfl rfl) (@Tropic.Op.maxX q4 _ _)
   have q50 := Tropic.spot_intro q4 q8 1 (Tropic.Step.one q4) 27 rfl rfl
   have q51 := Tropic.Mag.rootMark q4 (Scale.res G (hnatCast (Clock.q c)))
   have q54 := Tropic.spot_intro q4 q8 0 (max (-f n - -(Scale.res G (a ^ n) * f 0)) 0 :) 27 rfl rfl
   have q55 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.res G (hnatCast (Clock.q c))) (Tropic.Step.one q4) (max (-f n - -(Scale.res G (a ^ n) * f 0)) 0) :) (@Iff.refl _) h
   have q56 := Tropic.checked q4 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))))) 27 rfl rfl
   have q58 := fun (q1 : (¬AlmostLE (Clock.d c) (Scale.res G (a ^ n) * f 0) (f n) :)) => have q25 := (fun (q24 : ¬Tropic.Cmp q4 (Scale.res G (hnatCast (Clock.q c))) (Tropic.Step.one q4) q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q24) :);
     have q26 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q25) (@Tropic.Step.cmp_z q4 _ _ _ (@Iff.mp _ _ (@Iff.refl _) h)) :); have q33 := (fun (q22 : ¬Tropic.Cmp q4 q23 q6 q7) =>
     have q27 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q8 3 q7 27 rfl rfl) q22 :); have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 8)) q28 (Tropic.Pack.spot (Nat.pow 27 3)) q27 :);
     have q30 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q8 _ q6 _ (Tropic.Lin.rzNeg _ _ _ q12)) _ q29 :); (Tropic.Lin.finish q4 q8 false q6 false (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q4 q8 2 q6 27 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 3)))) q30 0 q31 q26 :) :); have q36 := (fun (q21 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 q6 q5)) => have q34 := (Tropic.Op.maxComp q4 q5 (Tropic.Step.zero q4) q21 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q26 q34 :) :); have q37 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q36) :); have q45 := (fun (q42 : Tropic.Good q4 true true q7) =>
     have q43 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxY q4 q5 (Tropic.Step.zero q4)) q42 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q26 q43 :) :); have q47 := (fun (q2 : (¬Tropic.Promo q4 true q7 (max
     (-f n - -(Scale.res G (a ^ n) * f 0)) 0) :)) => have q38 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q4 q8 0 _ 27 rfl rfl) q2 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 0))) q38 (Tropic.Pack.spot (Nat.pow 27 12)) q39 :); have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q9 q37) _ q40 :);
     (Tropic.Lin.finish q4 q8 true q7 true (Tropic.Pack.spot (Nat.pow 27 3)) (@Tropic.spot_intro q4 _ 3 q7 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7))
     (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot
     (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))))))) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 0))) (Tropic.Pack.spot (Nat.pow 27 12))))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q41) 0 (@Tropic.checked q4 q8 _ 27 rfl rfl) q45 :) :); have q48 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q47) :);
     have q49 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q26 :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _ q50 _ _ (Tropic.spot_intro q4 q8 2 q6 27 rfl rfl) (Classical.byContradiction q25) (@Tropic.Step.cmp_z q4 _ _ _
     (@Iff.mp _ _ (@Iff.refl _) h)) q51 :); have q53 := (Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.plus q4 q8 _ _ (@Tropic.Mag.weak q4 q8 _ q23 q6 _ (Tropic.spot_intro q4 q8 2 q6 27 rfl rfl) q7 _ (Tropic.spot_intro q4 q8 3 q7 27 rfl rfl)
     (Classical.byContradiction q33) q26 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q8 _ q23 q7 _ (Tropic.spot_intro q4 q8 3 q7 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q8 0 _ 27 rfl rfl) q48 q49 (@Tropic.Mag.twoMark q4 _))) :);
     have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ q50 q55 (Tropic.Step.cmp_link _ q23 _ _ q48 q49) _ q53 q56 :); (Tropic.Mag.finish _ _ q57 :)
   exact Classical.byContradiction q58)

/-- A fixed-away-from-one contraction raised internally. -/
theorem geometric {a : ℝˢ} (p : 0 < a) (l : 1 ≼ a) (r : a < 1) (g : 1 ≼ 1-a) (n : ℕˢ) :
    let e := ((2^n : ℕˢ) : ℝˢ)
    let b := (a^n)⁻¹
    0 < a^n ∧ a^n ≤ 1 ∧ b ≼ₐ[e] 1 ∧ e ≼ₐ[b] 1 := by
  obtain ⟨k,h⟩ := (show a⁻¹ ≼ 1 by (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                    have q7 := fun (q3 : Tropic.Good q5 false false (Tropic.Step.one q5)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                    let q8 := Tropic.Step.two q5
                                    have q9 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => a⁻¹) fun h => a) }) 0 (Tropic.Step.one q5) 9 rfl rfl
                                    have q10 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.ofOne _ _ _ q9)
                                    have q15 := fun (q11 : Tropic.Good q5 false false a) => have q12 := (Iff.mpr (Tropic.Step.inv_good q5 a (a⁻¹) rfl false false) q11 :); have q13 := (Iff.mp (Tropic.Step.inv_good q5 a (a⁻¹) rfl true true)
                                      (Tropic.Step.of_zero q5 (a⁻¹) true q12) :); (@Iff.mp (0 < a) (¬Tropic.Good q5 true true a) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) a) p q13 :)
                                    have q16 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => a⁻¹) fun h => a) }) 2 a 9 rfl rfl
                                    have q17 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => a⁻¹) fun h => a) }) 1 (a⁻¹) 9 rfl rfl
                                    have q18 := Tropic.Mag.ofInv _ _ _ _ q16 _ _ q17 (@Eq.refl (Obj.El (fixed ℝ)) (a⁻¹)) q15
                                    have q19 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q18)
                                    have q20 := Tropic.Mag.plus _ _ _ _ q19 _ (@Tropic.Mag.weak q5 _ q8 q8 _ _ q9 a _ q16 l q7 (@Tropic.Mag.rootMark q5 q8))
                                    have q21 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q10 2) _ q20
                                    have q22 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => a⁻¹) fun h => a) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 0)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))))) 9 rfl rfl
                                    have q24 := fun (q1 : ¬Grow 2 a⁻¹ 1) => have q23 := (Tropic.Mag.forceOut _ _ _ q8 _ _ q9 _ _ q17 q1 q7 _ q21 q22 :); (Tropic.Mag.finish _ _ q23 :)
                                    exact Classical.byContradiction q24))
  obtain ⟨m,w⟩ := (show 1 ≼ a⁻¹-1 by rw [show a⁻¹-1 = (1-a)/a by field_simp]; (set_option backward.isDefEq.respectTransparency false in
                                                                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                               let q3 := 1 - a
                                                                               have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                               let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                               let q7 := Tropic.Step.one q5
                                                                               have q9 := fun (q6 : Tropic.Good q5 false false q3) => have q8 := (@Iff.mpr _ (Tropic.Good q5 true true q3) (Tropic.Op.leSub q5 q7 a)
                                                                                 (Tropic.Step.of_zero q5 q3 true q6) :); (@Iff.mp (a < 1) _ (Tropic.Op.ltNot q5 a q7) r q8 :)
                                                                               let q11 := Tropic.Op.inv q5 a
                                                                               have q13 := fun (q10 : Tropic.Good q5 false false q11) => @Iff.mp (0 < a) (¬Tropic.Good q5 true true a) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) a) p
                                                                                 (@Iff.mp _ _ (@Tropic.Step.inv_good q5 a q11 rfl _ _) (@Tropic.Step.of_zero q5 q11 _ q10))
                                                                               have q14 := Tropic.Step.prod_nz q5 q3 q11 (q3 / a) (Tropic.Op.divRow q5 q3 a) q9 q13
                                                                               let q15 := Tropic.Step.two q5
                                                                               have q16 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q3 / a) fun h => q7) (Tropic.fork q5 2 (fun h => a)
                                                                                 (Tropic.fork q5 3 (fun h => q11) fun h => q3)) }) 1 q7 13 rfl rfl
                                                                               have q17 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q16)
                                                                               have q22 := fun (q18 : Tropic.Good q5 false false a) => have q19 := (Iff.mpr (Tropic.Step.inv_good q5 a q11 rfl false false) q18 :); have q20 := (Iff.mp
                                                                                 (Tropic.Step.inv_good q5 a q11 rfl true true) (Tropic.Step.of_zero _ _ true q19) :);
                                                                                 (@Iff.mp (0 < a) (¬Tropic.Good q5 true true a) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) a) p q20 :)
                                                                               have q23 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q3 / a) fun h => q7) (Tropic.fork q5 2 (fun h => a)
                                                                                 (Tropic.fork q5 3 (fun h => q11) fun h => q3)) }) 2 a 13 rfl rfl
                                                                               have q24 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q3 / a) fun h => q7) (Tropic.fork q5 2 (fun h => a)
                                                                                 (Tropic.fork q5 3 (fun h => q11) fun h => q3)) }) 3 q11 13 rfl rfl
                                                                               have q25 := Tropic.Mag.ofInv _ _ _ _ q23 _ _ q24 (@Eq.refl (Obj.El (fixed ℝ)) q11) q22
                                                                               have q26 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q15 _ q17) _ (Tropic.Mag.ofUnit _ _ q15 _ q25)
                                                                               have q27 := Tropic.Mag.ofUnit _ _ q15 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofMul q5 _ q3 _ (@Tropic.spot_intro q5 _ 4 q3 13 rfl rfl) q11 _ q24 _ _
                                                                                 (@Tropic.spot_intro q5 _ 0 _ 13 rfl rfl) (Tropic.Op.divRow q5 q3 a) q14))
                                                                               have q29 := Tropic.Lin.ofZero _ _ true a _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ q3 _ (@Tropic.spot_intro q5 _ 4 q3 13 rfl rfl) a _ q23 q7 _ q16
                                                                                 (@Tropic.Op.subRow q5 q7 a)))
                                                                               have q32 := fun (q30 : ¬Tropic.Good q5 true false q3) => @Iff.mp (a < 1) _ (Tropic.Op.ltNot q5 a q7) r (@Iff.mpr _ _ (Tropic.Op.leSub q5 q7 a)
                                                                                 (@Tropic.Step.sign_cover q5 q3 q30))
                                                                               have q33 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q3 / a) fun h => q7) (Tropic.fork q5 2 (fun h => a)
                                                                                 (Tropic.fork q5 3 (fun h => q11) fun h => q3)) }) 4 q3 13 rfl rfl
                                                                               have q34 := Tropic.Lin.ofGood _ _ _ a _ _ _ q33 (Classical.byContradiction q32)
                                                                               have q37 := fun (q28 : ¬Tropic.Cmp q5 q15 a q7) => have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))
                                                                                 (Tropic.Lin.ofSmall _ _ true _ true _ _ q16 q28) (Tropic.Pack.spot (Nat.pow 13 4)) q34 :);
                                                                                 (Tropic.Lin.finish q5 ({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q3 / a) fun h => q7) (Tropic.fork q5 2 (fun h => a) (Tropic.fork q5 3
                                                                                    (fun h => q11) fun h => q3)) }) true a true (Tropic.Pack.spot (Nat.pow 13 2)) q23 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                    (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus
                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q35) 0
                                                                                    (@Tropic.checked q5 _ _ 13 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) a) p) :)
                                                                               have q38 := Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ q16 (Classical.byContradiction q37) q22 (Tropic.Mag.rootMark q5 q15)
                                                                               have q41 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q3 / a) fun h => q7) (Tropic.fork q5 2 (fun h => a)
                                                                                 (Tropic.fork q5 3 (fun h => q11) fun h => q3)) }) 0 (q3 / a) 13 rfl rfl
                                                                               have q42 := Tropic.checked q5 ({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q3 / a) fun h => q7) (Tropic.fork q5 2 (fun h => a)
                                                                                 (Tropic.fork q5 3 (fun h => q11) fun h => q3)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                 (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
                                                                                 (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot
                                                                                 (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap
                                                                                 (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))))) 13 rfl rfl
                                                                               have q44 := fun (q1 : ¬Grow 2 1 (q3 / a)) => have q39 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q15 q15 q7 _ q16 q3 _
                                                                                 (@Tropic.spot_intro q5 _ 4 q3 13 rfl rfl) g (@Tropic.Step.cmp_z q5 q15 q7 _ q1) (@Tropic.Mag.rootMark q5 q15)) _ q38 :);
                                                                                 have q40 := (Tropic.Mag.plus _ _ _ _ q26 _ (Tropic.Mag.plus _ _ _ _ q27 _ q39) :);
                                                                                 have q43 := (Tropic.Mag.forceOut _ _ _ q15 _ _ q41 _ _ q16 q1 q14 _ q40 q42 :); (Tropic.Mag.finish _ _ q43 :)
                                                                               exact Classical.byContradiction q44))
  refine ⟨by (suffices q0 : ∀ {a : ℝ}, 0 < a → ∀ (n : ℕ), 0 < a ^ n from (by
                 set_option backward.isDefEq.respectTransparency false in
                 have q25 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q23 := (fun
                   (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 a q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :);
                   have q22 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q7.stage)
                   (@Transfer.tr_std q7.stage ℝ 0) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q20 := (fun
                   (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q7.stage n q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _
                   (@instPowHy._proof_1 ℝ ℕ NPow.toPow a n) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (a ^ n :) _ (fun i => q2 (q7.run i) ^ q9 i :) q11 q14 :); have q16 := (Transfer.Prog.tr_readProp _
                   (fun ρ => ρ.1.2 < ρ.2) _ _ q15 :); have q18 := (fun (q17 : ShelfModel.Sample) => q0 (q8 q17) (q9 q17) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q16 q18) :) :); (Transfer.dischargeFixed _ _ _ _ _
                   (@Transfer.tr_std q7.stage Type ℕ) q20 :) :); (Transfer.dischargeProof _ _ _ p _ q6 q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q23 :)
                 exact Transfer.doneClose _ _ q25); clear a p l r g n h w; intro a p n); positivity,(power_range n p.le r.le).2, ⟨k,?_⟩, ⟨2^m,?_⟩⟩
  · (suffices q0 : ∀ {x11 : ℝ}, (0 < x11) → (@LE.le ℝ instDistribLatticeOfLinearOrder.toSemilatticeInf.toLE (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (x11⁻¹)) (@HMul.hMul ℝ ℝ ℝ
       (@instHMul ℝ Real.instField.toDivisionRing.toMonoidWithZero.toMulOneClass.toMul) (@HPow.hPow ℝ ℕ ℝ (@instHPow ℝ ℕ (@NPow.toPow ℝ Real.instField.toDivisionRing.toMonoidWithZero.toNPow)) (@max ℝ
       (@SemilatticeSup.toMax ℝ instDistribLatticeOfLinearOrder.toSemilatticeSup) (@Nat.cast ℝ Real.instField.toDivisionRing.toNonAssocSemiring.toAddCommMonoidWithOne.toNatCast (nat_lit 2))
       (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (Nat.cast (nat_lit 2)))) k) (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ 1))) → ∀ (x14 : ℕ), @LE.le ℝ instDistribLatticeOfLinearOrder.toSemilatticeInf.toLE
       (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ ((x11 ^ x14)⁻¹)) (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ Real.instField.toDivisionRing.toMonoidWithZero.toMulOneClass.toMul) (@HPow.hPow ℝ ℕ ℝ (@instHPow ℝ ℕ
       (@NPow.toPow ℝ Real.instField.toDivisionRing.toMonoidWithZero.toNPow)) (@max ℝ (@SemilatticeSup.toMax ℝ instDistribLatticeOfLinearOrder.toSemilatticeSup)
       (@Nat.cast ℝ Real.instField.toDivisionRing.toNonAssocSemiring.toAddCommMonoidWithOne.toNatCast (nat_lit 2)) (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (Nat.cast (Nat.cast (nat_lit 2) ^ x14)))) k)
       (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ 1)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed ℝ
        have q10 := @internal_abs ℝ Real.linearOrder Real.instAddGroup (a⁻¹)
        have q18 := fun (q11 : ShelfModel.Stage) => have q16 := (fun (q12 : ShelfModel.Sample → ℝ) (q13 : Rep q11 a⁻¹ q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (a⁻¹) _ q12 (@Transfer.Prog.models_empty q11) q13 :);
          have q15 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q4 _ q14 (@Transfer.tr_std q11 Type ℝ) :); (Transfer.doneBase q11 _ q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type ℝ) q16 :)
        have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q25 : (Obj.El q4) := max 2 |2|
        let q26 := q25 ^ k
        have q27 := @instMulHy._proof_1 ℝ Real.instField.toDivisionRing.toMonoidWithZero.toMulOneClass.toMul q26 (|1|)
        have q28 := @instNPowHy._proof_1 ℝ Real.instField.toDivisionRing.toMonoidWithZero.toNPow k q25
        have q29 := @instMaxHy._proof_1 ℝ SemilatticeSup.toMax 2 (|2|)
        have q31 := @internal_abs ℝ Real.linearOrder Real.instAddGroup 2
        have q39 := fun (q32 : ShelfModel.Stage) => have q37 := (fun (q33 : ShelfModel.Sample → ℝ) (q34 : @Rep q32 q4 (fun i => ℝ) 2 q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 2 _ q33
          (@Transfer.Prog.models_empty q32) q34 :); have q36 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q4 _ q35 (@Transfer.tr_std q32 Type ℝ) :); (Transfer.doneBase q32 _ q36 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 Type ℝ) q37 :)
        have q45 := @internal_abs ℝ Real.linearOrder Real.instAddGroup 1
        have q53 := fun (q46 : ShelfModel.Stage) => have q51 := (fun (q47 : ShelfModel.Sample → ℝ) (q48 : @Rep q46 q4 (fun i => ℝ) 1 q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 1 _ q47
          (@Transfer.Prog.models_empty q46) q48 :); have q50 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q4 _ q49 (@Transfer.tr_std q46 Type ℝ) :); (Transfer.doneBase q46 _ q50 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 Type ℝ) q51 :)
        let q63 := a ^ n
        have q64 := @internal_abs ℝ Real.linearOrder Real.instAddGroup (q63⁻¹)
        have q72 := fun (q65 : ShelfModel.Stage) => have q70 := (fun (q66 : ShelfModel.Sample → ℝ) (q67 : Rep q65 q63⁻¹ q66) => have q68 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (q63⁻¹) _ q66
          (@Transfer.Prog.models_empty q65) q67 :); have q69 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q4 _ q68 (@Transfer.tr_std q65 Type ℝ) :); (Transfer.doneBase q65 _ q69 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65 Type ℝ) q70 :)
        let q79 : (Hy ℝ) := hnatCast (2 ^ n)
        let q80 := |q79|
        let q81 := max 2 q80
        let q82 := q81 ^ k
        have q83 := @instMulHy._proof_1 ℝ Real.instField.toDivisionRing.toMonoidWithZero.toMulOneClass.toMul q82 (|1|)
        have q84 := @instNPowHy._proof_1 ℝ Real.instField.toDivisionRing.toMonoidWithZero.toNPow k q81
        have q86 := @internal_abs ℝ Real.linearOrder Real.instAddGroup q79
        have q94 := fun (q87 : ShelfModel.Stage) => have q92 := (fun (q88 : ShelfModel.Sample → ℝ) (q89 : Rep q87 q79 q88) => have q90 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q79 _ q88 (@Transfer.Prog.models_empty q87) q89 :);
          have q91 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q4 _ q90 (@Transfer.tr_std q87 Type ℝ) :); (Transfer.doneBase q87 _ q91 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q87 Type ℝ) q92 :)
        have q95 := @hnatCast._proof_1 ℝ Real.instNatCast ((2 ^ n : (Obj.El (fixed ℕ))) :)
        have q104 := @internal_abs ℝ Real.linearOrder Real.instAddGroup 1
        have q112 := fun (q105 : ShelfModel.Stage) => have q110 := (fun (q106 : ShelfModel.Sample → ℝ) (q107 : @Rep q105 q4 (fun i => ℝ) 1 q106) => have q108 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 1 _ q106
          (@Transfer.Prog.models_empty q105) q107 :); have q109 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q4 _ q108 (@Transfer.tr_std q105 Type ℝ) :); (Transfer.doneBase q105 _ q109 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q105 Type ℝ) q110 :)
        have q127 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q125 := (fun (q2 : ShelfModel.Sample → ℝ)
          (q3 : Rep q1 a q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q6 :); have q124 := (fun (q8 : Reidx q1)
          (q9 : ∀ (i : ShelfModel.Sample), 0 < q2 (q8.run i)) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :);
          have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv a) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (a⁻¹) _ (fun i => (q2 (q8.run i))⁻¹)
          (@Transfer.Prog.models_empty q8.stage) q20 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q18) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (|a⁻¹|) _ (fun i => |(q2
          (q8.run i))⁻¹|) (@Transfer.Prog.models_empty q8.stage) (Transfer.rep_rewrite _ _ _ q10 _ _ q22) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q8.stage)
          (@Transfer.tr_std q8.stage ℝ (Nat.cast 2)) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q8.stage) (@Transfer.tr_std q8.stage ℝ (Nat.cast 2)) :);
          have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q39) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (|2|) _ (fun i => |Nat.cast 2|) q30 (Transfer.rep_rewrite _ _ _ q31 _ _ q41) :);
          have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q25 _ (fun i => max (Nat.cast 2) |Nat.cast 2|) (@Transfer.Prog.models_empty q8.stage) (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q42) :);
          have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q26 _ ((fun i => max (Nat.cast 2) |Nat.cast 2| ^ k : (ShelfModel.Sample → ℝ)) :) (@Transfer.Prog.models_empty q8.stage) (Transfer.Prog.rep_read _ _ _ _ _ q28 _ q43) :);
          have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q8.stage) (@Transfer.tr_std q8.stage ℝ 1) :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q53) _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (|1|) _ (fun i => |1|) q44 (Transfer.rep_rewrite _ _ _ q45 _ _ q55) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _
          (q26 * |1|) _ ((fun i => max (Nat.cast 2) |Nat.cast 2| ^ k * |1| : (ShelfModel.Sample → ℝ)) :) q23 (Transfer.Prog.rep_read _ _ _ _ _ q27 _ q56) :); have q58 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q57 :);
          have q123 := (fun (q59 : Reidx q8.stage) (q60 : (∀ (i : ShelfModel.Sample), |(q2 (q8.run (q59.run i)))⁻¹| ≤ max (Nat.cast 2) |Nat.cast 2| ^ k * |1| :)) => have q85 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 2 _ (fun i =>
          Nat.cast 2) (@Transfer.Prog.models_empty q59.stage) (@Transfer.tr_std q59.stage ℝ (Nat.cast 2)) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q59.stage)
          (@Transfer.tr_std q59.stage ℝ 1) :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q112) _ q113 :); have q121 := (fun (q61 : ShelfModel.Sample → ℕ) (q62 : Rep q59.stage n q61) =>
          have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℝ ℕ NPow.toPow a n) _ (@Transfer.Prog.models_push _ _ _ _ _ n _ q61 (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ a _ _ (@Transfer.Prog.models_empty q59.stage)
          (@Rep.reidx _ q4 _ a _ (Rep.reidx q3 q8) q59)) q62) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q63 _ (fun i => q2 (q8.run (q59.run i)) ^ q61 i :) (@Transfer.Prog.models_empty q59.stage) q73 :);
          have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv q63) _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (q63⁻¹) _ (fun i => (q2 (q8.run (q59.run i)) ^ q61 i)⁻¹ :)
          (@Transfer.Prog.models_empty q59.stage) q75 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q72) _ q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (|q63⁻¹|) _ (fun i => |(q2 (q8.run
          (q59.run i)) ^ q61 i)⁻¹| :) (@Transfer.Prog.models_empty q59.stage) (Transfer.rep_rewrite _ _ _ q64 _ _ q77) :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 n) _
          (@Transfer.Prog.models_push _ _ _ _ _ n _ q61 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q59.stage) (@Transfer.tr_std _ ℕ _)) q62) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ ((2 ^ n : (Obj.El (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ q61 i : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q59.stage) q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q79 _ ((fun i =>
          Nat.cast (Nat.cast 2 ^ q61 i) : (ShelfModel.Sample → ℝ)) :) (@Transfer.Prog.models_empty q59.stage) (Transfer.Prog.rep_read _ _ _ _ _ q95 _ q97) :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q94) _ q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q80 _ ((fun i => |Nat.cast (Nat.cast 2 ^ q61 i)| : (ShelfModel.Sample → ℝ)) :) q85 (Transfer.rep_rewrite _ _ _ q86 _ _ q99) :);
          have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ SemilatticeSup.toMax 2 q80) _ q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q81 _ ((fun i => max (Nat.cast 2) |Nat.cast
          (Nat.cast 2 ^ q61 i)| : (ShelfModel.Sample → ℝ)) :) (@Transfer.Prog.models_empty q59.stage) q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q82 _ ((fun i => max (Nat.cast 2) |Nat.cast
          (Nat.cast 2 ^ q61 i)| ^ k : (ShelfModel.Sample → ℝ)) :) (@Transfer.Prog.models_empty q59.stage) (Transfer.Prog.rep_read _ _ _ _ _ q84 _ q102) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (|1|) _ (fun i =>
          |1|) q103 (Transfer.rep_rewrite _ _ _ q104 _ _ q114) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (q82 * |1|) _ ((fun i => max (Nat.cast 2) |Nat.cast
          (Nat.cast 2 ^ q61 i)| ^ k * |1| : (ShelfModel.Sample → ℝ)) :) q78 (Transfer.Prog.rep_read _ _ _ _ _ q83 _ q115) :); have q117 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q116 :); have q119 := (fun
          (q118 : ShelfModel.Sample) => q0 (q9 (q59.run q118)) (q60 q118) (q61 q118) :); (Transfer.doneBase q59.stage _ (Transfer.finish _ _ q117 q119) :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q59.stage Type ℕ) q121 :) :); (Transfer.dischargeProof _ _ _ h _ q58 q123 :) :); (Transfer.dischargeProof _ _ _ p _ q7 q124 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q125 :)
        exact Transfer.doneClose _ _ q127); clear a p l r g n h w; intro a p h n)
    norm_num [abs_of_pos p, ←inv_pow] at *
    apply le_trans _ (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _)
    rw [pow_right_comm]
    gcongr
  · (suffices q0 : ∀ {x11 : ℝ}, (0 < x11) → (x11 < 1) → (@LE.le ℝ instDistribLatticeOfLinearOrder.toSemilatticeInf.toLE (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ 1) (@HMul.hMul ℝ ℝ ℝ
       (@instHMul ℝ Real.instField.toDivisionRing.toMonoidWithZero.toMulOneClass.toMul) (@HPow.hPow ℝ ℕ ℝ (@instHPow ℝ ℕ (@NPow.toPow ℝ Real.instField.toDivisionRing.toMonoidWithZero.toNPow)) (@max ℝ
       (@SemilatticeSup.toMax ℝ instDistribLatticeOfLinearOrder.toSemilatticeSup) (@Nat.cast ℝ Real.instField.toDivisionRing.toNonAssocSemiring.toAddCommMonoidWithOne.toNatCast (nat_lit 2))
       (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (Nat.cast (nat_lit 2)))) m) (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (x11⁻¹ - 1)))) → ∀ (x15 : ℕ), @LE.le ℝ instDistribLatticeOfLinearOrder.toSemilatticeInf.toLE
       (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (Nat.cast (Nat.cast (nat_lit 2) ^ x15))) (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ Real.instField.toDivisionRing.toMonoidWithZero.toMulOneClass.toMul) (@HPow.hPow ℝ ℕ ℝ (@instHPow ℝ ℕ
       (@NPow.toPow ℝ Real.instField.toDivisionRing.toMonoidWithZero.toNPow)) (@max ℝ (@SemilatticeSup.toMax ℝ instDistribLatticeOfLinearOrder.toSemilatticeSup)
       (@Nat.cast ℝ Real.instField.toDivisionRing.toNonAssocSemiring.toAddCommMonoidWithOne.toNatCast (nat_lit 2)) (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ ((x11 ^ x15)⁻¹))) (2 ^ m))
       (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ 1)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed ℝ
        have q15 := @internal_abs ℝ Real.linearOrder Real.instAddGroup 1
        have q23 := fun (q16 : ShelfModel.Stage) => have q21 := (fun (q17 : ShelfModel.Sample → ℝ) (q18 : @Rep q16 q4 (fun i => ℝ) 1 q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 1 _ q17
          (@Transfer.Prog.models_empty q16) q18 :); have q20 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q4 _ q19 (@Transfer.tr_std q16 Type ℝ) :); (Transfer.doneBase q16 _ q20 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type ℝ) q21 :)
        have q27 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q28 : (Obj.El q4) := max 2 |2|
        let q29 := q28 ^ m
        let q30 := a⁻¹ - 1
        let q31 := |q30|
        have q32 := @instMulHy._proof_1 ℝ Real.instField.toDivisionRing.toMonoidWithZero.toMulOneClass.toMul q29 q31
        have q33 := @instNPowHy._proof_1 ℝ Real.instField.toDivisionRing.toMonoidWithZero.toNPow m q28
        have q34 := @instMaxHy._proof_1 ℝ SemilatticeSup.toMax 2 (|2|)
        have q36 := @internal_abs ℝ Real.linearOrder Real.instAddGroup 2
        have q44 := fun (q37 : ShelfModel.Stage) => have q42 := (fun (q38 : ShelfModel.Sample → ℝ) (q39 : @Rep q37 q4 (fun i => ℝ) 2 q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 2 _ q38
          (@Transfer.Prog.models_empty q37) q39 :); have q41 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q4 _ q40 (@Transfer.tr_std q37 Type ℝ) :); (Transfer.doneBase q37 _ q41 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q37 Type ℝ) q42 :)
        have q50 := @internal_abs ℝ Real.linearOrder Real.instAddGroup q30
        have q58 := fun (q51 : ShelfModel.Stage) => have q56 := (fun (q52 : ShelfModel.Sample → ℝ) (q53 : Rep q51 q30 q52) => have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q30 _ q52 (@Transfer.Prog.models_empty q51) q53 :);
          have q55 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q4 _ q54 (@Transfer.tr_std q51 Type ℝ) :); (Transfer.doneBase q51 _ q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51 Type ℝ) q56 :)
        let q73 : (Hy ℝ) := hnatCast (2 ^ n)
        have q74 := @internal_abs ℝ Real.linearOrder Real.instAddGroup q73
        have q82 := fun (q75 : ShelfModel.Stage) => have q80 := (fun (q76 : ShelfModel.Sample → ℝ) (q77 : Rep q75 q73 q76) => have q78 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q73 _ q76 (@Transfer.Prog.models_empty q75) q77 :);
          have q79 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q4 _ q78 (@Transfer.tr_std q75 Type ℝ) :); (Transfer.doneBase q75 _ q79 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q75 Type ℝ) q80 :)
        have q83 := @hnatCast._proof_1 ℝ Real.instNatCast ((2 ^ n : (Obj.El (fixed ℕ))) :)
        let q89 := (a ^ n)⁻¹
        let q90 := max 2 |q89|
        let q91 := q90 ^ 2 ^ m
        have q92 := @instMulHy._proof_1 ℝ Real.instField.toDivisionRing.toMonoidWithZero.toMulOneClass.toMul q91 (|1|)
        have q93 := @instNPowHy._proof_1 ℝ Real.instField.toDivisionRing.toMonoidWithZero.toNPow (2 ^ m :) q90
        have q94 := @instMaxHy._proof_1 ℝ SemilatticeSup.toMax 2 (|q89|)
        have q96 := @internal_abs ℝ Real.linearOrder Real.instAddGroup q89
        have q104 := fun (q97 : ShelfModel.Stage) => have q102 := (fun (q98 : ShelfModel.Sample → ℝ) (q99 : Rep q97 q89 q98) => have q100 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q89 _ q98 (@Transfer.Prog.models_empty q97) q99 :);
          have q101 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q4 _ q100 (@Transfer.tr_std q97 Type ℝ) :); (Transfer.doneBase q97 _ q101 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q97 Type ℝ) q102 :)
        have q128 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q126 := (fun (q2 : ShelfModel.Sample → ℝ)
          (q3 : Rep q1 a q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q6 :); have q125 := (fun (q8 : Reidx q1)
          (q9 : ∀ (i : ShelfModel.Sample), 0 < q2 (q8.run i)) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :);
          have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 1 _ (fun i => 1) q10 (@Transfer.tr_std q8.stage ℝ 1) :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q11 :); have q124 := (fun
          (q13 : Reidx q8.stage) (q14 : ∀ (i : ShelfModel.Sample), q2 (q8.run (q13.run i)) < 1) => have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q13.stage)
          (@Transfer.tr_std q13.stage ℝ 1) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q23) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (|1|) _ (fun i => |1|)
          (@Transfer.Prog.models_empty q13.stage) (Transfer.rep_rewrite _ _ _ q15 _ _ q25) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q13.stage)
          (@Transfer.tr_std q13.stage ℝ (Nat.cast 2)) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std q13.stage ℝ (Nat.cast 2)) :);
          have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q44) _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (|2|) _ (fun i => |Nat.cast 2|) q35 (Transfer.rep_rewrite _ _ _ q36 _ _ q46) :);
          have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q28 _ (fun i => max (Nat.cast 2) |Nat.cast 2|) (@Transfer.Prog.models_empty q13.stage) (Transfer.Prog.rep_read _ _ _ _ _ q34 _ q47) :);
          have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q29 _ ((fun i => max (Nat.cast 2) |Nat.cast 2| ^ m : (ShelfModel.Sample → ℝ)) :) (@Transfer.Prog.models_empty q13.stage) (Transfer.Prog.rep_read _ _ _ _ _ q33 _ q48) :);
          have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ (fun i => q2 (q8.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q8) q13) :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instInvHy._proof_1 ℝ Real.instInv a) _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (a⁻¹) _ (fun i => (q2 (q8.run (q13.run i)))⁻¹) (@Transfer.Prog.models_empty q13.stage) q60 :);
          have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 1 _ (fun i => 1) q61 (@Transfer.tr_std q13.stage ℝ 1) :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub (a⁻¹) 1) _ q62 :);
          have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q30 _ (fun i => (q2 (q8.run (q13.run i)))⁻¹ - 1) (@Transfer.Prog.models_empty q13.stage) q63 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q58) _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q31 _ (fun i => |(q2 (q8.run (q13.run i)))⁻¹ - 1|) q49 (Transfer.rep_rewrite _ _ _ q50 _ _ q65) :);
          have q67 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (q29 * q31) _ (fun i => max (Nat.cast 2) |Nat.cast 2| ^ m * |(q2 (q8.run (q13.run i)))⁻¹ - 1| :) q26 (Transfer.Prog.rep_read _ _ _ _ _ q32 _ q66) :);
          have q68 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q67 :); have q123 := (fun (q69 : Reidx q13.stage) (q70 : (∀ (i : ShelfModel.Sample), |1| ≤ max (Nat.cast 2) |Nat.cast 2| ^ m * |(q2 (q8.run (q13.run
          (q69.run i))))⁻¹ - 1| :)) => have q95 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q69.stage) (@Transfer.tr_std q69.stage ℝ (Nat.cast 2)) :);
          have q113 := (Transfer.rep_rewrite _ _ _ q15 _ _ (@Transfer.Prog.rep_read _ _ _ _ _ q4 (Transfer.doneClose _ _ q23) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q69.stage)
          (@Transfer.tr_std _ ℝ _))) :); have q121 := (fun (q71 : ShelfModel.Sample → ℕ) (q72 : Rep q69.stage n q71) => have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 n) _
          (@Transfer.Prog.models_push _ _ _ _ _ n _ q71 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q69.stage) (@Transfer.tr_std _ ℕ _)) q72) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ ((2 ^ n : (Obj.El (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ q71 i : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q69.stage) q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q73 _ ((fun i =>
          Nat.cast (Nat.cast 2 ^ q71 i) : (ShelfModel.Sample → ℝ)) :) (@Transfer.Prog.models_empty q69.stage) (Transfer.Prog.rep_read _ _ _ _ _ q83 _ q85) :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q82) _ q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (|q73|) _ ((fun i => |Nat.cast (Nat.cast 2 ^ q71 i)| : (ShelfModel.Sample → ℝ)) :) (@Transfer.Prog.models_empty q69.stage)
          (Transfer.rep_rewrite _ _ _ q74 _ _ q87) :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℝ ℕ NPow.toPow a n) _ (@Transfer.Prog.models_push _ _ _ _ _ n _ q71 (@Transfer.Prog.models_push _
          (PUnit.{1}) _ q4 _ a _ _ (@Transfer.Prog.models_empty q69.stage) (@Rep.reidx _ q4 _ a _ (Rep.reidx (Rep.reidx q3 q8) q13) q69)) q72) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (a ^ n :) _ (fun i => q2 (q8.run
          (q13.run (q69.run i))) ^ q71 i :) (@Transfer.Prog.models_empty q69.stage) q105 :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv (a ^ n :)) _ q106 :); have q108 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q4 _ q89 _ (fun i => (q2 (q8.run (q13.run (q69.run i))) ^ q71 i)⁻¹ :) (@Transfer.Prog.models_empty q69.stage) q107 :); have q109 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q104) _ q108 :);
          have q110 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (|q89|) _ (fun i => |(q2 (q8.run (q13.run (q69.run i))) ^ q71 i)⁻¹| :) q95 (Transfer.rep_rewrite _ _ _ q96 _ _ q109) :); have q111 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q4 _ q90 _ (fun i => max (Nat.cast 2) |(q2 (q8.run (q13.run (q69.run i))) ^ q71 i)⁻¹| :) (@Transfer.Prog.models_empty q69.stage) (Transfer.Prog.rep_read _ _ _ _ _ q94 _ q110) :);
          have q112 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q91 _ (fun i => max (Nat.cast 2) |(q2 (q8.run (q13.run (q69.run i))) ^ q71 i)⁻¹| ^ 2 ^ m :) (@Transfer.Prog.models_empty q69.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q93 _ q111) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (|1|) _ (fun i => |1|) q112 q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (q91 * |1|) _ (fun i =>
          max (Nat.cast 2) |(q2 (q8.run (q13.run (q69.run i))) ^ q71 i)⁻¹| ^ 2 ^ m * |1| :) q88 (Transfer.Prog.rep_read _ _ _ _ _ q92 _ q114) :); have q116 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q115 :);
          have q119 := (fun (q117 : ShelfModel.Sample) => q0 (q9 (q13.run (q69.run q117))) (q14 (q69.run q117)) (q70 q117) (q71 q117) :); (Transfer.doneBase q69.stage _ (Transfer.finish _ _ q116 q119) :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q69.stage Type ℕ) q121 :) :); (Transfer.dischargeProof _ _ _ w _ q68 q123 :) :); (Transfer.dischargeProof _ _ _ r _ q12 q124 :) :);
          (Transfer.dischargeProof _ _ _ p _ q7 q125 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q126 :)
        exact Transfer.doneClose _ _ q128); clear a p l r g n h w; intro a p r w n)
    have u : 1 ≤ a⁻¹ := (one_le_inv₀ p).mpr r.le
    rw [abs_of_nonneg (sub_nonneg.mpr u)] at w
    norm_num at w
    have b : 2 ≤ a⁻¹^(2^m) := by
      apply le_trans _ (one_add_mul_sub_le_pow (by linarith only [u]) _)
      push_cast; linarith only [w]
    norm_num [abs_of_pos p, ←inv_pow]
    apply le_trans _ (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _)
    rw [pow_right_comm]
    gcongr

variable {a : ℝˢ} (p : 0 < a) (l : 1 ≼ a) (r : a < 1) (g : 1 ≼ 1-a)
include p l r g

theorem decay_long :
    G.res (a^c.t) ≺ₐ[c.d] 1 := by
  have h := geometric p l r g c.t
  rw [show (2^c.t : ℕˢ) = c.S from rfl] at h
  dsimp at h
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := a ^ Clock.t c
   let q3 := Scale.res G q2
   let q4 : (Hy ℝ) := hnatCast (Clock.q c)
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Step.one q7
   let q10 := q2⁻¹
   have q12 := fun (q9 : Tropic.Good q7 false false q10) => @Iff.mp (0 < q2) (¬Tropic.Good q7 true true q2) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q2) (@And.left _ _ h) (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q2 q10 rfl _ _)
     (@Tropic.Step.of_zero q7 q10 _ q9))
   have q13 := Tropic.Step.cmp_link q7 (hnatCast (Clock.S c)) q10 q8 (@And.left _ _ (@And.right _ _ (@And.right _ _ h))) q12
   let q14 := Scale.R.val (Scale.res G q4)
   let q15 := q4 - q14
   let q16 := Tropic.Step.cost q7 q14
   let q17 := Scale.R.val q3
   let q18 := q2 - q17
   let q19 : (Tropic.Basis q7) := { base := 11, env := Tropic.fork q7 6 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q15) (Tropic.fork q7 1 (fun h => q8) fun h => q4)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => hnatCast (Clock.S c))
                                      fun h => Tropic.Step.cost q7 (hnatCast (Clock.S c))) (Tropic.fork q7 5 (fun h => Scale.v G) fun h => Tropic.Step.cost q7 (Scale.v G)))) (Tropic.fork q7 10 (Tropic.fork q7 8 (Tropic.fork q7 7 (fun h =>
     Tropic.Step.cost q7 q4) fun h => q14) (Tropic.fork q7 9 (fun h => q16) fun h => q18)) (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q17) fun h => q2) (Tropic.fork q7 13 (fun h => q10) fun h => Tropic.Step.cost q7 q10))) }
   have q20 := Tropic.spot_intro q7 q19 4 (Tropic.Step.cost q7 (hnatCast (Clock.S c))) 11 rfl rfl
   have q21 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q4 (hnatCast (Clock.S c))) (Scale.v G))
   have q22 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q21)
   have q23 := Tropic.spot_intro q7 q19 3 (hnatCast (Clock.S c)) 11 rfl rfl
   have q24 := @Iff.mp _ (¬Tropic.Cmp q7 q4 (hnatCast (Clock.S c)) q8) (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c))
   let q25 := Tropic.Step.two q7
   have q26 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q4 (hnatCast (Clock.S c))) (Scale.v G))
   have q27 := Tropic.Mag.weak _ _ _ q25 _ _ q23 _ _ q20 (Tropic.Step.cost_lb q7 (hnatCast (Clock.S c))) (Tropic.Step.cmp_z _ _ _ _ q24) q26
   have q28 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q20 q22) _ q27
   have q29 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 1 q8 11 rfl rfl))) _ q28
   have q30 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 1 q8 11 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 3 _ 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c))) q13 _ q29
     (@Tropic.checked q7 q19 _ 11 rfl rfl)
   have q31 := Tropic.spot_intro q7 q19 5 (Scale.v G) 11 rfl rfl
   have q32 := Tropic.spot_intro q7 q19 6 (Tropic.Step.cost q7 (Scale.v G)) 11 rfl rfl
   have q33 := @Iff.mp _ (¬Tropic.Cmp q7 q4 (Scale.v G) q8) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
   have q34 := Tropic.Mag.weak _ _ _ q25 _ _ q31 _ _ q32 (Tropic.Step.cost_lb q7 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q33) q26
   have q35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q19 _ _ _ (@Tropic.spot_intro q7 q19 6 _ 11 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ _ q21)) _ q34
   have q36 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q19 _ _ (@Tropic.Mag.ofOne q7 q19 _ (Tropic.spot_intro q7 q19 1 q8 11 rfl rfl))) _ q35
   have q37 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q8 11 rfl rfl) _ _ q31 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Clock.S_trigger G c))) q13 _ q36 (@Tropic.checked q7 q19 _ 11 rfl rfl)
   have q38 := Tropic.spot_intro q7 q19 7 (Tropic.Step.cost q7 q4) 11 rfl rfl
   have q39 := @Iff.mp _ (¬Tropic.Cmp q7 q25 q4 q8) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
   have q40 := Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q7 q19 2 q4 11 rfl rfl) _ _ q38 (Tropic.Step.cost_lb q7 q4) (Tropic.Step.cmp_z _ _ _ _ q39) q26
   have q41 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q19 _ q4 _ (@Tropic.spot_intro q7 q19 7 _ 11 rfl rfl) (@Tropic.Mag.leftMark q7 _ q4 _ (Tropic.Mag.leftMark _ _ _ _ q21))) _ q40
   have q42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q19 _ _ (@Tropic.Mag.ofOne q7 q19 _ (Tropic.spot_intro q7 q19 1 q8 11 rfl rfl))) _ q41
   have q45 := fun (q5 : ¬Tropic.Cmp q7 (Scale.v G) q4 q8) => have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q8 11 rfl rfl) _ _ (Tropic.spot_intro q7 q19 2 q4 11 rfl rfl) q5 q13 _ q42
     (@Tropic.checked q7 q19 _ 11 rfl rfl) :); have q44 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q30 q37) q43 :); (Tropic.Mag.finish _ _ q44 :)
   have q46 := Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (Classical.byContradiction q45)
   have q47 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q15) (@Iff.refl _) q46
   have q51 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 q15 _ (Tropic.spot_intro q7 q19 0 q15 11 rfl rfl) q14 _ (Tropic.spot_intro q7 q19 8 q14 11 rfl rfl) q4 _
     (Tropic.spot_intro q7 q19 2 q4 11 rfl rfl) (@Tropic.Op.subRow q7 q4 q14)))
   have q53 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q19 1 q8 11 rfl rfl)
   have q58 := Tropic.Mag.ofUnit _ _ q25 _ (Tropic.Mag.negUnit _ _ _ q53)
   have q61 := fun (q59 : Tropic.Good q7 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q59)
   have q73 := Tropic.Mag.marked _ _ _ _ _ q38 (Tropic.Mag.rootMark q7 q4)
   have q77 := Tropic.Mag.ofUnit _ _ q4 _ q53
   have q82 := fun (q78 : Tropic.Good q7 false false q2) => have q79 := (Iff.mpr (Tropic.Step.inv_good q7 q2 q10 rfl false false) q78 :); have q80 := (Iff.mp (Tropic.Step.inv_good q7 q2 q10 rfl true true)
     (Tropic.Step.of_zero q7 q10 true q79) :); (@Iff.mp (0 < q2) (¬Tropic.Good q7 true true q2) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q2) (@And.left _ _ h) q80 :)
   have q83 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q19 12 q2 11 rfl rfl) _ _ (Tropic.spot_intro q7 q19 13 q10 11 rfl rfl) rfl q82
   have q84 := Tropic.Mag.ofUnit _ _ q4 _ (Tropic.Mag.negUnit _ _ _ q83)
   have q86 := Tropic.Mag.ofUnit _ _ q4 _ (Tropic.Mag.negUnit _ _ _ q53)
   have q91 := fun (q85 : Tropic.Cmp q7 q25 (Tropic.Step.cost q7 q10) q8) => have q87 := (Tropic.Mag.plus _ _ _ _ q86 _ (@Tropic.Mag.weak q7 q19 q4 q25 _ _ (@Tropic.spot_intro q7 q19 14 _ 11 rfl rfl) q8 _
     (Tropic.spot_intro q7 q19 1 q8 11 rfl rfl) q85 (@Tropic.Step.cmp_link q7 q25 q10 _ (@Tropic.Step.cost_lb q7 q10) q12) (Tropic.Mag.twoMark q7 q4)) :); have q88 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro q7 q19 14 _ 11 rfl rfl) _ q87 (@Tropic.checked q7 q19 _ 11 rfl rfl) :); have q89 := (Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ (Tropic.spot_intro q7 q19 1 q8 11 rfl rfl) (@And.right _ _ (@And.right _ _
     (@And.right _ _ h))) (Tropic.Step.cmp_z _ _ _ _ q24) q88 :); have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q8 11 rfl rfl) _ _ q23 q24 q13 _ q89 (@Tropic.checked q7 q19 _ 11 rfl rfl) :);
     (Tropic.Mag.finish _ _ q90 :)
   have q92 := Tropic.Mag.weak _ _ _ q25 _ _ (@Tropic.spot_intro q7 q19 14 _ 11 rfl rfl) _ _ (Tropic.spot_intro q7 q19 13 q10 11 rfl rfl) (Tropic.Step.cost_ub _ _ q91) (@Tropic.Step.cmp_link q7 q25 q10 _ (@Tropic.Step.cost_lb q7 q10) q12)
     (Tropic.Mag.twoMark q7 q4)
   have q94 := Tropic.Lin.ofZero _ _ false q17 _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 q18 _ (@Tropic.spot_intro q7 q19 10 q18 11 rfl rfl) q17 _ (Tropic.spot_intro q7 q19 11 q17 11 rfl rfl) q2 _
     (Tropic.spot_intro q7 q19 12 q2 11 rfl rfl) (@Tropic.Op.subRow q7 q2 q17)))
   have q98 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (@Tropic.spot_intro q7 q19 14 _ 11 rfl rfl)
   have q99 := Tropic.Mag.plus _ _ _ _ q98 _ (@Tropic.Mag.weak q7 q19 _ q25 _ _ (@Tropic.spot_intro q7 q19 14 _ 11 rfl rfl) q10 _ (Tropic.spot_intro q7 q19 13 q10 11 rfl rfl) (Tropic.Step.cost_ub _ _ q91) (@Tropic.Step.cmp_link q7 q25 q10 _
     (@Tropic.Step.cost_lb q7 q10) q12) (@Tropic.Mag.twoMark q7 _))
   have q100 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q19 _ _ (@Tropic.Mag.ofUnit q7 q19 _ _ q53) _ (@Tropic.Mag.ofUnit q7 q19 _ _ (Tropic.Mag.negUnit _ _ _ q83))) _ q99
   have q102 := fun (q97 : ¬Tropic.Cmp q7 (Scale.v G) q2 q8) => have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q8 11 rfl rfl) _ _ (Tropic.spot_intro q7 q19 12 q2 11 rfl rfl) q97 q13 _ q100
     (@Tropic.checked q7 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q101 :)
   have q103 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q102)
   have q104 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q18) (@Iff.refl _) q103
   have q106 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q53)
   have q138 := fun (q136 : Tropic.Good q7 true true q4) => have q137 := (Tropic.Step.sign_zero q7 q4 (trop_hnatCast (Clock.q c)) q136 :); (Tropic.Step.cmp_z _ _ _ _ q39 q137 :)
   have q144 := fun (q1 : ¬Much (Clock.d c) q3 1) => have q55 := (fun (q54 : ¬Grow (Clock.d c) 1 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q54) :); have q56 := (@Iff.mp _ (Tropic.Cmp q7 q14 q8 q17) (@RTrop.grow G (Clock.d c) 1 q3)
     (Classical.byContradiction q55) :); have q131 := (fun (q49 : Tropic.Promo q7 true q4 q14) => have q66 := (Tropic.Step.cmp_link _ q25 _ _ (Tropic.Step.promo_cmp _ _ _ _ q49) (Tropic.Step.cmp_z _ _ _ _ q39) :);
     have q67 := (Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q7 q19 8 q14 11 rfl rfl) _ _ (Tropic.spot_intro q7 q19 9 q16 11 rfl rfl) (Tropic.Step.cost_lb q7 q14) q66 (Tropic.Mag.rootMark q7 q25) :);
     have q68 := (Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q7 q19 2 q4 11 rfl rfl) _ _ (Tropic.spot_intro q7 q19 8 q14 11 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q49) (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.rootMark q7 q25) :);
     have q71 := (fun (q57 : Tropic.Cmp q7 q25 q16 q8) => have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 9 q16 11 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q8 11 rfl rfl) q57 q61 (Tropic.Mag.rootMark q7 q25) :);
     have q63 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q19 9 q16 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q58 _ q62) (@Tropic.checked q7 q19 _ 11 rfl rfl) :); have q64 := (Tropic.Mag.marked _ _ _ _ _
     (Tropic.spot_intro q7 q19 9 q16 11 rfl rfl) q63 :); have q65 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q25 _ q53) _ q64 :); have q69 := (Tropic.Mag.plus _ _ _ _ q65 _ (Tropic.Mag.plus _ _ _ _ q67 _ q68) :);
     have q70 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q8 11 rfl rfl) _ _ (Tropic.spot_intro q7 q19 2 q4 11 rfl rfl) q39 q13 _ q69 (@Tropic.checked q7 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q70 :) :);
     have q72 := (Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q7 q19 9 q16 11 rfl rfl) _ _ (Tropic.spot_intro q7 q19 8 q14 11 rfl rfl) (Tropic.Step.cost_ub _ _ q71) q61 (Tropic.Mag.twoMark q7 q4) :);
     have q107 := (Tropic.Mag.plus _ _ _ _ q106 _ (@Tropic.Mag.plus q7 q19 _ _ (@Tropic.Mag.weak q7 q19 _ q25 q16 _ (Tropic.spot_intro q7 q19 9 q16 11 rfl rfl) q14 _ (Tropic.spot_intro q7 q19 8 q14 11 rfl rfl)
     (Tropic.Step.cost_ub _ _ q71) q61 (@Tropic.Mag.twoMark q7 _)) _ (@Tropic.Mag.weak q7 q19 _ _ q14 _ (Tropic.spot_intro q7 q19 8 q14 11 rfl rfl) q8 _ (Tropic.spot_intro q7 q19 1 q8 11 rfl rfl) (@Scale.R.mod G _) q66
     (@Tropic.Mag.rootMark q7 _))) :); have q108 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q19 9 q16 11 rfl rfl) _ q107 (@Tropic.checked q7 q19 _ 11 rfl rfl) :); have q109 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q19 1 q8 11 rfl rfl) _ _ (Tropic.spot_intro q7 q19 11 q17 11 rfl rfl) q56 q13 q108 :); have q112 := (fun (q96 : Tropic.Cmp q7 q25 q17 q18) => have q105 := (Tropic.Step.cmp_link _ _ _ _ q96
     (Tropic.Step.cmp_link _ _ _ _ q56 q13) :); have q110 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 11 q17 11 rfl rfl) _ _ (Tropic.spot_intro q7 q19 10 q18 11 rfl rfl) q96 (Tropic.Step.cmp_link _ _ _ _ q56 q13)
     (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q111 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 10 q18 11 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q8 11 rfl rfl) q104 q105 _ (Tropic.Mag.plus _ _ _ _ q109 _ q110)
     (@Tropic.checked q7 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q111 :) :); have q113 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q19 10 q18 11 rfl rfl) q112 :); have q116 := (fun
     (q93 : ¬Tropic.Cmp q7 q25 q17 q2) => have q95 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q19 12 q2 11 rfl rfl) q93 :); have q114 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 12))) q95 (Tropic.Pack.spot (Nat.pow 11 10)) q113 :); (Tropic.Lin.finish q7 q19 false q17 true (Tropic.Pack.spot (Nat.pow 11 11)) (Tropic.spot_intro q7 q19 11 q17 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.Pack.spot (Nat.pow 11 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 12)))
     (Tropic.Pack.spot (Nat.pow 11 10)))) (Tropic.Lin.plus _ _ _ _ _ q94 _ q114) 0 (@Tropic.checked q7 q19 _ 11 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q56 q13) :) :); have q117 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q19 11 q17 11 rfl rfl) _ _ (Tropic.spot_intro q7 q19 12 q2 11 rfl rfl) (Classical.byContradiction q116) (Tropic.Step.cmp_link _ _ _ _ q56 q13) (Tropic.Mag.twoMark q7 q4) :);
     have q118 := (Tropic.Mag.plus _ _ _ _ q84 _ (Tropic.Mag.plus _ _ _ _ q92 _ q117) :); have q123 := (fun (q52 : Tropic.Cmp q7 q25 q14 q4) => have q74 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q72 _ q73) _
     (@Tropic.Mag.plus q7 q19 q4 _ (@Tropic.Mag.weak q7 q19 q4 q25 q4 _ (Tropic.spot_intro q7 q19 2 q4 11 rfl rfl) _ _ q38 (Tropic.Step.cost_lb q7 q4) (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.twoMark q7 q4)) _
     (@Tropic.Mag.weak q7 q19 q4 q25 q14 _ (Tropic.spot_intro q7 q19 8 q14 11 rfl rfl) q4 _ (Tropic.spot_intro q7 q19 2 q4 11 rfl rfl) q52 q66 (Tropic.Mag.twoMark q7 q4))) :); have q75 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q7 q19 9 q16 11 rfl rfl) _ q74 (@Tropic.checked q7 q19 _ 11 rfl rfl) :); have q76 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q8 11 rfl rfl) _ _
     (Tropic.spot_intro q7 q19 11 q17 11 rfl rfl) q56 q13 q75 :); have q119 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q77 _ q76) _ q118 :); have q120 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro q7 q19 14 _ 11 rfl rfl) _ q119 (@Tropic.checked q7 q19 _ 11 rfl rfl) :); have q121 := (Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ (Tropic.spot_intro q7 q19 1 q8 11 rfl rfl) (@And.right _ _ (@And.right _ _
     (@And.right _ _ h))) (Tropic.Step.cmp_z _ _ _ _ q24) q120 :); have q122 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q8 11 rfl rfl) _ _ q23 q24 q13 _ q121 (@Tropic.checked q7 q19 _ 11 rfl rfl) :);
     (Tropic.Mag.finish _ _ q122 :) :); have q124 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q19 2 q4 11 rfl rfl) q123 :); have q128 := (fun (q50 : ¬Tropic.Promo q7 false q14 q15) =>
     have q125 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q15 11 rfl rfl) q50 :); have q126 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q124 (Tropic.Pack.spot
     (Nat.pow 11 0)) q125 :); (Tropic.Lin.finish q7 q19 true q14 true (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.spot_intro q7 q19 8 q14 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.spot (Nat.pow 11 0))))
     (Tropic.Lin.plus _ _ _ _ _ q51 _ q126) 0 (@Tropic.checked q7 q19 _ 11 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q49) :) :); have q129 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q128) :);
     have q130 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q15 11 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q8 11 rfl rfl) q47 (Tropic.Step.cmp_link _ q25 _ _ q129 q66) _ (@Tropic.Mag.plus q7 q19 _ _
     (@Tropic.Mag.plus q7 q19 _ _ q106 _ (@Tropic.Mag.scaleLB q7 q19 _ q14 _ (Tropic.spot_intro q7 q19 9 q16 11 rfl rfl))) _ (@Tropic.Mag.plus q7 q19 _ _ (@Tropic.Mag.weak q7 q19 _ q25 q16 _ (Tropic.spot_intro q7 q19 9 q16 11 rfl rfl) q14 _
     (Tropic.spot_intro q7 q19 8 q14 11 rfl rfl) (Tropic.Step.cost_ub _ _ q71) q61 (Tropic.Mag.twoMark q7 (Scale.v G))) _ (@Tropic.Mag.weak q7 q19 _ q25 q14 _ (Tropic.spot_intro q7 q19 8 q14 11 rfl rfl) q15 _
     (Tropic.spot_intro q7 q19 0 q15 11 rfl rfl) q129 q66 (Tropic.Mag.twoMark q7 (Scale.v G))))) (@Tropic.checked q7 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q130 :) :); have q132 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q7 q19 8 q14 11 rfl rfl) q131 :); have q140 := (fun (q48 : ¬Tropic.Promo q7 true q4 q15) => have q133 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q15 11 rfl rfl) q48 :);
     have q134 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) q132 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q133 :); have q135 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q19 _ q4 _
     (@Tropic.Lin.radd q7 q19 q15 _ (@Tropic.spot_intro q7 q19 0 q15 11 rfl rfl) q14 _ (@Tropic.spot_intro q7 q19 8 q14 11 rfl rfl) q4 _ (Tropic.spot_intro q7 q19 2 q4 11 rfl rfl) (@Tropic.Op.subRow q7 q4 q14))) _ q134 :);
     (Tropic.Lin.finish q7 q19 true q4 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q7 q19 2 q4 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot
     (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) q135 0
     (@Tropic.checked q7 q19 _ 11 rfl rfl) q138 :) :); have q141 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q140) :); have q142 := (Tropic.Step.cmp_link _ q25 _ _ q141 (Tropic.Step.cmp_z _ _ _ _ q39) :);
     have q143 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q47 q142 _ (@Tropic.Mag.plus q7 q19 _ _ (@Tropic.Mag.strong q7 q19 _ q25 q8 _
     (Tropic.spot_intro q7 q19 1 q8 11 rfl rfl) q4 _ (Tropic.spot_intro q7 q19 2 q4 11 rfl rfl) q39 q13) _ (@Tropic.Mag.weak q7 q19 _ q25 q4 _ (Tropic.spot_intro q7 q19 2 q4 11 rfl rfl) q15 _ (Tropic.spot_intro q7 q19 0 q15 11 rfl rfl) q141
     (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.twoMark q7 (Scale.v G)))) (@Tropic.checked q7 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q143 :)
   exact Classical.byContradiction q144)

theorem decay_mod (w : (n : ℝˢ) ≼ c.L) :
    0 < G.res (a^n) ∧ G.res (a^n) ≤ 1 ∧ 1 ≼ₐ[c.d] G.res (a^n) := by
  have h := geometric p l r g n
  dsimp at h
  have m := two_mod n c.L w
  rw [show (2^c.L : ℕˢ) = c.q from rfl] at m
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := a ^ n
   let q3 := Scale.res G q2
   let q4 : (Hy ℝ) := hnatCast (Clock.q c)
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Step.one q7
   let q10 := Tropic.Step.zero q7
   have q12 := fun (q9 : Tropic.Good q7 false false q2⁻¹) => @Iff.mp (0 < q2) (¬Tropic.Good q7 true true q2) (Tropic.Op.ltNot q7 q10 q2) (@And.left _ _ h) (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q2 _ rfl _ _)
     (@Tropic.Step.of_zero q7 _ _ q9))
   have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q14 := Tropic.Step.cmp_link q7 ((hnatCast (2 ^ n) : (Hy ℝ)) :) (q2⁻¹) q8 (And.left (@And.right _ _ (@And.right _ _ h))) q12
   have q15 := @Iff.mp _ (¬Tropic.Cmp q7 q4 (Scale.v G) q8) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
   let q16 := Tropic.Step.two q7
   let q17 := Scale.R.val (Scale.res G q4)
   let q18 := q4 - q17
   let q19 := Tropic.Step.cost q7 (hnatCast (2 ^ n))
   let q20 := Scale.R.val q3
   let q21 := Tropic.Op.sub q7 q20 q8
   let q22 := q2 - q20
   let q23 : (Tropic.Basis q7) := { base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q18) fun h => q8) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q4) fun h => q4)) (Tropic.fork q7 5
                                      (Tropic.fork q7 4 (fun h => Scale.v G) fun h => Tropic.Step.cost q7 (Scale.v G)) (Tropic.fork q7 6 (fun h => q17) fun h => Tropic.Step.cost q7 q17))) (Tropic.fork q7 11 (Tropic.fork q7 9
     (Tropic.fork q7 8 (fun h => q19) fun h => hnatCast (2 ^ n)) (Tropic.fork q7 10 (fun h => q20) fun h => q2)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q2⁻¹) fun h => q21) (Tropic.fork q7 14 (fun h => Tropic.Op.sub q7 q2 q8)
     fun h => q22))) }
   have q24 := Tropic.spot_intro q7 q23 4 (Scale.v G) 13 rfl rfl
   have q25 := Tropic.spot_intro q7 q23 5 (Tropic.Step.cost q7 (Scale.v G)) 13 rfl rfl
   have q26 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 q4 (Scale.v G))
   have q27 := Tropic.Mag.weak _ _ _ q16 _ _ q24 _ _ q25 (Tropic.Step.cost_lb q7 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q15) q26
   have q28 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ _ _ (@Tropic.spot_intro q7 _ 5 _ 13 rfl rfl) (@Tropic.Mag.rightMark q7 _ q4 _ (@Tropic.Mag.rootMark q7 _))) _ q27
   have q29 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 1 q8 13 rfl rfl))) _ q28
   have q30 := Tropic.checked q7 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))))) 13 rfl rfl
   have q31 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 1 q8 13 rfl rfl) _ _ q24 q15 q14 _ q29 q30
   have q32 := Tropic.spot_intro q7 q23 2 (Tropic.Step.cost q7 q4) 13 rfl rfl
   have q33 := @Iff.mp _ (¬Tropic.Cmp q7 q16 q4 q8) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
   have q34 := Tropic.Mag.weak _ _ _ q16 _ _ (Tropic.spot_intro q7 q23 3 q4 13 rfl rfl) _ _ q32 (Tropic.Step.cost_lb q7 q4) (Tropic.Step.cmp_z _ _ _ _ q33) q26
   have q35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q23 _ q4 _ (@Tropic.spot_intro q7 q23 2 _ 13 rfl rfl) (@Tropic.Mag.leftMark q7 _ q4 _ (@Tropic.Mag.rootMark q7 _))) _ q34
   have q36 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q23 _ _ (@Tropic.Mag.ofOne q7 q23 _ (Tropic.spot_intro q7 q23 1 q8 13 rfl rfl))) _ q35
   have q39 := fun (q5 : ¬Tropic.Cmp q7 (Scale.v G) q4 q8) => have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 1 q8 13 rfl rfl) _ _ (Tropic.spot_intro q7 q23 3 q4 13 rfl rfl) q5 q14 _ q36
     (@Tropic.checked q7 q23 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q31 q37) :)
   have q40 := Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (Classical.byContradiction q39)
   have q41 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q18) (@Iff.refl _) q40
   have q51 := Tropic.spot_intro q7 q23 14 (Tropic.Op.sub q7 q2 q8) 13 rfl rfl
   have q52 := @Iff.mp (q2 ≤ 1) (Tropic.Good q7 true true (Tropic.Op.sub q7 q2 q8)) (Tropic.Op.leSub q7 q2 q8) (@And.left _ _ (@And.right _ _ h))
   have q56 := fun (q49 : ¬Tropic.Cmp q7 q16 q2 q8) => have q50 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q23 1 q8 13 rfl rfl) q49 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 1))) q50 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 14))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q51 q52) :); have q54 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q23 _ q2 _ (@Tropic.Lin.radd q7 q23 _ _
     (@Tropic.spot_intro q7 q23 14 _ 13 rfl rfl) q8 _ (Tropic.spot_intro q7 q23 1 q8 13 rfl rfl) q2 _ (Tropic.spot_intro q7 q23 11 q2 13 rfl rfl) (@Tropic.Op.subRow q7 q2 q8))) _ q53 :);
     (Tropic.Lin.finish q7 q23 true q2 true (Tropic.Pack.spot (Nat.pow 13 11)) (Tropic.spot_intro q7 q23 11 q2 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 14)) (Tropic.Pack.spot
        (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 14))))) q54 0
        (@Tropic.checked q7 q23 _ 13 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q10 q2) (@And.left _ _ h)) :)
   have q58 := Tropic.Step.inv_good q7 q2 (q2⁻¹) rfl false false
   have q62 := fun (q57 : Tropic.Good q7 false false q2) => have q59 := (Tropic.Step.of_zero q7 (q2⁻¹) true (Iff.mpr q58 q57) :); have q60 := (Iff.mp (Tropic.Step.inv_good q7 q2 (q2⁻¹) rfl true true) q59 :);
     (@Iff.mp (0 < q2) (¬Tropic.Good q7 true true q2) (Tropic.Op.ltNot q7 q10 q2) (@And.left _ _ h) q60 :)
   have q63 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 11 q2 13 rfl rfl) _ _ (Tropic.spot_intro q7 q23 1 q8 13 rfl rfl) (Classical.byContradiction q56) q62 (Tropic.Mag.twoMark q7 (Scale.v G))
   have q65 := fun (q48 : ¬Tropic.Cmp q7 (Scale.v G) q2 q8) => have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 1 q8 13 rfl rfl) _ _ (Tropic.spot_intro q7 q23 11 q2 13 rfl rfl) q48 q14 _ q63
     (@Tropic.checked q7 q23 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q64 :)
   have q66 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q65)
   have q67 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q22) (@Iff.refl _) q66
   have q69 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q23 1 q8 13 rfl rfl)
   have q70 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q7 q4 (Scale.v G)) _ (Tropic.Mag.negUnit _ _ _ q69)
   have q71 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q70 2) _ (@Tropic.Mag.ofUnit q7 q23 _ _ (@Tropic.Mag.ofInv q7 q23 q2 _ (Tropic.spot_intro q7 q23 11 q2 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q23 12 _ 13 rfl rfl) rfl q62))
   have q72 := Tropic.spot_intro q7 q23 9 ((hnatCast (2 ^ n) : (Hy ℝ)) :) 13 rfl rfl
   have q74 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q69)
   have q75 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q23 11 q2 13 rfl rfl) _ _ (Tropic.spot_intro q7 q23 12 (q2⁻¹) 13 rfl rfl) rfl q62
   have q76 := Tropic.Mag.times _ _ _ _ q74 2
   have q77 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q75
   have q80 := fun (q78 : Tropic.Good q7 false false q19) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q78)
   have q95 := fun (q47 : Tropic.Promo q7 true q2 q22) => have q68 := (Tropic.Step.cmp_link _ q16 _ _ (Tropic.Step.promo_cmp _ _ _ _ q47) q62 :); have q84 := (Tropic.Mag.weak _ _ _ q16 _ _ (Tropic.spot_intro q7 q23 11 q2 13 rfl rfl) _ _
     (Tropic.spot_intro q7 q23 15 q22 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q47) q62 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q87 := (fun (q73 : Tropic.Cmp q7 q16 q19 q8) => have q81 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q23 8 q19 13 rfl rfl) _ _ (Tropic.spot_intro q7 q23 1 q8 13 rfl rfl) q73 q80 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q82 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q23 8 q19 13 rfl rfl) _
     (Tropic.Mag.plus _ _ _ _ q74 _ q81) (@Tropic.checked q7 q23 _ 13 rfl rfl) :); have q83 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 12 (q2⁻¹) 13 rfl rfl) _ _ (Tropic.spot_intro q7 q23 1 q8 13 rfl rfl) (And.left
     (@And.right _ _ (@And.right _ _ h))) q12 q82 :); have q85 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q76 _ q77) _ (Tropic.Mag.plus _ _ _ _ q83 _ q84) :); have q86 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q23 15 q22 13 rfl rfl) _ _ (Tropic.spot_intro q7 q23 1 q8 13 rfl rfl) q67 q68 _ q85 (@Tropic.checked q7 q23 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q86 :) :); have q88 := (Tropic.Mag.weak _ _ _ q16 _ _
     (Tropic.spot_intro q7 q23 8 q19 13 rfl rfl) _ _ q72 (Tropic.Step.cost_ub _ _ q87) q80 q26 :); have q89 := (Tropic.Mag.plus _ _ _ _ q88 _ (@Tropic.Mag.weak q7 q23 _ q4 _ _ q72 q8 _ (Tropic.spot_intro q7 q23 1 q8 13 rfl rfl) m
     (@Tropic.Step.cmp_link q7 q16 q19 _ (Tropic.Step.cost_ub _ _ q87) q80) (@Tropic.Mag.leftMark q7 _ q4 _ (@Tropic.Mag.rootMark q7 _))) :); have q90 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q23 8 q19 13 rfl rfl) _
     (Tropic.Mag.plus _ _ _ _ q70 _ q89) (@Tropic.checked q7 q23 _ 13 rfl rfl) :); have q91 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 12 (q2⁻¹) 13 rfl rfl) _ _ (Tropic.spot_intro q7 q23 1 q8 13 rfl rfl) (And.left
     (@And.right _ _ (@And.right _ _ h))) q12 q90 :); have q92 := (Tropic.Mag.plus _ _ _ _ q91 _ (@Tropic.Mag.weak q7 q23 _ q16 q2 _ (Tropic.spot_intro q7 q23 11 q2 13 rfl rfl) q22 _ (Tropic.spot_intro q7 q23 15 q22 13 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q47) q62 q26) :); have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 15 q22 13 rfl rfl) _ _ (Tropic.spot_intro q7 q23 1 q8 13 rfl rfl) q67 q68 _ (Tropic.Mag.plus _ _ _ _ q71 _ q92)
     (@Tropic.checked q7 q23 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q31 q93) :)
   have q96 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q23 15 q22 13 rfl rfl) q95
   have q100 := fun (q45 : ¬Tropic.Promo q7 true q2 q20) => have q46 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q23 10 q20 13 rfl rfl) q45 :); have q97 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 10))) q46 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))) q96 :); have q98 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q23 _ q2 _ (@Tropic.Lin.radd q7 q23 q22 _
     (@Tropic.spot_intro q7 q23 15 q22 13 rfl rfl) q20 _ (Tropic.spot_intro q7 q23 10 q20 13 rfl rfl) q2 _ (Tropic.spot_intro q7 q23 11 q2 13 rfl rfl) (@Tropic.Op.subRow q7 q2 q20))) _ q97 :);
     (Tropic.Lin.finish q7 q23 true q2 true (Tropic.Pack.spot (Nat.pow 13 11)) (Tropic.spot_intro q7 q23 11 q2 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 15)) (Tropic.Pack.spot
        (Nat.pow 13 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))))) q98 0
        (@Tropic.checked q7 q23 _ 13 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q10 q2) (@And.left _ _ h)) :)
   have q101 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q100)
   have q102 := @Iff.mpr (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q20) (¬Tropic.Good q7 true true q20) (Tropic.Op.ltNot q7 q10 q20) q101
   have q105 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q23 _ _ q51 q8 _ (Tropic.spot_intro q7 q23 1 q8 13 rfl rfl) q2 _ (Tropic.spot_intro q7 q23 11 q2 13 rfl rfl) (@Tropic.Op.subRow q7 q2 q8)) _ (@Tropic.Lin.rzNeg q7 q23 _
     (@Tropic.Lin.radd q7 q23 q22 _ (Tropic.spot_intro q7 q23 15 q22 13 rfl rfl) q20 _ (Tropic.spot_intro q7 q23 10 q20 13 rfl rfl) q2 _ (Tropic.spot_intro q7 q23 11 q2 13 rfl rfl) (@Tropic.Op.subRow q7 q2 q20)))
   have q106 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q23 _ (@Tropic.Lin.radd q7 q23 q21 _ (Tropic.spot_intro q7 q23 13 q21 13 rfl rfl) q8 _ (Tropic.spot_intro q7 q23 1 q8 13 rfl rfl) q20 _
     (Tropic.spot_intro q7 q23 10 q20 13 rfl rfl) (@Tropic.Op.subRow q7 q20 q8))) _ q105
   have q125 := fun (q103 : ¬Tropic.Good q7 true true q21) => have q111 := (fun (q104 : ¬Tropic.Promo q7 false q21 q22) => have q107 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q23 15 q22 13 rfl rfl) q104 :);
     have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 14))) (@Tropic.Lin.ofGood q7 q23 _ q21 _ _ _ q51 q52) (Tropic.Pack.spot (Nat.pow 13 15)) q107 :); have q109 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q21 _ q106) _ q108 :); (Tropic.Lin.finish q7 q23 true q21 true (Tropic.Pack.spot (Nat.pow 13 13)) (Tropic.spot_intro q7 q23 13 q21 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 13)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 14)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 15)) (Tropic.Pack.spot (Nat.pow 13 10)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 11))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 14))) (Tropic.Pack.spot (Nat.pow 13 15)))) q109 0 (@Tropic.checked q7 q23 _ 13 rfl rfl) q103 :) :);
     have q112 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q111) :); have q114 := (fun (q113 : Tropic.Good q7 false false q21) => q103 (Tropic.Step.of_zero _ _ true q113) :); have q118 := (fun (q116 : @Eq (Obj.El
     (fixed ℝ)) q20 (@Scale.R.val G 1)) => have q117 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q20 q8) q116) :); (q103 q117 :) :); have q119 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q3 1) (Iff.mpr
     (@Iff.refl _) q118) :); have q121 := (fun (q115 : ¬Tropic.Cmp q7 (Scale.v G) q8 q21) => @Iff.mp _ (@Not (@Not (@Grow (Obj.El (fixed ℝ)) _ _ (Scale.v G) 1 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ q20
     (@Scale.R.val G 1))))) (@Iff.refl _) q119 (@Iff.mpr _ _ (@Iff.refl _) q115) :); have q122 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 1 q8 13 rfl rfl) _ _ (Tropic.spot_intro q7 q23 13 q21 13 rfl rfl)
     (Classical.byContradiction q121) q14 (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q123 := (Tropic.Mag.weak _ _ _ q16 _ _ (Tropic.spot_intro q7 q23 13 q21 13 rfl rfl) _ _ (Tropic.spot_intro q7 q23 15 q22 13 rfl rfl) q112 q114
     (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q124 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 15 q22 13 rfl rfl) _ _ (Tropic.spot_intro q7 q23 1 q8 13 rfl rfl) q67 (Tropic.Step.cmp_link _ q16 _ _ q112 q114) _
     (Tropic.Mag.plus _ _ _ _ q122 _ q123) (@Tropic.checked q7 q23 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q124 :)
   have q126 := @Iff.mpr (@LE.le (Obj.El (fixed ℝ)) _ q20 (@Scale.R.val G 1)) (Tropic.Good q7 true true q21) (Tropic.Op.leSub q7 q20 q8) (Classical.byContradiction q125)
   have q130 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q100)
   have q131 := Tropic.Mag.ofUnit _ _ q17 _ (Tropic.Mag.negUnit _ _ _ q69)
   have q132 := Tropic.Mag.times _ _ _ _ q131 2
   have q133 := Tropic.Mag.ofUnit _ _ q17 _ q75
   have q137 := Tropic.Mag.weak _ _ _ q16 _ _ (Tropic.spot_intro q7 q23 11 q2 13 rfl rfl) _ _ (Tropic.spot_intro q7 q23 10 q20 13 rfl rfl) q130 q62 (Tropic.Mag.twoMark q7 q17)
   have q143 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q23 7 _ 13 rfl rfl) (Tropic.Mag.rootMark q7 q17)
   have q154 := Tropic.Step.cmp_link _ q16 _ _ (Tropic.Step.cost_lb q7 q4) (Tropic.Step.cmp_z _ _ _ _ q33)
   have q172 := fun (q170 : Tropic.Good q7 true true q4) => have q171 := (Tropic.Step.sign_zero q7 q4 (trop_hnatCast (Clock.q c)) q170 :); (Tropic.Step.cmp_z _ _ _ _ q33 q171 :)
   have q178 := fun (q1 : ¬(0 < q3 ∧ q3 ≤ 1 ∧ Grow (Clock.d c) 1 q3)) => have q129 := (fun (q44 : Tropic.Cmp q7 q17 q8 q20) => have q127 := (@Iff.mpr _ (Tropic.Cmp q7 q17 q8 q20) (@RTrop.grow G (Clock.d c) 1 q3) q44 :);
     have q128 := (And.intro (Iff.mpr (@RTrop.lt G 0 q3) q102) (And.intro (Iff.mpr (@RTrop.le G q3 1) q126) q127) :); (q1 q128 :) :); have q140 := (fun (q134 : Tropic.Cmp q7 q16 q19 q8) => have q135 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q7 q23 8 q19 13 rfl rfl) _ (@Tropic.Mag.plus q7 q23 q17 _ q131 _ (@Tropic.Mag.weak q7 q23 q17 q16 q19 _ (Tropic.spot_intro q7 q23 8 q19 13 rfl rfl) q8 _ (Tropic.spot_intro q7 q23 1 q8 13 rfl rfl) q134 q80
     (@Tropic.Mag.twoMark q7 q17))) (@Tropic.checked q7 q23 _ 13 rfl rfl) :); have q136 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 12 (q2⁻¹) 13 rfl rfl) _ _ (Tropic.spot_intro q7 q23 1 q8 13 rfl rfl) (And.left (@And.right _ _
     (@And.right _ _ h))) q12 q135 :); have q138 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q132 _ q133) _ (Tropic.Mag.plus _ _ _ _ q136 _ q137) :); have q139 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q23 10 q20 13 rfl rfl) _ _ (Tropic.spot_intro q7 q23 1 q8 13 rfl rfl) q129 (Tropic.Step.cmp_link _ q16 _ _ q130 q62) _ q138 (@Tropic.checked q7 q23 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q139 :) :);
     have q141 := (Tropic.Mag.weak _ _ _ q16 _ _ (Tropic.spot_intro q7 q23 8 q19 13 rfl rfl) _ _ q72 (Tropic.Step.cost_ub _ _ q140) q80 (Tropic.Mag.twoMark q7 q17) :); have q142 := (Tropic.Step.cmp_link _ q16 _ _
     (Tropic.Step.cost_ub _ _ q140) q80 :); have q153 := (fun (q145 : Tropic.Cmp q7 q16 (Tropic.Step.cost q7 q4) q8) => have q146 := (Tropic.Mag.forceMark _ _ _ _ _ q32 _ (@Tropic.Mag.plus q7 q23 q17 _ q131 _
     (@Tropic.Mag.weak q7 q23 q17 q16 _ _ q32 q8 _ (Tropic.spot_intro q7 q23 1 q8 13 rfl rfl) q145 (@Tropic.Step.cmp_link q7 q16 q4 _ (Tropic.Step.cost_lb q7 q4) (Tropic.Step.cmp_z _ _ _ _ q33)) (Tropic.Mag.twoMark q7 q17)))
     (@Tropic.checked q7 q23 _ 13 rfl rfl) :); have q147 := (Tropic.Mag.weak _ _ _ _ _ _ q72 _ _ (Tropic.spot_intro q7 q23 1 q8 13 rfl rfl) m q142 q146 :); have q148 := (Tropic.Mag.plus _ _ _ _ q131 _
     (Tropic.Mag.plus _ _ _ _ q141 _ q147) :); have q149 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q23 8 q19 13 rfl rfl) _ q148 (@Tropic.checked q7 q23 _ 13 rfl rfl) :); have q150 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q23 12 (q2⁻¹) 13 rfl rfl) _ _ (Tropic.spot_intro q7 q23 1 q8 13 rfl rfl) (And.left (@And.right _ _ (@And.right _ _ h))) q12 q149 :); have q151 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q132 _ q133) _
     (Tropic.Mag.plus _ _ _ _ q150 _ q137) :); have q152 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 10 q20 13 rfl rfl) _ _ (Tropic.spot_intro q7 q23 1 q8 13 rfl rfl) q129 (Tropic.Step.cmp_link _ q16 _ _ q130 q62) _ q151
     (@Tropic.checked q7 q23 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q152 :) :); have q155 := (Tropic.Mag.weak _ _ _ q16 _ _ q32 _ _ (Tropic.spot_intro q7 q23 3 q4 13 rfl rfl) (Tropic.Step.cost_ub _ _ q153) q154
     (Tropic.Mag.twoMark q7 q17) :); have q165 := (fun (q43 : Tropic.Promo q7 true q4 q17) => have q144 := (Tropic.Mag.plus _ _ _ _ q143 _ (@Tropic.Mag.weak q7 q23 q17 q16 q17 _ (Tropic.spot_intro q7 q23 6 q17 13 rfl rfl) _ _
     (@Tropic.spot_intro q7 q23 7 _ 13 rfl rfl) (@Tropic.Step.cost_lb q7 q17) (@Tropic.Step.cmp_link q7 q16 q4 q17 (@Tropic.Step.promo_cmp q7 q4 q17 _ q43) (Tropic.Step.cmp_z _ _ _ _ q33)) (Tropic.Mag.twoMark q7 q17)) :);
     have q156 := (Tropic.Mag.weak _ _ _ q16 _ _ (Tropic.spot_intro q7 q23 3 q4 13 rfl rfl) _ _ (Tropic.spot_intro q7 q23 6 q17 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q43) (Tropic.Step.cmp_z _ _ _ _ q33) (Tropic.Mag.twoMark q7 q17) :);
     have q157 := (Tropic.Mag.plus _ _ _ _ q144 _ (Tropic.Mag.plus _ _ _ _ q155 _ q156) :); have q158 := (Tropic.Mag.forceMark _ _ _ _ _ q32 _ q157 (@Tropic.checked q7 q23 _ 13 rfl rfl) :); have q159 := (Tropic.Mag.weak _ _ _ _ _ _ q72 _ _
     (Tropic.spot_intro q7 q23 1 q8 13 rfl rfl) m q142 q158 :); have q160 := (Tropic.Mag.plus _ _ _ _ q131 _ (Tropic.Mag.plus _ _ _ _ q141 _ q159) :); have q161 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q7 q23 8 q19 13 rfl rfl) _ q160 (@Tropic.checked q7 q23 _ 13 rfl rfl) :); have q162 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 12 (q2⁻¹) 13 rfl rfl) _ _ (Tropic.spot_intro q7 q23 1 q8 13 rfl rfl)
     (And.left (@And.right _ _ (@And.right _ _ h))) q12 q161 :); have q163 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q132 _ q133) _ (Tropic.Mag.plus _ _ _ _ q162 _ q137) :); have q164 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q23 10 q20 13 rfl rfl) _ _ (Tropic.spot_intro q7 q23 1 q8 13 rfl rfl) q129 (Tropic.Step.cmp_link _ q16 _ _ q130 q62) _ q163 (@Tropic.checked q7 q23 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q164 :) :);
     have q166 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q23 6 q17 13 rfl rfl) q165 :); have q174 := (fun (q42 : ¬Tropic.Promo q7 true q4 q18) => have q167 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q7 q23 0 q18 13 rfl rfl) q42 :); have q168 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) q166 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q167 :);
     have q169 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q23 _ q4 _ (@Tropic.Lin.radd q7 q23 q18 _ (@Tropic.spot_intro q7 q23 0 q18 13 rfl rfl) q17 _ (@Tropic.spot_intro q7 q23 6 q17 13 rfl rfl) q4 _
     (Tropic.spot_intro q7 q23 3 q4 13 rfl rfl) (@Tropic.Op.subRow q7 q4 q17))) _ q168 :); (Tropic.Lin.finish q7 q23 true q4 true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q7 q23 3 q4 13 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) q169 0 (@Tropic.checked q7 q23 _ 13 rfl rfl) q172 :) :); have q175 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q174) :);
     have q176 := (Tropic.Step.cmp_link _ q16 _ _ q175 (Tropic.Step.cmp_z _ _ _ _ q33) :); have q177 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) q41 q176 _
     (@Tropic.Mag.plus q7 q23 _ _ (@Tropic.Mag.plus q7 q23 _ _ q74 _ (@Tropic.Mag.scaleLB q7 q23 _ q4 _ q32)) _ (@Tropic.Mag.plus q7 q23 _ _ (@Tropic.Mag.weak q7 q23 _ q16 _ _ q32 q4 _ (Tropic.spot_intro q7 q23 3 q4 13 rfl rfl)
     (Tropic.Step.cost_ub _ _ q153) q154 (Tropic.Mag.twoMark q7 (Scale.v G))) _ (@Tropic.Mag.weak q7 q23 _ q16 q4 _ (Tropic.spot_intro q7 q23 3 q4 13 rfl rfl) q18 _ (Tropic.spot_intro q7 q23 0 q18 13 rfl rfl) q175
     (Tropic.Step.cmp_z _ _ _ _ q33) (Tropic.Mag.twoMark q7 (Scale.v G))))) (@Tropic.checked q7 q23 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q177 :)
   exact Classical.byContradiction q178)

set_option maxHeartbeats 4000000 in
theorem decay_gap :
    G.res (a^c.L) ≺ 1 ∧ c.d ≼ₐ[(G.res (a^c.L))⁻¹] 1 := by
  have h := geometric p l r g c.L
  rw [show (2^c.L : ℕˢ) = c.q from rfl] at h
  dsimp at h
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := a ^ c.L
   let q4 := Scale.res G q3
   let q5 : (Hy ℝ) := hnatCast (Clock.q c)
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := Tropic.Step.one q8
   let q11 := q3⁻¹
   have q13 := fun (q10 : Tropic.Good q8 false false q11) => @Iff.mp (0 < q3) (¬Tropic.Good q8 true true q3) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q3) (@And.left _ _ h) (@Iff.mp _ _ (@Tropic.Step.inv_good q8 q3 q11 rfl _ _)
     (@Tropic.Step.of_zero q8 q11 _ q10))
   have q14 := Tropic.Step.cmp_link q8 q5 q11 q9 (@And.left _ _ (@And.right _ _ (@And.right _ _ h))) q13
   have q15 := @Iff.mp _ (¬Tropic.Cmp q8 q5 (Scale.v G) q9) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
   let q16 := Tropic.Step.two q8
   let q17 := Scale.R.val (Scale.res G q5)
   let q18 := q5 - q17
   let q19 := Scale.R.val q4
   let q20 := q3 - q19
   let q21 := q19⁻¹
   let q22 := Tropic.Step.cost q8 q21
   let q23 := Tropic.Step.cost q8 2
   let q24 : (Tropic.Basis q8) := { base := 13, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q18) fun h => q9) (Tropic.fork q8 2 (fun h => q5) fun h => Scale.v G)) (Tropic.fork q8 5
                                      (Tropic.fork q8 4 (fun h => Tropic.Step.cost q8 (Scale.v G)) fun h => Tropic.Step.cost q8 q5) (Tropic.fork q8 6 (fun h => q17) fun h => q20))) (Tropic.fork q8 11 (Tropic.fork q8 9 (Tropic.fork q8 8
     (fun h => q19) fun h => q21) (Tropic.fork q8 10 (fun h => q22) fun h => q3)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => q11) fun h => Tropic.Step.cost q8 q11) (Tropic.fork q8 14 (fun h => q23) fun h => 2))) }
   have q25 := Tropic.spot_intro q8 q24 3 (Scale.v G) 13 rfl rfl
   have q26 := Tropic.spot_intro q8 q24 4 (Tropic.Step.cost q8 (Scale.v G)) 13 rfl rfl
   have q27 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 q5 (Scale.v G))
   have q28 := Tropic.Mag.weak _ _ _ q16 _ _ q25 _ _ q26 (Tropic.Step.cost_lb q8 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q15) q27
   have q29 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 _ _ _ _ (@Tropic.spot_intro q8 _ 4 _ 13 rfl rfl) (@Tropic.Mag.rightMark q8 _ q5 _ (@Tropic.Mag.rootMark q8 _))) _ q28
   have q30 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 1 q9 13 rfl rfl))) _ q29
   have q31 := Tropic.checked q8 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))))) 13 rfl rfl
   have q32 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 1 q9 13 rfl rfl) _ _ q25 q15 q14 _ q30 q31
   have q33 := Tropic.spot_intro q8 q24 5 (Tropic.Step.cost q8 q5) 13 rfl rfl
   have q34 := @Iff.mp _ (¬Tropic.Cmp q8 q16 q5 q9) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
   have q35 := Tropic.Mag.weak _ _ _ q16 _ _ (Tropic.spot_intro q8 q24 2 q5 13 rfl rfl) _ _ q33 (Tropic.Step.cost_lb q8 q5) (Tropic.Step.cmp_z _ _ _ _ q34) q27
   have q36 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q24 _ q5 _ (@Tropic.spot_intro q8 q24 5 _ 13 rfl rfl) (@Tropic.Mag.leftMark q8 _ q5 _ (@Tropic.Mag.rootMark q8 _))) _ q35
   have q37 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q24 _ _ (@Tropic.Mag.ofOne q8 q24 _ (Tropic.spot_intro q8 q24 1 q9 13 rfl rfl))) _ q36
   have q40 := fun (q6 : ¬Tropic.Cmp q8 (Scale.v G) q5 q9) => have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 1 q9 13 rfl rfl) _ _ (Tropic.spot_intro q8 q24 2 q5 13 rfl rfl) q6 q14 _ q37
     (@Tropic.checked q8 q24 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q38) :)
   have q41 := Tropic.Op.impApp _ _ (@Scale.res_approx G q5) (Classical.byContradiction q40)
   have q42 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q9 q18) (@Iff.refl _) q41
   have q47 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzNeg q8 q24 _ (@Tropic.Lin.radd q8 q24 q18 _ (Tropic.spot_intro q8 q24 0 q18 13 rfl rfl) q17 _ (Tropic.spot_intro q8 q24 6 q17 13 rfl rfl) q5 _
     (Tropic.spot_intro q8 q24 2 q5 13 rfl rfl) (@Tropic.Op.subRow q8 q5 q17)))
   have q53 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q24 1 q9 13 rfl rfl)
   have q58 := fun (q54 : Tropic.Good q8 false false q3) => have q55 := (Iff.mpr (Tropic.Step.inv_good q8 q3 q11 rfl false false) q54 :); have q56 := (Iff.mp (Tropic.Step.inv_good q8 q3 q11 rfl true true)
     (Tropic.Step.of_zero q8 q11 true q55) :); (@Iff.mp (0 < q3) (¬Tropic.Good q8 true true q3) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q3) (@And.left _ _ h) q56 :)
   have q59 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q8 q24 11 q3 13 rfl rfl) _ _ (Tropic.spot_intro q8 q24 12 q11 13 rfl rfl) rfl q58
   have q60 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q59)
   have q61 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q53
   have q62 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (@Tropic.spot_intro q8 q24 13 _ 13 rfl rfl)
   have q64 := Tropic.Mag.ofUnit _ _ q16 _ (Tropic.Mag.negUnit _ _ _ q53)
   have q69 := fun (q63 : Tropic.Cmp q8 q16 (Tropic.Step.cost q8 q11) q9) => have q65 := (Tropic.Mag.plus _ _ _ _ q64 _ (@Tropic.Mag.weak q8 q24 q16 q16 _ _ (@Tropic.spot_intro q8 q24 13 _ 13 rfl rfl) q9 _
     (Tropic.spot_intro q8 q24 1 q9 13 rfl rfl) q63 (@Tropic.Step.cmp_link q8 q16 q11 _ (@Tropic.Step.cost_lb q8 q11) q13) (@Tropic.Mag.rootMark q8 q16)) :); have q66 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro q8 q24 13 _ 13 rfl rfl) _ q65 (@Tropic.checked q8 q24 _ 13 rfl rfl) :); have q67 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 2 q5 13 rfl rfl) _ _ (Tropic.spot_intro q8 q24 1 q9 13 rfl rfl)
     (@And.right _ _ (@And.right _ _ (@And.right _ _ h))) (Tropic.Step.cmp_z _ _ _ _ q34) q66 :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 1 q9 13 rfl rfl) _ _
     (Tropic.spot_intro q8 q24 2 q5 13 rfl rfl) q34 q14 _ q67 (@Tropic.checked q8 q24 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q68 :)
   have q70 := Tropic.Mag.weak _ _ _ q16 _ _ (@Tropic.spot_intro q8 q24 13 _ 13 rfl rfl) _ _ (Tropic.spot_intro q8 q24 12 q11 13 rfl rfl) (Tropic.Step.cost_ub _ _ q69) (@Tropic.Step.cmp_link q8 q16 q11 _ (@Tropic.Step.cost_lb q8 q11) q13)
     (Tropic.Mag.twoMark q8 (Scale.v G))
   have q71 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q61 _ q60) _ (Tropic.Mag.plus _ _ _ _ q62 _ q70)
   have q73 := fun (q52 : ¬Tropic.Cmp q8 (Scale.v G) q3 q9) => have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 1 q9 13 rfl rfl) _ _ (Tropic.spot_intro q8 q24 11 q3 13 rfl rfl) q52 q14 _ q71
     (@Tropic.checked q8 q24 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q72 :)
   have q74 := Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q73)
   have q75 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q9 q20) (@Iff.refl _) q74
   have q77 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzNeg q8 q24 _ (@Tropic.Lin.radd q8 q24 q20 _ (Tropic.spot_intro q8 q24 7 q20 13 rfl rfl) q19 _ (Tropic.spot_intro q8 q24 8 q19 13 rfl rfl) q3 _
     (Tropic.spot_intro q8 q24 11 q3 13 rfl rfl) (@Tropic.Op.subRow q8 q3 q19)))
   have q83 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (Scale.v G) q5)
   have q84 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 12 q11 13 rfl rfl) _ _ (Tropic.spot_intro q8 q24 1 q9 13 rfl rfl) (And.left (@And.right _ _ (@And.right _ _ h))) q13 (Tropic.Mag.rightMark _ _ _ _ q83)
   have q88 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q24 _ _ q53) _ (@Tropic.Mag.plus q8 q24 _ _ (@Tropic.Mag.marked q8 q24 _ _ _ q26 (@Tropic.Mag.leftMark q8 _ _ q5 q83)) _ (@Tropic.Mag.weak q8 q24 _ q16 _ _ q25 _ _ q26
     (Tropic.Step.cost_lb q8 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q15) (@Tropic.Mag.twoMark q8 _)))
   have q89 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 1 q9 13 rfl rfl) _ _ q25 q15 q14 _ q88 q31
   have q91 := fun (q81 : Tropic.Promo q8 true q3 q20) => have q82 := (Tropic.Step.cmp_link _ q16 _ _ (Tropic.Step.promo_cmp _ _ _ _ q81) q58 :); have q85 := (Tropic.Mag.plus _ _ _ _ q84 _ (@Tropic.Mag.weak q8 q24 _ q16 q3 _
     (Tropic.spot_intro q8 q24 11 q3 13 rfl rfl) q20 _ (Tropic.spot_intro q8 q24 7 q20 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q81) q58 (@Tropic.Mag.twoMark q8 _)) :); have q86 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q24 _ _
     (@Tropic.Mag.times q8 q24 _ _ (@Tropic.Mag.ofUnit q8 q24 _ _ (Tropic.Mag.negUnit _ _ _ q53)) 2) _ (@Tropic.Mag.ofUnit q8 q24 _ _ q59)) _ q85 :); have q87 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q24 7 q20 13 rfl rfl) _ _ (Tropic.spot_intro q8 q24 1 q9 13 rfl rfl) q75 q82 _ q86 (@Tropic.checked q8 q24 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q87 q89) :)
   have q92 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q24 7 q20 13 rfl rfl) q91
   have q96 := fun (q79 : ¬Tropic.Promo q8 true q3 q19) => have q80 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q24 8 q19 13 rfl rfl) q79 :); have q93 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 8))) q80 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))) q92 :); have q94 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q24 _ q3 _ (@Tropic.Lin.radd q8 q24 q20 _ (Tropic.spot_intro q8 q24 7 q20 13 rfl rfl) q19 _
     (Tropic.spot_intro q8 q24 8 q19 13 rfl rfl) q3 _ (Tropic.spot_intro q8 q24 11 q3 13 rfl rfl) (@Tropic.Op.subRow q8 q3 q19))) _ q93 :);
     (Tropic.Lin.finish q8 q24 true q3 true (Tropic.Pack.spot (Nat.pow 13 11)) (Tropic.spot_intro q8 q24 11 q3 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.spot
        (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))) q94 0
        (@Tropic.checked q8 q24 _ 13 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q3) (@And.left _ _ h)) :)
   have q97 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q96)
   have q98 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q8 q24 8 q19 13 rfl rfl) _ _ (Tropic.spot_intro q8 q24 9 q21 13 rfl rfl) rfl (Tropic.Step.cmp_link _ q16 _ _ q97 q58)
   have q101 := fun (q99 : Tropic.Good q8 false false q22) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q99)
   have q107 := fun (q105 : Tropic.Good q8 false false q21) => Tropic.Step.cmp_link _ q16 _ _ q97 q58 (@Iff.mp _ _ (@Tropic.Step.inv_good q8 q19 q21 rfl _ _) q105)
   have q108 := Tropic.Mag.weak _ _ _ q16 _ _ (Tropic.spot_intro q8 q24 9 q21 13 rfl rfl) _ _ (Tropic.spot_intro q8 q24 10 q22 13 rfl rfl) (Tropic.Step.cost_lb q8 q21) q107 (Tropic.Mag.rootMark q8 q16)
   have q121 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q96)
   have q126 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q53)
   have q127 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q98
   have q132 := fun (q51 : Tropic.Cmp q8 q16 q22 q9) => have q102 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 10 q22 13 rfl rfl) _ _ (Tropic.spot_intro q8 q24 1 q9 13 rfl rfl) q51 q101 (Tropic.Mag.rootMark q8 q16) :);
     have q103 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q24 10 q22 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q64 _ q102) (@Tropic.checked q8 q24 _ 13 rfl rfl) :); have q104 := (Tropic.Mag.marked _ _ _ _ _
     (Tropic.spot_intro q8 q24 10 q22 13 rfl rfl) q103 :); have q109 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q98) _ (Tropic.Mag.plus _ _ _ _ q104 _ q108) :); have q117 := (fun (q78 : Tropic.Cmp q8 q16 q19 q3) =>
     have q110 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 8 q19 13 rfl rfl) _ _ (Tropic.spot_intro q8 q24 11 q3 13 rfl rfl) q78 (Tropic.Step.cmp_link _ q16 _ _ q97 q58) (Tropic.Mag.rootMark q8 q16) :);
     have q111 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 q24 q16 q16 _ _ (@Tropic.spot_intro q8 q24 13 _ 13 rfl rfl) q11 _ (Tropic.spot_intro q8 q24 12 q11 13 rfl rfl) (Tropic.Step.cost_ub _ _ q69) (@Tropic.Step.cmp_link q8 q16 q11 _
     (@Tropic.Step.cost_lb q8 q11) q13) (Tropic.Mag.rootMark q8 q16)) _ q110 :); have q112 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q24 q16 _ (Tropic.Mag.negUnit _ _ _ q59)) _ q111 :); have q113 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro q8 q24 13 _ 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q109 _ q112) (@Tropic.checked q8 q24 _ 13 rfl rfl) :); have q114 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q24 13 _ 13 rfl rfl) q113 :);
     have q115 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q53) _ q114 :); have q116 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 1 q9 13 rfl rfl) _ _ (@Tropic.spot_intro q8 q24 13 _ 13 rfl rfl) q69 q14 _ q115
     (@Tropic.checked q8 q24 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q116 :) :); have q118 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q24 11 q3 13 rfl rfl) q117 :); have q123 := (fun
     (q76 : ¬Tropic.Promo q8 false q19 q20) => have q119 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q24 7 q20 13 rfl rfl) q76 :); have q120 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 11))) q118 (Tropic.Pack.spot (Nat.pow 13 7)) q119 :); (Tropic.Lin.finish q8 q24 true q19 true (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.spot_intro q8 q24 8 q19 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 11)))
     (Tropic.Pack.spot (Nat.pow 13 7)))) (Tropic.Lin.plus _ _ _ _ _ q77 _ q120) 0 (@Tropic.checked q8 q24 _ 13 rfl rfl) q121 :) :); have q124 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q123) :);
     have q125 := (Tropic.Step.cmp_link _ q16 _ _ q124 (Tropic.Step.cmp_link _ q16 _ _ q97 q58) :); have q128 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q8 q24 10 q22 13 rfl rfl) (@Tropic.Mag.forceMark q8 q24 _ q21 _
     (Tropic.spot_intro q8 q24 10 q22 13 rfl rfl) _ (@Tropic.Mag.plus q8 q24 _ _ q126 _ (@Tropic.Mag.weak q8 q24 _ q16 q22 _ (Tropic.spot_intro q8 q24 10 q22 13 rfl rfl) q9 _ (Tropic.spot_intro q8 q24 1 q9 13 rfl rfl) q51 q101
     (Tropic.Mag.twoMark q8 (Scale.v G)))) (@Tropic.checked q8 q24 _ 13 rfl rfl)) :); have q129 := (Tropic.Mag.plus _ _ _ _ q128 _ (@Tropic.Mag.plus q8 q24 _ _ (@Tropic.Mag.weak q8 q24 _ q16 q21 _
     (Tropic.spot_intro q8 q24 9 q21 13 rfl rfl) q22 _ (Tropic.spot_intro q8 q24 10 q22 13 rfl rfl) (Tropic.Step.cost_lb q8 q21) q107 (Tropic.Mag.twoMark q8 (Scale.v G))) _ (@Tropic.Mag.weak q8 q24 _ q16 q19 _
     (Tropic.spot_intro q8 q24 8 q19 13 rfl rfl) q20 _ (Tropic.spot_intro q8 q24 7 q20 13 rfl rfl) q124 (Tropic.Step.cmp_link _ q16 _ _ q97 q58) (Tropic.Mag.twoMark q8 (Scale.v G)))) :); have q130 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q126 _ q127) _ q129 :); have q131 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 7 q20 13 rfl rfl) _ _ (Tropic.spot_intro q8 q24 1 q9 13 rfl rfl) q75 q125 _ q130
     (@Tropic.checked q8 q24 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q131 :)
   have q136 := fun (q134 : Tropic.Good q8 false false q23) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q134)
   have q139 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q24 15 2 13 rfl rfl) _ _ (Tropic.spot_intro q8 q24 1 q9 13 rfl rfl) _ _ (Tropic.Op.castRow q8 2)
   have q140 := Tropic.Lin.ofZero q8 q24 true 2 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 1)) 2))))
     (Tropic.Lin.rzNeg _ _ _ q139)
   have q143 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q8 2)
   have q145 := fun (q138 : ¬Tropic.Cmp q8 q16 2 q9) => have q141 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q24 1 q9 13 rfl rfl) q138 :); have q142 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 1))) q141 2 :); (Tropic.Lin.finish q8 q24 true 2 true (Tropic.Pack.spot (Nat.pow 13 15)) (Tropic.spot_intro q8 q24 15 2 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                    (Nat.pow 13 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 1)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) 2))
                                    (Tropic.Lin.plus _ _ _ _ _ q140 _ q142) 0 (@Tropic.checked q8 q24 _ 13 rfl rfl) q143 :)
   have q148 := fun (q146 : Tropic.Good q8 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q8 2) (Tropic.Step.of_zero _ _ true q146)
   have q149 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 15 2 13 rfl rfl) _ _ (Tropic.spot_intro q8 q24 1 q9 13 rfl rfl) (Classical.byContradiction q145) q148 (Tropic.Mag.rootMark q8 q16)
   have q155 := fun (q133 : ¬Tropic.Cmp q8 q16 q23 q9) => have q137 := (Tropic.Mag.weak _ _ _ q16 _ _ (Tropic.spot_intro q8 q24 14 q23 13 rfl rfl) _ _ (Tropic.spot_intro q8 q24 15 2 13 rfl rfl) (Tropic.Step.cost_ub _ _ q133) q136
     (Tropic.Mag.rootMark q8 q16) :); have q150 := (Tropic.Mag.plus _ _ _ _ q64 _ (Tropic.Mag.plus _ _ _ _ q137 _ q149) :); have q151 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q24 14 q23 13 rfl rfl) _ q150
     (@Tropic.checked q8 q24 _ 13 rfl rfl) :); have q152 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q8 q24 14 q23 13 rfl rfl) q151 :); have q153 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q53) _ q152 :);
     have q154 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 1 q9 13 rfl rfl) _ _ (Tropic.spot_intro q8 q24 14 q23 13 rfl rfl) q133 q14 _ q153 (@Tropic.checked q8 q24 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q154 :)
   have q156 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 14 q23 13 rfl rfl) _ _ (Tropic.spot_intro q8 q24 1 q9 13 rfl rfl) (Classical.byContradiction q155) q136 (Tropic.Mag.rootMark q8 q16)
   have q157 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q24 14 q23 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q64 _ q156) (@Tropic.checked q8 q24 _ 13 rfl rfl)
   have q165 := fun (q50 : Grow 2 1 q4) => have q158 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 1 q9 13 rfl rfl) _ _ (Tropic.spot_intro q8 q24 8 q19 13 rfl rfl) (@Iff.mp _ _ (@RTrop.grow G _ _ q4) q50) q14 q157 :);
     have q159 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q53) _ q158 :); have q160 := (Tropic.Mag.plus _ _ _ _ q159 _ (@Tropic.Mag.plus q8 q24 q16 _ (@Tropic.Mag.ofUnit q8 q24 q16 _ (@Tropic.Mag.negUnit q8 q24 _ q98)) _
     (@Tropic.Mag.weak q8 q24 q16 q16 q22 _ (Tropic.spot_intro q8 q24 10 q22 13 rfl rfl) q21 _ (Tropic.spot_intro q8 q24 9 q21 13 rfl rfl) (@Tropic.Step.cost_ub q8 q21 q132) q101 (Tropic.Mag.rootMark q8 q16))) :);
     have q161 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q24 10 q22 13 rfl rfl) _ q160 (@Tropic.checked q8 q24 _ 13 rfl rfl) :); have q162 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q8 q24 10 q22 13 rfl rfl) q161 :);
     have q163 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q53) _ q162 :); have q164 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 1 q9 13 rfl rfl) _ _
     (Tropic.spot_intro q8 q24 10 q22 13 rfl rfl) q132 q14 _ q163 (@Tropic.checked q8 q24 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q164 :)
   have q169 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q8 q24 10 q22 13 rfl rfl) (Tropic.Mag.rootMark q8 q21)
   have q170 := Tropic.Mag.weak _ _ _ q16 _ _ (Tropic.spot_intro q8 q24 9 q21 13 rfl rfl) _ _ (Tropic.spot_intro q8 q24 10 q22 13 rfl rfl) (Tropic.Step.cost_lb q8 q21) q107 (Tropic.Mag.twoMark q8 q21)
   have q171 := Tropic.Mag.ofUnit _ _ q21 _ q98
   have q172 := Tropic.Mag.plus _ _ _ _ q169 _ q170
   have q178 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 q21 (Scale.v G))
   have q179 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q8 q24 10 q22 13 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q178)
   have q180 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 q21 (Scale.v G))
   have q181 := Tropic.Mag.weak _ _ _ q16 _ _ (Tropic.spot_intro q8 q24 9 q21 13 rfl rfl) _ _ (Tropic.spot_intro q8 q24 10 q22 13 rfl rfl) (Tropic.Step.cost_lb q8 q21) q107 q180
   have q218 := fun (q216 : Tropic.Good q8 true true q5) => have q217 := (Tropic.Step.sign_zero q8 q5 (trop_hnatCast (Clock.q c)) q216 :); (Tropic.Step.cmp_z _ _ _ _ q34 q217 :)
   have q224 := fun (q1 : ¬(Much 2 q4 1 ∧ Grow q4⁻¹ (Clock.d c) 1)) => have q168 := (fun (q49 : Tropic.Cmp q8 q21 q17 q9) => have q166 := (@Iff.mpr _ (Tropic.Cmp q8 q21 q17 q9) (@RTrop.grow G (q4⁻¹) (Clock.d c) 1) q49 :);
     have q167 := (@And.intro (Much 2 q4 1) _ (Iff.mpr (@Iff.refl _) q165) q166 :); (q1 q167 :) :); have q176 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 1 q9 13 rfl rfl) _ _
     (Tropic.spot_intro q8 q24 6 q17 13 rfl rfl) q168 q14 _ (@Tropic.Mag.weak q8 q24 _ _ q17 _ (Tropic.spot_intro q8 q24 6 q17 13 rfl rfl) q9 _ (Tropic.spot_intro q8 q24 1 q9 13 rfl rfl) (@Scale.R.mod G _)
     (@Tropic.Step.cmp_z q8 q21 q17 q9 q168) (@Tropic.Mag.rightMark q8 _ q21 _ (@Tropic.Mag.rootMark q8 _))) (@Tropic.checked q8 q24 _ 13 rfl rfl) :); have q187 := (fun (q175 : Tropic.Promo q8 false q19 q20) =>
     have q177 := (Tropic.Step.cmp_link _ q16 _ _ (Tropic.Step.promo_cmp _ _ _ _ q175) (Tropic.Step.cmp_link _ q16 _ _ q97 q58) :); have q182 := (Tropic.Mag.weak _ _ _ q16 _ _ (Tropic.spot_intro q8 q24 8 q19 13 rfl rfl) _ _
     (Tropic.spot_intro q8 q24 7 q20 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q175) (Tropic.Step.cmp_link _ q16 _ _ q97 q58) q180 :); have q183 := (Tropic.Mag.plus _ _ _ _ q179 _ (Tropic.Mag.plus _ _ _ _ q181 _ q182) :);
     have q184 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q24 _ _ (@Tropic.Mag.ofUnit q8 q24 _ _ (Tropic.Mag.negUnit _ _ _ q53)) _ (@Tropic.Mag.ofUnit q8 q24 _ _ q98)) _ q183 :); have q185 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q24 7 q20 13 rfl rfl) _ _ (Tropic.spot_intro q8 q24 1 q9 13 rfl rfl) q75 q177 _ q184 (@Tropic.checked q8 q24 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q176 q185) :) :);
     have q188 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q24 7 q20 13 rfl rfl) q187 :); have q191 := (fun (q173 : ¬Tropic.Cmp q8 q16 q19 q3) => have q174 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q8 q24 11 q3 13 rfl rfl) q173 :); have q189 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 11))) q174 (Tropic.Pack.spot (Nat.pow 13 7)) q188 :); (Tropic.Lin.finish q8 q24 true q19 true
     (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.spot_intro q8 q24 8 q19 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.spot (Nat.pow 13 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 11))) (Tropic.Pack.spot (Nat.pow 13 7)))) (Tropic.Lin.plus _ _ _ _ _ q77 _ q189) 0
     (@Tropic.checked q8 q24 _ 13 rfl rfl) q121 :) :); have q192 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 8 q19 13 rfl rfl) _ _ (Tropic.spot_intro q8 q24 11 q3 13 rfl rfl) (Classical.byContradiction q191)
     (Tropic.Step.cmp_link _ q16 _ _ q97 q58) (Tropic.Mag.twoMark q8 q21) :); have q193 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 q24 q21 q16 _ _ (@Tropic.spot_intro q8 q24 13 _ 13 rfl rfl) q11 _
     (Tropic.spot_intro q8 q24 12 q11 13 rfl rfl) (Tropic.Step.cost_ub _ _ q69) (@Tropic.Step.cmp_link q8 q16 q11 _ (@Tropic.Step.cost_lb q8 q11) q13) (Tropic.Mag.twoMark q8 q21)) _ q192 :); have q194 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q8 q24 q21 _ (Tropic.Mag.negUnit _ _ _ q59)) _ q193 :); have q195 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q171 _ q172) _ q194 :); have q196 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro q8 q24 13 _ 13 rfl rfl) _ q195 (@Tropic.checked q8 q24 _ 13 rfl rfl) :); have q197 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 2 q5 13 rfl rfl) _ _ (Tropic.spot_intro q8 q24 1 q9 13 rfl rfl)
     (@And.right _ _ (@And.right _ _ (@And.right _ _ h))) (Tropic.Step.cmp_z _ _ _ _ q34) q196 :); have q200 := (fun (q48 : Tropic.Cmp q8 q16 q17 q5) => have q198 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q24 6 q17 13 rfl rfl) _ _ (Tropic.spot_intro q8 q24 2 q5 13 rfl rfl) q48 (Tropic.Step.cmp_z _ _ _ _ q168) (Tropic.Mag.twoMark q8 q21) :); have q199 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q24 1 q9 13 rfl rfl) _ _ (Tropic.spot_intro q8 q24 6 q17 13 rfl rfl) q168 q14 _ (Tropic.Mag.plus _ _ _ _ q197 _ q198) (@Tropic.checked q8 q24 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q199 :) :);
     have q201 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q24 2 q5 13 rfl rfl) q200 :); have q209 := (fun (q45 : ¬Tropic.Good q8 true true q17) => have q205 := (fun (q46 : ¬Tropic.Promo q8 false q17 q18) =>
     have q202 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q24 0 q18 13 rfl rfl) q46 :); have q203 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) q201 (Tropic.Pack.spot
     (Nat.pow 13 0)) q202 :); (Tropic.Lin.finish q8 q24 true q17 true (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.spot_intro q8 q24 6 q17 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.spot (Nat.pow 13 0))))
     (Tropic.Lin.plus _ _ _ _ _ q47 _ q203) 0 (@Tropic.checked q8 q24 _ 13 rfl rfl) q45 :) :); have q206 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q205) :); have q207 := (Tropic.Step.cmp_link _ q16 _ _ q206
     (Tropic.Step.cmp_z _ _ _ _ q168) :); have q208 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 0 q18 13 rfl rfl) _ _ (Tropic.spot_intro q8 q24 1 q9 13 rfl rfl) q42 q207 _ (@Tropic.Mag.plus q8 q24 _ _
     (@Tropic.Mag.strong q8 q24 _ q21 q9 _ (Tropic.spot_intro q8 q24 1 q9 13 rfl rfl) q17 _ (Tropic.spot_intro q8 q24 6 q17 13 rfl rfl) q168 q14) _ (@Tropic.Mag.weak q8 q24 _ q16 q17 _ (Tropic.spot_intro q8 q24 6 q17 13 rfl rfl) q18 _
     (Tropic.spot_intro q8 q24 0 q18 13 rfl rfl) q206 (Tropic.Step.cmp_z _ _ _ _ q168) (Tropic.Mag.twoMark q8 (Scale.v G)))) (@Tropic.checked q8 q24 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q208 :) :); have q211 := (fun
     (q44 : Tropic.Promo q8 true q5 q17) => Tropic.Step.promo_sign _ _ _ _ q44 (Classical.byContradiction q209) :); have q212 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q24 6 q17 13 rfl rfl) q211 :); have q220 := (fun
     (q43 : ¬Tropic.Promo q8 true q5 q18) => have q213 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q24 0 q18 13 rfl rfl) q43 :); have q214 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) q212
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q213 :); have q215 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q24 _ q5 _ (@Tropic.Lin.radd q8 q24 q18 _ (@Tropic.spot_intro q8 q24 0 q18 13 rfl rfl) q17 _
     (@Tropic.spot_intro q8 q24 6 q17 13 rfl rfl) q5 _ (Tropic.spot_intro q8 q24 2 q5 13 rfl rfl) (@Tropic.Op.subRow q8 q5 q17))) _ q214 :); (Tropic.Lin.finish q8 q24 true q5 true (Tropic.Pack.spot (Nat.pow 13 2))
     (Tropic.spot_intro q8 q24 2 q5 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) q215 0 (@Tropic.checked q8 q24 _ 13 rfl rfl) q218 :) :); have q221 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q220) :); have q222 := (Tropic.Step.cmp_link _ q16 _ _ q221 (Tropic.Step.cmp_z _ _ _ _ q34) :); have q223 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _
     (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) q42 q222 _ (@Tropic.Mag.plus q8 q24 _ _ (@Tropic.Mag.strong q8 q24 _ q16 q9 _ (Tropic.spot_intro q8 q24 1 q9 13 rfl rfl) q5 _ (Tropic.spot_intro q8 q24 2 q5 13 rfl rfl) q34 q14) _
     (@Tropic.Mag.weak q8 q24 _ q16 q5 _ (Tropic.spot_intro q8 q24 2 q5 13 rfl rfl) q18 _ (Tropic.spot_intro q8 q24 0 q18 13 rfl rfl) q221 (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Mag.twoMark q8 (Scale.v G))))
     (@Tropic.checked q8 q24 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q223 :)
   exact Classical.byContradiction q224)

end OAI.NumberTheory.EllipticRank.SAM
