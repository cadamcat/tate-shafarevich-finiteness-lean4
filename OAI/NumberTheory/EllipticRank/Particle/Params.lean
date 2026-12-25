-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Particle.Schedule
public import OAI.NumberTheory.EllipticRank.Particle.Tickets
public import OAI.NumberTheory.RankCircuits.NSA.ShelfQueue

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical

namespace Run
open Oracle ShelfModel

def size : ℕˢ := horizonN ^ capacity

def dial : Hy Clock :=
  Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℝ) × ℕ) (fun ρ => Clock) (fun ρ => schedule (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ)
    (fixed ℝ) Transfer.Prog.empty precision) size) (fixed Clock) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q13 := fun (q1 : Stage) => have q11 := (fun (q2 : Sample → ℕ) (q3 : Rep q1 size q2) => have q9 := (fun (q4 : Sample → ℝ) (q5 : Rep q1 precision q4) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
         (fixed ℝ) _ precision _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ size _ q2 q6 q3 :); have q8 := (Transfer.Prog.fits _ (fun ρ => Clock) (fun ρ =>
         schedule ρ.1.2 ρ.2) _ (fixed Clock) _ q7 (@Transfer.tr_std q1 Type Clock) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q9 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q11 :)
       exact Transfer.doneClose _ _ q13))

theorem size_bound {α : Type} {s : Hy (Finset α)} (h : Fits s) :
    (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Finset α) × ℕ) (fun ρ => #(delta% (delta% ρ.1).2) ≤ (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Finset α) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Finset α)
      (fixed (Finset α)) Transfer.Prog.empty s) size)) := by
  obtain ⟨k,h⟩ := h
  rw [abs_of_pos horizon_inf.1,max_eq_right (by (set_option backward.isDefEq.respectTransparency false in
                                                 have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q3 : RankCircuits.Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                 have q4 := RankCircuits.Tropic.spot_intro q3 ({ base := 11, env := RankCircuits.Tropic.fork q3 1 (RankCircuits.Tropic.fork q3 0 (fun h => 2) fun h => RankCircuits.Tropic.Step.one q3)
                                                                                                   (RankCircuits.Tropic.fork q3 2 (fun h => RankCircuits.Tropic.Op.sub q3 2 horizonH) fun h => horizonH) }) 0 2 11 rfl rfl
                                                 have q5 := RankCircuits.Tropic.spot_intro q3 ({ base := 11, env := RankCircuits.Tropic.fork q3 1 (RankCircuits.Tropic.fork q3 0 (fun h => 2) fun h => RankCircuits.Tropic.Step.one q3)
                                                                                                   (RankCircuits.Tropic.fork q3 2 (fun h => RankCircuits.Tropic.Op.sub q3 2 horizonH) fun h => horizonH) }) 1
                                                   (RankCircuits.Tropic.Step.one q3) 11 rfl rfl
                                                 have q6 := RankCircuits.Tropic.Lin.rscale _ _ _ _ q4 _ _ q5 _ _ (RankCircuits.Tropic.Op.castRow q3 2)
                                                 have q7 := RankCircuits.Tropic.Lin.rzNeg _ _ _ (@RankCircuits.Tropic.Lin.radd q3 _ _ _ (@RankCircuits.Tropic.spot_intro q3 _ 2 _ 11 rfl rfl) _ _
                                                   (@RankCircuits.Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) _ _ q4 (@RankCircuits.Tropic.Op.subRow q3 _ _))
                                                 have q8 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q6) _ q7
                                                 have q9 := RankCircuits.Tropic.Lin.ofZero _ _ true horizonH _ q8
                                                 have q10 := RankCircuits.Tropic.Lin.ofSmall _ _ true _ true _ _ q5 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ horizon_inf))
                                                 have q11 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 11 1))) q10 2
                                                 have q15 := RankCircuits.Tropic.spot_intro q3 ({ base := 11, env := RankCircuits.Tropic.fork q3 1 (RankCircuits.Tropic.fork q3 0 (fun h => 2) fun h => RankCircuits.Tropic.Step.one q3)
                                                                                                    (RankCircuits.Tropic.fork q3 2 (fun h => RankCircuits.Tropic.Op.sub q3 2 horizonH) fun h => horizonH) }) 2
                                                   (RankCircuits.Tropic.Op.sub q3 2 horizonH) 11 rfl rfl
                                                 have q19 := fun (q1 : ¬2 ≤ horizonH) => have q14 := (fun (q12 : ¬RankCircuits.Tropic.Good q3 true false (RankCircuits.Tropic.Op.sub q3 2 horizonH)) => q1 (@Iff.mpr _ _
                                                   (@RankCircuits.Tropic.Op.leSub q3 _ _) (@RankCircuits.Tropic.Step.sign_cover q3 _ q12)) :); have q16 := (RankCircuits.Tropic.Lin.ofGood _ _ _ horizonH _ _ _ q15
                                                   (Classical.byContradiction q14) :); have q17 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q11 (RankCircuits.Tropic.Pack.spot (Nat.pow 11 2)) q16 :);
                                                   (RankCircuits.Tropic.Lin.finish q3 ({ base := 11, env := RankCircuits.Tropic.fork q3 1 (RankCircuits.Tropic.fork q3 0 (fun h => 2) fun h => RankCircuits.Tropic.Step.one q3)
                                                                                           (RankCircuits.Tropic.fork q3 2 (fun h => RankCircuits.Tropic.Op.sub q3 2 horizonH) fun h => horizonH) }) true horizonH true
                                                      (RankCircuits.Tropic.Pack.spot (Nat.pow 11 3)) (@RankCircuits.Tropic.spot_intro _ _ 3 _ 11 rfl rfl) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                      (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 11 0)) 1) (RankCircuits.Tropic.Pack.swap
                                                      (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 11 1)) 2)))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                      (RankCircuits.Tropic.Pack.spot (Nat.pow 11 2)) (RankCircuits.Tropic.Pack.spot (Nat.pow 11 3))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 11 0))))))
                                                      (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 11 1))) 2) (RankCircuits.Tropic.Pack.spot
                                                      (Nat.pow 11 2)))) (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q9 _ q17) 0 (@RankCircuits.Tropic.checked q3 _ _ 11 rfl rfl) (@Iff.mp _ _ (@RankCircuits.Tropic.Op.ltNot q3 _ _)
                                                   (@And.left _ _ horizon_inf)) :)
                                                 exact Classical.byContradiction q19)), abs_one,mul_one] at h
  have g := capacity_large k
  have p := horizonN_gt 1
  unfold horizonH at h
  unfold size
  (suffices q0 : ∀ {x11 : Finset α}, ∀ (capture : ℕ), (@LE.le ℝ instDistribLatticeOfLinearOrder.toSemilatticeInf.toLE (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (Nat.cast #x11)) (@HPow.hPow ℝ ℕ ℝ (@instHPow ℝ ℕ
     (@NPow.toPow ℝ Real.instField.toDivisionRing.toMonoidWithZero.toNPow)) (Nat.cast capture) k)) → ∀ (capture_1 : ℕ), k ≤ capture_1 → 1 < capture → #x11 ≤ capture ^ capture_1 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q9 := @Fits._proof_1 α s
      let q10 := Transfer.Prog.read ((_ : PUnit.{1}) × Finset α) (fun ρ => ℝ) (fun ρ => Nat.cast #ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Finset α) (fixed (Finset α)) Transfer.Prog.empty s) (fixed ℝ) q9
      have q15 := fun (q6 : Stage) => have q13 := (fun (q7 : Sample → ℝ) (q8 : Rep q6 q10 q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q10 _ q7 (@Transfer.Prog.models_empty q6) q8 :);
        have q12 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ (fixed ℝ) _ q11 (@Transfer.tr_std q6 Type ℝ) :); (Transfer.doneBase q6 _ q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type ℝ) q13 :)
      have q20 := @instNPowHy._proof_1 ℝ Real.instField.toDivisionRing.toMonoidWithZero.toNPow k (hnatCast horizonN)
      have q41 := @instPowHy._proof_1 ℕ ℕ NPow.toPow horizonN capacity
      have q58 := fun (q1 : Stage) => have q56 := (fun (q2 : Sample → Finset α) (q3 : Rep q1 s q2) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q10 _ (fun i => Nat.cast #(q2 i)) (@Transfer.Prog.models_empty q1)
        (@Transfer.Prog.rep_read q1 _ _ _ _ _ q9 _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q15) _ q16 :);
        have q18 := (Transfer.rep_rewrite _ _ _ (@internal_abs ℝ _ _ _) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (|q10|) _ (fun i => |Nat.cast #(q2 i)|) (@Transfer.Prog.models_empty q1) q18 :);
        have q54 := (fun (q4 : Sample → ℕ) (q5 : Rep q1 horizonN q4) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast horizonN) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast horizonN) _ (fun i => Nat.cast (q4 i)) (@Transfer.Prog.models_empty q1) q22 :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((hnatCast horizonN ^ k : (Obj.El (fixed ℝ))) :) _ ((fun i => Nat.cast (q4 i) ^ k : (Sample → ℝ)) :) q19 (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q23) :);
        have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q24 :); have q53 := (fun (q26 : Reidx q1) (q27 : ∀ (i : Sample), |Nat.cast #(q2 (q26.run i))| ≤ HPow.hPow (α := ℝ) (Nat.cast (q4 (q26.run i))) k) =>
        have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std k) _ (fun i => k) (@Transfer.Prog.models_empty q26.stage) (@Transfer.tr_std q26.stage ℕ k) :); have q51 := (fun (q28 : Sample → ℕ)
        (q29 : Rep q26.stage capacity q28) => have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ capacity _ q28 q30 q29 :); have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q31 :); have q50 := (fun
        (q33 : Reidx q26.stage) (q34 : ∀ (i : Sample), k ≤ q28 (q33.run i)) => have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std 1) _ (fun i => 1) (@Transfer.Prog.models_empty q33.stage)
        (@Transfer.tr_std q33.stage ℕ 1) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ (fun i => q4 (q26.run (q33.run i))) q35 (Rep.reidx (Rep.reidx q5 q26) q33) :);
        have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q36 :); have q49 := (fun (q38 : Reidx q33.stage) (q39 : ∀ (i : Sample), 1 < q4 (q26.run (q33.run (q38.run i)))) => have q40 := (Transfer.Prog.models_push _
        (fun ρ => Finset α) (fixed (Finset α)) _ s _ (fun i => q2 (q26.run (q33.run (q38.run i)))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q26) q33) q38) :);
        have q42 := (Transfer.Prog.rep_read _ _ _ _ _ q41 _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q38.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx
        (Rep.reidx q5 q26) q33) q38)) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q28 q29 q33) q38)) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (horizonN ^ capacity :) _ (fun i => q4 (q26.run (q33.run
        (q38.run i))) ^ q28 (q33.run (q38.run i)) :) q40 q42 :); have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => #ρ.1.2 ≤ ρ.2) _ _ q43 :); have q47 := (fun (q45 : Sample) => q0 _ (q27 (q33.run (q38.run q45))) _ (q34 (q38.run q45))
        (q39 q45) :); (Transfer.doneBase q38.stage _ (Transfer.finish _ _ q44 q47) :) :); (Transfer.dischargeProof _ _ _ p _ q37 q49 :) :); (Transfer.dischargeProof _ _ _ g _ q32 q50 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q26.stage Type ℕ) q51 :) :); (Transfer.dischargeProof _ _ _ h _ q25 q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q54 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Finset α)) q56 :)
      exact Transfer.doneClose _ _ q58); clear s h g p; intro s capture h capture g p)
  rw [abs_of_nonneg (by positivity)] at h
  exact le_trans (by exact_mod_cast h) (Nat.pow_le_pow_right (by omega) g)

theorem horizon : horizonN ≤ size := by
  have g := capacity_large 1
  unfold size
  (suffices q0 : ∀ (capture : ℕ), 1 ≤ capture → ∀ (capture_1 : ℕ), capture_1 ≤ capture_1 ^ capture from (by
      set_option backward.isDefEq.respectTransparency false in
      have q12 := @instPowHy._proof_1 ℕ ℕ NPow.toPow horizonN capacity
      have q23 := fun (q1 : Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std 1) _ (fun i => 1) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 1) :); have q21 := (fun (q2 : Sample → ℕ)
        (q3 : Rep q1 capacity q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ capacity _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q5 :); have q20 := (fun (q7 : Reidx q1)
        (q8 : ∀ (i : Sample), 1 ≤ q2 (q7.run i)) => have q18 := (fun (q9 : Sample → ℕ) (q10 : Rep q7.stage horizonN q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ q9
        (@Transfer.Prog.models_empty q7.stage) q10 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ q12 _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q11 (@Rep.reidx q1 _ _ _ q2 q3 q7)) :); have q14 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ (horizonN ^ capacity :) _ (fun i => q9 i ^ q2 (q7.run i) :) q11 q13 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :); have q17 := (Transfer.finish _ _ q15 (fun (q16 : Sample) =>
        q0 _ (q8 q16) (q9 q16)) :); (Transfer.doneBase q7.stage _ q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℕ) q18 :) :); (Transfer.dischargeProof _ _ _ g _ q6 q20 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q21 :)
      exact Transfer.doneClose _ _ q23); clear g; intro capture g capture)
  exact Nat.le_self_pow (by omega) _

theorem window :
    (Transfer.Prog.readProp ((_ : PUnit.{1}) × Clock) (fun ρ => Clock.OK (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Clock) (fixed Clock) Transfer.Prog.empty dial)) ∧
    (Transfer.Prog.readProp ((_ : (_ : (_ : (_ : PUnit.{1}) × Clock) × ℕ) × ℕ) × ℝ) (fun ρ => Nat.cast (Clock.span (delta% (delta% (delta% (delta% ρ.1).1).1).2)
       ((delta% (delta% (delta% ρ.1).1).2) + (delta% (delta% (delta% ρ.1).1).2))) * Nat.cast (delta% (delta% ρ.1).2) ≤ (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Clock) × ℕ) × ℕ) (fun ρ => ℝ) (fixed ℝ)
      (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Clock) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Clock) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Clock)
      (fixed Clock) Transfer.Prog.empty dial) capacity) size) width)) := by
  have g := capacity_large 1
  have e := (capacity_small fun k =>
    ⌈Real.exp (Real.exp (Real.exp (Real.exp (1000*(k:ℝ)))))⌉₊).trans
    (show idx ≤ horizonN from by unfold horizonN; (suffices q0 : ∀ (capture : ℕ), capture ≤ max capture (horizonCount capture) from (by
                                                      set_option backward.isDefEq.respectTransparency false in
                                                      have q11 := fun (q1 : Stage) => have q9 := (fun (q2 : Sample → ℕ) (q3 : Rep q1 idx q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ idx _ q2
                                                        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fun ρ => max ρ.2
                                                        (horizonCount ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty idx) (fixed ℕ) horizonN._proof_1) _ (fun i => max (q2 i) (horizonCount (q2 i))) q4
                                                        (@Transfer.Prog.rep_read q1 _ _ _ _ _ horizonN._proof_1 _ q4) :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q5 :); have q8 := (Transfer.finish _ _ q6 (fun
                                                        (q7 : Sample) => q0 (q2 q7)) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q9 :)
                                                      exact Transfer.doneClose _ _ q11); intro capture); exact le_max_left ..)
  unfold dial size width precision horizonH
  (suffices q0 : ∀ (capture : ℕ), (1 ≤ capture) → ∀ (x5 : ℕ), (@LE.le ℕ Nat.instPreorder.toLE (⌈Real.exp (Real.exp (Real.exp (Real.exp (1000 * Nat.cast capture))))⌉₊) x5) → Clock.OK (schedule (max (Nat.cast (nat_lit 2)) (Real.exp (Real.log
     (Real.log (Nat.cast x5)) / Real.log (Real.log (Real.log (Real.log (Nat.cast x5))))))) (x5 ^ capture)) ∧ Nat.cast (Clock.span (schedule (max (Nat.cast (nat_lit 2)) (Real.exp (Real.log (Real.log (Nat.cast x5)) / Real.log (Real.log
     (Real.log (Real.log (Nat.cast x5))))))) (x5 ^ capture)) (capture + capture)) * Nat.cast (x5 ^ capture) ≤ Real.exp (Real.exp (Nat.cast (nat_lit 17) / Nat.cast (nat_lit 16) * Real.log (Real.log (Nat.cast x5)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
      have q19 := fun (q11 : Stage) => have q17 := (fun (q12 : Sample → ℕ) (q13 : Rep q11 capacity q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ capacity _ q12 (@Transfer.Prog.models_empty q11) q13 :);
        have q16 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ⌈Real.exp (Real.exp (Real.exp (Real.exp (1000 * Nat.cast ρ.2))))⌉₊) _ (fixed ℕ) _ q14 (@Transfer.tr_std q11 Type ℕ) :); (Transfer.doneBase q11 _ q16 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type ℕ) q17 :)
      let q22 := Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty capacity
      have q23 := Transfer.doneClose _ _ q19
      let q34 := fixed ℝ
      have q42 := fun (q29 : Stage) => have q40 := (fun (q30 : Sample → ℕ) (q31 : Rep q29 size q30) => have q38 := (fun (q32 : Sample → ℝ) (q33 : Rep q29 precision q32) => have q35 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q34 _ precision _ q32 (@Transfer.Prog.models_empty q29) q33 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ size _ q30 q35 q31 :); have q37 := (Transfer.Prog.fits _ (fun ρ => Clock) (fun ρ =>
        schedule ρ.1.2 ρ.2) _ (fixed Clock) _ q36 (@Transfer.tr_std q29 Type Clock) :); (Transfer.doneBase q29 _ q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 Type ℝ) q38 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 Type ℕ) q40 :)
      let q43 : (Hy ℝ) := hnatCast horizonN
      let q44 := hlog (hlog q43)
      let q45 := hlog q44
      let q46 := hlog q45
      let q47 := q44 / q46
      let q48 := hexp q47
      have q50 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q44 q46
      have q67 := @instPowHy._proof_1 ℕ ℕ NPow.toPow horizonN capacity
      let q70 := Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q34 Transfer.Prog.empty (have l := q44; max 2 (hexp (l / hlog (hlog l))))) (horizonN ^ capacity)
      have q72 := Transfer.doneClose _ _ q42
      let q75 : (Obj.El q34) := 17 / 16
      let q76 := q75 * q44
      let q77 := hexp q76
      have q78 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 17 16
      have q100 := fun (q1 : Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std 1) _ (fun i => 1) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 1) :); have q98 := (fun (q2 : Sample → ℕ)
        (q3 : Rep q1 capacity q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ capacity _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q5 :); have q97 := (fun (q7 : Reidx q1)
        (q8 : ∀ (i : Sample), 1 ≤ q2 (q7.run i)) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ capacity _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :);
        have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q19) _ q20 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fun ρ => ⌈Real.exp
        (Real.exp (Real.exp (Real.exp (1000 * Nat.cast ρ.2))))⌉₊) q22 (fixed ℕ) q23) _ (fun i => ⌈Real.exp (Real.exp (Real.exp (Real.exp (1000 * Nat.cast (q2 (q7.run i))))))⌉₊) (@Transfer.Prog.models_empty q7.stage) q21 :); have q95 := (fun
        (q9 : Sample → ℕ) (q10 : Rep q7.stage horizonN q9) => have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ q9 q24 q10 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q25 :);
        have q94 := (fun (q27 : Reidx q7.stage) (q28 : ∀ (i : Sample), ⌈Real.exp (Real.exp (Real.exp (Real.exp (1000 * Nat.cast (q2 (q7.run (q27.run i)))))))⌉₊ ≤ q9 (q27.run i)) => have q49 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q34 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q27.stage) (@Transfer.tr_std q27.stage ℝ (Nat.cast 2)) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ (fun i => q9 (q27.run i))
        (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q10 q27) :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast horizonN) _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q34 _ q43 _ (fun i => Nat.cast (q9 (q27.run i))) (@Transfer.Prog.models_empty q27.stage) q52 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q43) _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q34 _ (hlog q43) _ (fun i => Real.log (Nat.cast (q9 (q27.run i)))) (@Transfer.Prog.models_empty q27.stage) q54 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hlog q43)) _ q55 :);
        have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ q44 _ (fun i => Real.log (Real.log (Nat.cast (q9 (q27.run i))))) (@Transfer.Prog.models_empty q27.stage) q56 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _
        (hlog._proof_1 q44) _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ q45 _ (fun i => Real.log (Real.log (Real.log (Nat.cast (q9 (q27.run i)))))) (@Transfer.Prog.models_empty q27.stage) q58 :);
        have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q45) _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ q46 _ (fun i => Real.log (Real.log (Real.log (Real.log (Nat.cast (q9
        (q27.run i))))))) q57 q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ q47 _ (fun i => Real.log (Real.log (Nat.cast (q9 (q27.run i)))) / Real.log (Real.log (Real.log (Real.log (Nat.cast (q9 (q27.run i)))))))
        (@Transfer.Prog.models_empty q27.stage) (Transfer.Prog.rep_read _ _ _ _ _ q50 _ q61) :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q47) _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ q48 _
        (fun i => Real.exp (Real.log (Real.log (Nat.cast (q9 (q27.run i)))) / Real.log (Real.log (Real.log (Real.log (Nat.cast (q9 (q27.run i)))))))) q49 q63 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMaxHy._proof_1 ℝ Real.instMax 2 q48) _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ (have l := q44; max 2 (hexp (l / hlog (hlog l)))) _ (fun i => max (Nat.cast 2) (Real.exp (Real.log (Real.log (Nat.cast
        (q9 (q27.run i)))) / Real.log (Real.log (Real.log (Real.log (Nat.cast (q9 (q27.run i))))))))) (@Transfer.Prog.models_empty q27.stage) q65 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ q67 _
        (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q51 (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q7) q27)) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (horizonN ^ capacity :) _ (fun i => q9 (q27.run i) ^ q2 (q7.run
        (q27.run i)) :) q66 q68 :); have q71 := (Transfer.Prog.rep_read _ _ _ q70 _ (Transfer.doneClose _ _ q42) _ q69 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Clock) (fixed Clock) _ (Transfer.Prog.read
        ((_ : (_ : PUnit.{1}) × ℝ) × ℕ) (fun ρ => Clock) (fun ρ => schedule ρ.1.2 ρ.2) q70 (fixed Clock) q72) _ (fun i => schedule (max (Nat.cast 2) (Real.exp (Real.log (Real.log (Nat.cast (q9 (q27.run i)))) / Real.log (Real.log (Real.log
        (Real.log (Nat.cast (q9 (q27.run i))))))))) (q9 (q27.run i) ^ q2 (q7.run (q27.run i))) :) (@Transfer.Prog.models_empty q27.stage) q71 :); have q74 := (Transfer.Prog.tr_readProp _ (fun ρ => Clock.OK ρ.2) _ _ q73 :);
        have q79 := (Transfer.Prog.rep_read _ _ _ _ _ q78 _ (@Transfer.Prog.models_push _ _ _ q34 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q34 _ _ _ _ (@Transfer.Prog.models_empty q27.stage) (@Transfer.tr_std _ ℝ _))
        (@Transfer.tr_std _ ℝ _)) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ q75 _ (fun i => Nat.cast 17 / Nat.cast 16) (@Transfer.Prog.models_empty q27.stage) q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q34 _ q44 _ (fun i => Real.log (Real.log (Nat.cast (q9 (q27.run i))))) q80 q56 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q75 q44) _ q81 :); have q83 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q34 _ q76 _ (fun i => Nat.cast 17 / Nat.cast 16 * Real.log (Real.log (Nat.cast (q9 (q27.run i))))) (@Transfer.Prog.models_empty q27.stage) q82 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _
        (hexp._proof_1 q76) _ q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ q77 _ (fun i => Real.exp (Nat.cast 17 / Nat.cast 16 * Real.log (Real.log (Nat.cast (q9 (q27.run i))))))
        (@Transfer.Prog.models_empty q27.stage) q84 :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q77) _ q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ capacity _ (fun i => q2 (q7.run
        (q27.run i))) q73 (Rep.reidx (Rep.reidx q3 q7) q27) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (horizonN ^ capacity :) _ (fun i => q9 (q27.run i) ^ q2 (q7.run (q27.run i)) :) q87 q68 :);
        have q89 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ (hexp q77) _ (fun i => Real.exp (Real.exp (Nat.cast 17 / Nat.cast 16 * Real.log (Real.log (Nat.cast (q9 (q27.run i))))))) q88 q86 :);
        have q90 := (Transfer.Prog.tr_readProp _ (fun ρ => Nat.cast (Clock.span ρ.1.1.1.2 (ρ.1.1.2 + ρ.1.1.2)) * Nat.cast ρ.1.2 ≤ ρ.2) _ _ q89 :); have q92 := (fun (q91 : Sample) => q0 _ (q8 (q27.run q91)) _ (q28 q91) :);
        have q93 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q74 q90) q92 :); (Transfer.doneBase q27.stage _ q93 :) :); (Transfer.dischargeProof _ _ _ e _ q26 q94 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q7.stage Type ℕ) q95 :) :); (Transfer.dischargeProof _ _ _ g _ q6 q97 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q98 :)
      exact Transfer.doneClose _ _ q100); clear g e; intro capture g capture e)
  exact scheduled g _ e
