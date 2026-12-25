-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Integer
public import OAI.NumberTheory.RankCircuits.NSA.Step

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

variable {p : G.R} {X X' Y Y' Z W : E.Ray}

structure Reel (p : G.R) where
  r : ℤˢ
  nn : 0 ≤ r
  tame : (r : ℝˢ) ≼ₐ[p.val] 1

namespace Reel

variable (R : Reel p)

/-- Number of unit steps along the reel from -r to r. -/
def count : ℕˢ := let z := 2*R.r; (@Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℕ) (fun ρ => Int.toNat ((delta% (delta% ρ.1).2) * (delta% ρ.2))) (@Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ)
  (@Transfer.Prog.push (PUnit.{1}) (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty (@OfNat.ofNat (NSA.Obj.El (fixed ℤ)) (nat_lit 2) (@instOfNatAtLeastTwo (NSA.Obj.El (fixed ℤ)) (nat_lit 2) _ (by
                                      (set_option backward.isDefEq.respectTransparency false in
                                       exact @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)))))) (delta% R.1)) (fixed ℕ) (by
                                      (set_option backward.isDefEq.respectTransparency false in
                                       have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                       have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : @Rep q1 (fixed ℤ) (fun i => ℤ) 2 q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
                                         (fixed ℤ) _ 2 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q10 := (fun (q5 : ShelfModel.Sample → ℤ) (q6 : Rep q1 R.r q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
                                         (fixed ℤ) _ R.r _ q5 q7 q6 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Int.toNat (ρ.1.2 * ρ.2)) _ (fixed ℕ) _ q8 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q9 :) :);
                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q12 :)
                                       exact Transfer.doneClose _ _ q14)))

abbrev Edge := HFin R.count

theorem count_val : (R.count : ℤˢ) = 2*R.r := by
  have h : 0 ≤ 2*R.r := mul_nonneg (by (suffices q0 : @LE.le Int (@Preorder.toLE Int (@PartialOrder.toPreorder Int (@ConditionallyCompletePartialOrderSup.toPartialOrder Int
                                          (@ConditionallyCompletePartialOrder.toConditionallyCompletePartialOrderSup Int (@ConditionallyCompleteLattice.toConditionallyCompletePartialOrder Int
                                          (@ConditionallyCompleteLinearOrder.toConditionallyCompleteLattice Int Int.instConditionallyCompleteLinearOrder)))))) (@OfNat.ofNat Int (nat_lit 0) (@Zero.toOfNat0 Int (@AddZero.toZero Int
                                          (@AddZeroClass.toAddZero Int (@AddMonoid.toAddZeroClass Int (@AddCommMonoid.toAddMonoid Int (@Semiring.toAddCommMonoid Int Int.instSemiring))))))) (@Nat.cast Int instNatCastInt (nat_lit 2)) from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                           have q2 := Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 0 _ (fun i => 0) q1 (@Transfer.tr_std ShelfModel.Stage.first ℤ 0)
                                           have q3 := @Transfer.tr_std ShelfModel.Stage.first ℤ (Nat.cast 2)
                                           have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                           have q5 := Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 2 _ (fun i => Nat.cast 2) q2 q3
                                           have q6 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q5
                                           exact Transfer.finish _ _ q6 (fun (q7 : ShelfModel.Sample) => q0))); norm_num) R.nn
  unfold count
  (suffices q0 : ∀ (capture : ℤ), 0 ≤ Nat.cast 2 * capture → Nat.cast (Int.toNat (Nat.cast 2 * capture)) = Nat.cast 2 * capture from (by
      set_option backward.isDefEq.respectTransparency false in
      have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q23 := fun (q11 : ShelfModel.Stage) => have q21 := (fun (q12 : ShelfModel.Sample → ℤ) (q13 : @Rep q11 (fixed ℤ) (fun i => ℤ) 2 q12) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 2 _ q12
        (@Transfer.Prog.models_empty q11) q13 :); have q19 := (fun (q14 : ShelfModel.Sample → ℤ) (q15 : Rep q11 R.r q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ R.r _ q14 q16 q15 :);
        have q18 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Int.toNat (ρ.1.2 * ρ.2)) _ (fixed ℕ) _ q17 (@Transfer.tr_std q11 Type ℕ) :); (Transfer.doneBase q11 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q11 Type ℤ) q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type ℤ) q21 :)
      have q24 := Transfer.doneClose _ _ q23
      have q25 := @hnatCast._proof_1 ℤ instNatCastInt (have z := 2 * R.r; Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℕ) (fun ρ => Int.toNat (ρ.1.2 * ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ)
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 2) R.r) (fixed ℕ) q24)
      have q35 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℤ 0) :); have q33 := (fun (q2 : ShelfModel.Sample → ℤ)
        (q3 : Rep q1 R.r q2) => have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℤ Int.instMul 2 R.r) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℤ _)) q3) :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (2 * R.r) _ (fun i => Nat.cast 2 * q2 i) q4 q6 :); have q8 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :); have q32 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), 0 ≤ Nat.cast 2 * q2 (q9.run i)) => have q26 := (Transfer.Prog.rep_read _ _ _ _ _ q24 _
        (@Transfer.Prog.models_push _ _ _ _ _ R.r _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std _ ℤ _)) (@Rep.reidx q1 _ _ R.r q2 q3 q9)) :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (have z := 2 * R.r; Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℕ) (fun ρ => Int.toNat (ρ.1.2 * ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ)
        (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 2) R.r) (fixed ℕ) q24) _ (fun i => Int.toNat (Nat.cast 2 * q2 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q26 :);
        have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℤ Int.instMul 2 R.r) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9.stage)
        (@Transfer.tr_std _ ℤ _)) (@Rep.reidx q1 _ _ R.r q2 q3 q9)) :); have q29 := (Transfer.tr_eq _ _ (hnatCast (have z := 2 * R.r; Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℕ) (fun ρ => Int.toNat (ρ.1.2 * ρ.2))
        (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 2) R.r) (fixed ℕ) q24)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q27) q28 :);
        have q31 := (Transfer.finish _ _ q29 (fun (q30 : ShelfModel.Sample) => q0 _ (q10 q30)) :); (Transfer.doneBase q9.stage _ q31 :) :); (Transfer.dischargeProof _ _ _ h _ q8 q32 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q33 :)
      exact Transfer.doneClose _ _ q35); clear h; intro capture h); exact Int.toNat_of_nonneg h

theorem mod : G.Mod R.r := by (set_option backward.isDefEq.respectTransparency false in
                               have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                               let q4 := Tropic.Step.one q3
                               let q7 := Tropic.Step.cost q3 (Scale.R.val p)
                               have q8 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h => hintCast R.r) }) 1 q4 7 rfl rfl
                               have q9 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q8)
                               let q11 := Tropic.Step.two q3
                               have q14 := fun (q12 : Tropic.Good q3 false false q7) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q12)
                               have q16 := Tropic.Mag.ofUnit q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h => hintCast R.r) }) (Scale.v G)
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q9
                               have q21 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h => hintCast R.r) }) 0 q7 7 rfl rfl
                               have q22 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h => hintCast R.r) }) 2
                                 (Scale.R.val p) 7 rfl rfl
                               have q26 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h => hintCast R.r) }) 3
                                 (hintCast R.r) 7 rfl rfl
                               have q28 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h => hintCast R.r) }) (Tropic.Pack.plus
                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 7 3))))) 7 rfl rfl
                               have q30 := fun (q1 : ¬Scale.Mod G (hintCast R.r)) => have q5 := (Tropic.Step.cmp_z q3 (Scale.v G) (hintCast R.r) q4 q1 :); have q6 := (Tropic.Step.cmp_link q3 (Scale.R.val p) (hintCast R.r) q4
                                 (@tame G p R) q5 :); have q20 := (fun (q10 : Tropic.Cmp q3 q11 q7 q4) => have q15 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q7 7 rfl rfl) _ _ q8 q10 q14 (Tropic.Mag.twoMark q3
                                 (Scale.v G)) :); have q17 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q7 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q16 _ q15) (@Tropic.checked q3 _ _ 7 rfl rfl) :);
                                 have q18 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 3 _ 7 rfl rfl) _ _ q8 (@tame G p R) q5 q17 :); have q19 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _
                                 (@Tropic.spot_intro q3 _ 3 _ 7 rfl rfl) q1 q6 _ q18 (@Tropic.checked q3 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q19 :) :); have q23 := (Tropic.Mag.weak _ _ _ q11 _ _ q21 _ _ q22
                                 (Tropic.Step.cost_ub _ _ q20) q14 (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q24 := (Tropic.Mag.plus _ _ _ _ q23 _ (@Tropic.Mag.weak q3 _ _ _ _ _ q22 q4 _ q8 (@Scale.R.mod G p)
                                 (@Tropic.Step.cmp_link q3 q11 q7 _ (Tropic.Step.cost_ub _ _ q20) q14) (@Tropic.Mag.rootMark q3 _)) :); have q25 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 _ 7 rfl rfl) _
                                 (Tropic.Mag.plus _ _ _ _ q16 _ q24) (@Tropic.checked q3 _ _ 7 rfl rfl) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ q26 _ _ q8 (@tame G p R) q5 q25 :);
                                 have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ q26 q1 q6 _ q27 q28 :); (Tropic.Mag.finish _ _ q29 :)
                               exact Classical.byContradiction q30)

theorem R_tame : G.res R.r ≼ₐ[p] 1 := by (set_option backward.isDefEq.respectTransparency false in
                                          let q2 : (Hy ℝ) := hintCast R.r
                                          let q3 := Scale.res G q2
                                          have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                          let q7 := Tropic.Step.one q6
                                          let q9 := Scale.R.val q3
                                          let q12 := q2 - q9
                                          have q13 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q12) fun h => q7) (Tropic.fork q6 2 (fun h => q9) fun h => q2) }) 1 q7 7 rfl rfl
                                          have q14 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q12) fun h => q7) (Tropic.fork q6 2 (fun h => q9) fun h => q2) }) 3 q2 7 rfl rfl
                                          have q15 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Scale.v G) (Scale.R.val p))
                                          have q17 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q12) fun h => q7) (Tropic.fork q6 2 (fun h => q9) fun h => q2) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 7 3))))) 7 rfl rfl
                                          let q24 := Tropic.Step.two q6
                                          have q25 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ q12 _ (@Tropic.spot_intro q6 _ 0 q12 7 rfl rfl) q9 _ (@Tropic.spot_intro q6 _ 2 q9 7 rfl rfl) q2 _ q14
                                            (@Tropic.Op.subRow q6 q2 q9)))
                                          have q29 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q12) fun h => q7) (Tropic.fork q6 2 (fun h => q9) fun h => q2) }) 0 q12 7 rfl rfl
                                          have q36 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q12) fun h => q7) (Tropic.fork q6 2 (fun h => q9) fun h => q2) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                                          have q38 := fun (q1 : ¬Grow p q3 1) => have q10 := (fun (q8 : Tropic.Cmp q6 (Scale.R.val p) q9 q7) => q1 (@Iff.mpr _ _ (@RTrop.grow G p q3 _) q8) :); have q11 := (Tropic.Step.cmp_link q6
                                            (Scale.v G) q9 q7 (@Scale.R.mod G q3) (Tropic.Step.cmp_z _ _ _ _ q10) :); have q20 := (fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q2 q7) => have q16 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ q13
                                            (@tame G p R) (Tropic.Step.cmp_z _ _ _ _ q4) (Tropic.Mag.rightMark _ _ _ _ q15) :); have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q14 q4 q11 _ q16 q17 :);
                                            have q19 := (Tropic.Mag.joinOut _ _ _ _ q18 (@Tropic.Mag.forceOut q6 _ _ _ q7 _ q13 q9 _ (@Tropic.spot_intro q6 _ 2 q9 7 rfl rfl) q10 q11 _ (@Tropic.Mag.weak q6 _ _ _ q9 _
                                            (@Tropic.spot_intro q6 _ 2 q9 7 rfl rfl) q7 _ q13 (@Scale.R.mod G q3) (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.leftMark q6 _ _ _ q15)) (@Tropic.checked q6 _ _ 7 rfl rfl)) :);
                                            (Tropic.Mag.finish _ _ q19 :) :); have q21 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q20) :); have q22 := (@Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q12)
                                            (@Iff.refl _) q21 :); have q28 := (fun (q26 : Tropic.Cmp q6 q24 q9 q2) => have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ (@Tropic.spot_intro q6 _ 2 q9 7 rfl rfl) q10 q11 _
                                            (@Tropic.Mag.plus q6 _ _ _ (@Tropic.Mag.weak q6 _ _ _ q2 _ q14 q7 _ q13 (@tame G p R) (@Tropic.Step.cmp_link q6 q24 q9 q2 q26 (Tropic.Step.cmp_z _ _ _ _ q10)) (@Tropic.Mag.rootMark q6 _)) _
                                            (@Tropic.Mag.weak q6 _ _ q24 q9 _ (@Tropic.spot_intro q6 _ 2 q9 7 rfl rfl) q2 _ q14 q26 (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.twoMark q6 _))) (@Tropic.checked q6 _ _ 7 rfl rfl) :);
                                            (Tropic.Mag.finish _ _ q27 :) :); have q32 := (fun (q23 : ¬Tropic.Cmp q6 q24 q9 q12) => have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))
                                            (Tropic.Lin.ofSmall _ _ false _ true _ _ q14 q28) (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q29 q23) :); (Tropic.Lin.finish _ _ _ _ true _
                                            (@Tropic.spot_intro q6 _ 2 q9 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q25 _ q30) 0 (@Tropic.checked q6 _ _ 7 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q10) :) :);
                                            have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) (Tropic.Step.cmp_z _ _ _ _ q10) :); have q34 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q13 _ _
                                            (@Tropic.spot_intro q6 _ 2 q9 7 rfl rfl) q10 q11 :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 2 q9 7 rfl rfl) _ _ q29 (Classical.byContradiction q32)
                                            (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ q13 q22 q33 _ (Tropic.Mag.plus _ _ _ _ q34 _ q35) q36 :);
                                            (Tropic.Mag.finish _ _ q37 :)
                                          exact Classical.byContradiction q38)

instance : G.Small R.Edge :=
  Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                        let q2 : (Hy ℝ) := hnatCast (count R)
                        have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                        let q6 := Tropic.Step.two q5
                        have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        let q8 := Tropic.Step.one q5
                        have q10 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                        have q11 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q10 rfl
                        let q12 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                        have q13 := Tropic.X.NF.scale q5 q8 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) q12 0 2 1 0 rfl (Tropic.Op.castRow q5 2) (Tropic.X.NF.one q5) q11
                        have q16 := fun (q3 : ¬Tropic.Cmp q5 q6 2 q8) => have q9 := (Tropic.X.D.small _ false _ false q8 _ (Tropic.X.NF.one q5) q3 :); have q14 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q9 q11) q13 :);
                          (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q14) :)
                        have q19 := fun (q17 : Tropic.Good q5 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q17)
                        have q20 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q16) q19
                        let q22 : (Hy ℝ) := hintCast R.r
                        let q23 : (Hy ℝ) := hintCast (hnatCast (count R))
                        let q24 : (Hy ℝ) := hintCast (2 * R.r)
                        let q25 := hintCast 2 * q22
                        have q26 := Tropic.Op.aliasEq q5 q24 q25 (Cash.NSARules.int_mul 2 R.r)
                        have q27 := Tropic.Op.aliasEq q5 (hintCast 2) 2 (@Cash.NSARules.int_num _ q7)
                        have q28 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q10 rfl
                        have q29 := Tropic.X.NF.scale q5 2 (hintCast 2) q12 q12 0 1 0 0 rfl q27 q13 q28
                        let q30 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                        have q31 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q30
                        have q32 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q31 rfl
                        let q33 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) q30
                        have q34 := Tropic.X.NF.mul q5 (hintCast 2) q22 q25 q12 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q30) q33 rfl q29 (Tropic.X.NF.atom q5 q22) q32
                        have q35 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q31 rfl
                        have q36 := Tropic.X.NF.scale q5 q25 q24 q33 q33 0 1 0 0 rfl q26 q34 q35
                        have q37 := Tropic.Op.aliasEq q5 q23 q2 (Cash.NSARules.int_nat (count R))
                        let q38 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                        have q39 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q38
                        have q40 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 rfl
                        let q41 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q38
                        have q42 := Tropic.X.NF.scale q5 q2 q23 q41 q41 0 1 0 0 rfl q37 (Tropic.X.NF.atom q5 q2) q40
                        have q43 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q30 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                        have q44 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q41
                        have q45 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q5) q41 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 2, 0⟩) q30) q33 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q41 q43 q44
                        have q46 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q23 q24) q42 q36 q45
                        have q47 := Tropic.X.Map.eq q5 (Hy ℤ) Cash.NSARules.instEmbeddingElFixedIntReal (hnatCast (count R)) (2 * R.r)
                        have q48 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 q23 q24)) q47 (@count_val G p R)
                        have q49 := Tropic.X.D.good _ _ q2 _ _ _ q46 (Tropic.Step.of_zero _ _ true q48)
                        have q50 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q51 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
                        have q52 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q50 q43 q51
                        have q53 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q31 rfl
                        have q55 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q38)
                        have q56 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q43 q55
                        have q58 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        let q64 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q2) fun h => q22) }
                        have q67 := Tropic.checked q5 q64 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                          (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                        have q69 := fun (q1 : ¬Scale.Mod G q2) => have q61 := (fun (q21 : ¬Tropic.Promo q5 true q2 q22) => have q54 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (@Tropic.X.D.lack q5 q2 _ q22 _ (Tropic.X.NF.atom q5 q22) q21) q53 :);
                          have q57 := (Tropic.X.D.plus _ _ _ _ _ _ q54 (Tropic.X.D.negate _ _ _ _ _ q49 q52) q56 :); have q59 := (Tropic.X.D.doneNeg _ _ _ _ _ q57 (Tropic.X.NF.atom q5 q2) q58 :); have q60 := (Tropic.Step.sign_zero q5 q2
                          (Cash.NSARules.nat_nonneg (count R)) q59 :); (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1 q60 :) :); have q62 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q61) :);
                          have q63 := (Tropic.Step.cmp_link _ q6 _ _ q62 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) :); have q65 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q64 2 q22 7 rfl rfl) _ _
                          (Tropic.spot_intro q5 q64 0 q8 7 rfl rfl) (@mod G p R) q63 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q66 := (Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q64 1 q2 7 rfl rfl) _ _
                          (Tropic.spot_intro q5 q64 2 q22 7 rfl rfl) q62 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _
                          (Tropic.spot_intro q5 q64 0 q8 7 rfl rfl) _ _ (Tropic.spot_intro q5 q64 1 q2 7 rfl rfl) q1 q20 _ (Tropic.Mag.plus _ _ _ _ q65 _ q66) q67 :); (Tropic.Mag.finish _ _ q68 :)
                        exact Classical.byContradiction q69))

theorem short : G.res (hcard R.Edge) ≼ₐ[p] 1 := by
  rw [hcard_hFin]; (set_option backward.isDefEq.respectTransparency false in
                    let q2 : (Hy ℝ) := hnatCast (count R)
                    let q3 := Scale.res G q2
                    have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                    let q7 := Scale.R.val q3
                    let q8 := Tropic.Step.one q6
                    let q11 := Tropic.Step.two q6
                    have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    have q14 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                    have q15 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q14 rfl
                    let q16 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                    have q17 := Tropic.X.NF.scale q6 q8 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) q16 0 2 1 0 rfl (Tropic.Op.castRow q6 2) (Tropic.X.NF.one q6) q15
                    have q20 := fun (q10 : ¬Tropic.Cmp q6 q11 2 q8) => have q13 := (Tropic.X.D.small _ false _ false q8 _ (Tropic.X.NF.one q6) q10 :); have q18 := (Tropic.X.D.donePos _ _ _ _
                      (Tropic.X.D.scale _ _ _ _ _ _ _ _ q13 q15) q17 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q6 2) (Tropic.Step.of_zero _ _ true q18) :)
                    have q23 := fun (q21 : Tropic.Good q6 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q6 2) (Tropic.Step.of_zero _ _ true q21)
                    have q24 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) q23
                    let q25 := q2 - q7
                    let q26 : (Hy ℝ) := hintCast R.r
                    let q27 : (Tropic.Basis q6) := { base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q7) (Tropic.fork q6 2 (fun h => q25) (Tropic.fork q6 3 (fun h => q2) fun h => q26)) }
                    let q28 := Tropic.Mag.join q6 (Scale.R.val p) (Scale.v G)
                    have q29 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q6 q28)
                    have q31 := Tropic.checked q6 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))) 9 rfl rfl
                    let q35 : (Hy ℝ) := hintCast (hnatCast (count R))
                    let q36 : (Hy ℝ) := hintCast (2 * R.r)
                    let q37 := hintCast 2 * q26
                    have q38 := Tropic.Op.aliasEq q6 q36 q37 (Cash.NSARules.int_mul 2 R.r)
                    have q39 := Tropic.Op.aliasEq q6 (hintCast 2) 2 (@Cash.NSARules.int_num _ q12)
                    have q40 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q14 rfl
                    have q41 := Tropic.X.NF.scale q6 2 (hintCast 2) q16 q16 0 1 0 0 rfl q39 q17 q40
                    let q42 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q26 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                    have q43 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q42
                    have q44 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q43 rfl
                    let q45 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨2, 0, 0⟩) q42
                    have q46 := Tropic.X.NF.mul q6 (hintCast 2) q26 q37 q16 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q42) q45 rfl q41 (Tropic.X.NF.atom q6 q26) q44
                    have q47 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q43 rfl
                    have q48 := Tropic.X.NF.scale q6 q37 q36 q45 q45 0 1 0 0 rfl q38 q46 q47
                    have q49 := Tropic.Op.aliasEq q6 q35 q2 (Cash.NSARules.int_nat (count R))
                    let q50 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                    have q51 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q50
                    have q52 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 rfl
                    let q53 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q50
                    have q54 := Tropic.X.NF.scale q6 q2 q35 q53 q53 0 1 0 0 rfl q49 (Tropic.X.NF.atom q6 q2) q52
                    have q55 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q42 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q56 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q53
                    have q57 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q55 q56
                    have q58 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q35 q36) q54 q48 q57
                    have q59 := Tropic.X.Map.eq q6 (Hy ℤ) Cash.NSARules.instEmbeddingElFixedIntReal (hnatCast (count R)) (2 * R.r)
                    have q60 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q35 q36)) q59 (@count_val G p R)
                    have q61 := Tropic.X.D.good _ _ q2 _ _ _ q58 (Tropic.Step.of_zero _ _ true q60)
                    have q62 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q63 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
                    have q64 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q55 q62 q63
                    have q65 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q43 rfl
                    have q67 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q50)
                    have q68 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q55 q67
                    have q70 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q76 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q28)
                    let q98 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q7 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                    have q99 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q98 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q100 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q99 q56
                    have q101 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q2 q7) (Tropic.X.NF.atom q6 q2) (Tropic.X.NF.atom q6 q7) q100
                    have q103 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q99 q62 q63
                    have q104 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q98)
                    have q105 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q62 q104
                    have q113 := Tropic.checked q6 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))))) 9 rfl rfl
                    have q116 := fun (q1 : ¬Grow p q3 1) => have q9 := (fun (q4 : Tropic.Cmp q6 (Scale.R.val p) q7 q8) => q1 (@Iff.mpr _ _ (@RTrop.grow G p q3 _) q4) :); have q30 := (Tropic.Mag.weak q6 q27 q28 (Scale.v G) q7
                      (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q6 q27 1 q7 9 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.spot_intro q6 q27 0 q8 9 rfl rfl) (Tropic.X.G.upper _ _ _ (XRTrop.val G q3) rfl)
                      (Tropic.Step.cmp_z _ _ _ _ q9) q29 :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q8 9 rfl rfl) _ _ (Tropic.spot_intro q6 q27 1 q7 9 rfl rfl) q9 q24 _ q30 q31 :); have q81 := (fun
                      (q33 : ¬Tropic.Cmp q6 (Scale.v G) q2 q8) => have q73 := (fun (q34 : ¬Tropic.Promo q6 true q2 q26) => have q66 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (@Tropic.X.D.lack q6 q2 _ q26 _ (Tropic.X.NF.atom q6 q26) q34) q65 :);
                      have q69 := (Tropic.X.D.plus _ _ _ _ _ _ q66 (Tropic.X.D.negate _ _ _ _ _ q61 q64) q68 :); have q71 := (Tropic.X.D.doneNeg _ _ _ _ _ q69 (Tropic.X.NF.atom q6 q2) q70 :); have q72 := (Tropic.Step.sign_zero q6 q2
                      (Cash.NSARules.nat_nonneg (count R)) q71 :); (Tropic.Step.cmp_z _ _ _ _ q33 q72 :) :); have q74 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q73) :); have q75 := (Tropic.Step.cmp_link _ q11 _ _ q74
                      (Tropic.Step.cmp_z _ _ _ _ q33) :); have q77 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q27 4 q26 9 rfl rfl) _ _ (Tropic.spot_intro q6 q27 0 q8 9 rfl rfl) (@tame G p R) q75 q76 :);
                      have q78 := (Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q6 q27 3 q2 9 rfl rfl) _ _ (Tropic.spot_intro q6 q27 4 q26 9 rfl rfl) q74 (Tropic.Step.cmp_z _ _ _ _ q33) (Tropic.Mag.twoMark q6 q28) :);
                      have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q8 9 rfl rfl) _ _ (Tropic.spot_intro q6 q27 3 q2 9 rfl rfl) q33 q24 _ (Tropic.Mag.plus _ _ _ _ q77 _ q78)
                      (@Tropic.checked q6 q27 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q79) :) :); have q82 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q81) :);
                      have q83 := (@Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q8 q25) (@Iff.refl _) q82 :); have q96 := (fun (q85 : Tropic.Cmp q6 q11 q7 q2) => have q90 := (fun (q86 : ¬Tropic.Promo q6 true q2 q26) =>
                      have q87 := (Tropic.X.D.doneNeg _ _ _ _ _ (@Tropic.X.D.plus q6 _ q2 _ _ _ (@Tropic.X.D.scale q6 _ q2 _ 2 0 _ _ (@Tropic.X.D.lack q6 q2 _ q26 _ (Tropic.X.NF.atom q6 q26) q86) q65)
                      (Tropic.X.D.negate _ _ _ _ _ q61 q64) q68) (Tropic.X.NF.atom q6 q2) q70 :); have q88 := (Tropic.Step.sign_zero q6 q2 (Cash.NSARules.nat_nonneg (count R)) q87 :); (Tropic.Step.cmp_link _ _ _ _ q85
                      (Tropic.Step.cmp_z _ _ _ _ q9) q88 :) :); have q91 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q90) :); have q92 := (Tropic.Step.cmp_link _ _ _ _ q85 (Tropic.Step.cmp_z _ _ _ _ q9) :);
                      have q93 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q27 4 q26 9 rfl rfl) _ _ (Tropic.spot_intro q6 q27 0 q8 9 rfl rfl) (@tame G p R) (Tropic.Step.cmp_link _ q11 _ _ q91 q92) (Tropic.Mag.rootMark q6
                      (Scale.R.val p)) :); have q94 := (Tropic.Mag.plus _ _ _ _ q93 _ (@Tropic.Mag.plus q6 q27 _ _ (@Tropic.Mag.weak q6 q27 _ q11 q2 _ (Tropic.spot_intro q6 q27 3 q2 9 rfl rfl) q26 _
                      (Tropic.spot_intro q6 q27 4 q26 9 rfl rfl) q91 q92 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q27 _ q11 q7 _ (Tropic.spot_intro q6 q27 1 q7 9 rfl rfl) q2 _ (Tropic.spot_intro q6 q27 3 q2 9 rfl rfl) q85
                      (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.twoMark q6 _))) :); have q95 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q8 9 rfl rfl) _ _ (Tropic.spot_intro q6 q27 1 q7 9 rfl rfl) q9 q24 _ q94
                      (@Tropic.checked q6 q27 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q95 :) :); have q97 := (Tropic.X.D.small q6 false q7 false q2 q53 (Tropic.X.NF.atom q6 q2) q96 :); have q108 := (fun (q84 : ¬Tropic.Cmp q6 q11 q7 q25) =>
                      have q102 := (Tropic.X.D.small q6 false q7 true q25 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q98) q53) q101 q84 :);
                      have q106 := (Tropic.X.D.plus _ _ _ _ _ _ q97 (Tropic.X.D.negate _ _ _ _ _ q102 q103) q105 :); have q107 := (Tropic.X.D.donePos _ _ _ _ q106 (Tropic.X.NF.atom q6 q7) :); (Tropic.Step.cmp_z _ _ _ _ q9 q107 :) :);
                      have q109 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q108) (Tropic.Step.cmp_z _ _ _ _ q9) :); have q110 := (Tropic.Mag.strong _ _ q28 _ _ _ (Tropic.spot_intro q6 q27 0 q8 9 rfl rfl) _ _
                      (Tropic.spot_intro q6 q27 1 q7 9 rfl rfl) q9 q24 :); have q111 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q27 1 q7 9 rfl rfl) _ _ (Tropic.spot_intro q6 q27 2 q25 9 rfl rfl) (Classical.byContradiction q108)
                      (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.twoMark q6 q28) :); have q112 := (Tropic.Mag.plus q6 q27 q28 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) q110
                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) q111 :); have q114 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 2 q25 9 rfl rfl) _ _
                      (Tropic.spot_intro q6 q27 0 q8 9 rfl rfl) q83 q109 _ q112 q113 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q114) :)
                    exact Classical.byContradiction q116)

def mark (i : R.Edge) := -R.r + hval i + 1
theorem legal_mark : Legal R.mark := by unfold mark; exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ =>
  ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ)
  (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty (-R.r)) J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ)
  (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (count R)) J) a))))))) (legal_auto 1 J))

theorem bounds (i : R.Edge) : -R.r < R.mark i ∧ R.mark i ≤ R.r := by
  have c := R.count_val
  unfold mark; (suffices q0 : ∀ (capture : ℕ) (capture_1 : ℤ), Nat.cast capture = Nat.cast 2 * capture_1 → ∀ (i : Fin capture), -capture_1 < -capture_1 + Nat.cast i.val + 1 ∧ -capture_1 + Nat.cast i.val + 1 ≤ capture_1 from (by
                   set_option backward.isDefEq.respectTransparency false in
                   have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                   let q19 := -R.r + hnatCast (hval i)
                   have q20 := @instAddHy._proof_1 ℤ Int.instAdd (-R.r) (hnatCast (hval i))
                   have q45 := fun (q1 : ShelfModel.Stage) => have q43 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (count R) q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (count R) _ q2
                     (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt (count R)) _ q6 :); have q41 := (fun (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 R.r q4) =>
                     have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℤ Int.instMul 2 R.r) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _
                     (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℤ _)) q5) :); have q10 := (Transfer.tr_eq _ _ (hnatCast (count R)) _ _ _ q7 q9 :); have q40 := (fun (q11 : Reidx q1) (q12 : ∀ (i : ShelfModel.Sample), Nat.cast (q2
                     (q11.run i)) = Nat.cast 2 * q4 (q11.run i)) => have q38 := (fun (q13 : Reidx q11.stage) (q14 : (i : ShelfModel.Sample) → Fin (q2 (q11.run (q13.run i)))) (q15 : Rep q13.stage i q14) =>
                     have q16 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ R.r _ (fun i => q4 (q11.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q5 q11) q13) :);
                     have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℤ Int.instNegInt R.r) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (-R.r) _ (fun i => -q4 (q11.run (q13.run i)))
                     (@Transfer.Prog.models_empty q13.stage) q17 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (count R) _ (fun i => q2 (q11.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx
                     (Rep.reidx q3 q11) q13) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin (count R)) _ i _ q14 q21 q15 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (count R) i) _ q22 :);
                     have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q14 i).val) (@Transfer.Prog.models_empty q13.stage) q23 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _
                     (@hnatCast._proof_1 ℤ instNatCastInt (hval i)) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast (hval i)) _ (fun i => Nat.cast (q14 i).val) q18 q25 :);
                     have q27 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q19 _ (fun i => -q4 (q11.run (q13.run i)) + Nat.cast (q14 i).val) (@Transfer.Prog.models_empty q13.stage)
                     (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q26) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 1 _ (fun i => 1) q27 (@Transfer.tr_std q13.stage ℤ 1) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _
                     (@instAddHy._proof_1 ℤ Int.instAdd q19 1) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (q19 + 1) _ (fun i => -q4 (q11.run (q13.run i)) + Nat.cast (q14 i).val + 1) q18 q29 :);
                     have q31 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (q19 + 1) _ (fun i => -q4 (q11.run (q13.run i)) + Nat.cast (q14 i).val + 1)
                     (@Transfer.Prog.models_empty q13.stage) q29 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ R.r _ (fun i => q4 (q11.run (q13.run i))) q32 (Rep.reidx (Rep.reidx q5 q11) q13) :);
                     have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q33 :); have q36 := (fun (q35 : ShelfModel.Sample) => q0 _ _ (q12 (q13.run q35)) (q14 q35) :); have q37 := (Transfer.finish _ _
                     (Transfer.tr_and _ _ _ _ q31 q34) q36 :); (Transfer.doneBase q13.stage _ q37 :) :); (Transfer.discharge _ _ (Edge R) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                     (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q11))) q38 :) :); (Transfer.dischargeProof _ _ _ c _ q10 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q41 :) :);
                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q43 :)
                   exact Transfer.doneClose _ _ q45); clear i c; intro capture capture c i); norm_num at c; omega

theorem telescope (f : ℤˢ → G.R) (l : Legal f) :
    f R.r - f (-R.r) =
      Scale.sum (fun i => f (R.mark i) - f (R.mark i - 1)) := by
  have h := Legal.sum_step (f := fun j => f (-R.r + j)) (by exact fun I => plot_fun fun J r x a => Plot.app (l J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push
    ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty (-R.r)) J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fun ρ => ↑ρ.2)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) a))))) R.count
  simp only [mark, add_sub_cancel_right]
  push_cast at h
  rw [R.count_val,show -R.r + 2*R.r = R.r by ring,add_zero] at h
  simp only [← add_assoc] at h
  exact h.symm

def clip (i : ℤˢ) : ℝˢ := min R.r (max (-R.r : ℝˢ) i)
theorem clip_mod (i) : G.Mod (R.clip i) := by unfold clip; (set_option backward.isDefEq.respectTransparency false in
                                                            let q2 : (Hy ℝ) := hintCast R.r
                                                            let q3 := max (-q2) (hintCast i)
                                                            let q4 := min q2 q3
                                                            have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                            let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                            let q8 := Tropic.Step.two q7
                                                            let q10 := Tropic.Step.one q7
                                                            have q12 := fun (q9 : Tropic.Good q7 false false q10) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q9)
                                                            let q14 := Tropic.Op.sub q7 q2 q4
                                                            let q15 := Tropic.Step.zero q7
                                                            let q16 : (Tropic.Basis q7) := { base := 19, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q2) fun h => q4) (Tropic.fork q7 2 (fun h => q14) fun h => q10))
                                                                                               (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => -q2) fun h => q15) (Tropic.fork q7 6 (fun h => Tropic.Op.sub q7 q3 (-q2)) (Tropic.fork q7 7
                                                              (fun h => q3) fun h => Tropic.Op.sub q7 q3 q4))) }
                                                            have q19 := Tropic.checked q7 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 19 1)))))) 19 rfl rfl
                                                            have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q16 4 (-q2) 19 rfl rfl) _ _ (Tropic.spot_intro q7 q16 0 q2 19 rfl rfl) _ _ (Tropic.spot_intro q7 q16 5 q15 19 rfl rfl)
                                                              (Tropic.Op.negRow q7 q2)
                                                            have q24 := Tropic.Lin.rzPlus _ _ _ q23 _ (@Tropic.Lin.rzNeg q7 q16 _ (@Tropic.Lin.radd q7 q16 _ _ (@Tropic.spot_intro q7 q16 6 _ 19 rfl rfl) _ _ (Tropic.spot_intro q7 q16 4
                                                              (-q2) 19 rfl rfl) q3 _ (@Tropic.spot_intro q7 q16 7 q3 19 rfl rfl) (@Tropic.Op.subRow q7 q3 _)))
                                                            have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q16 _ (@Tropic.Lin.radd q7 q16 q14 _ (Tropic.spot_intro q7 q16 2 q14 19 rfl rfl) q4 _
                                                              (Tropic.spot_intro q7 q16 1 q4 19 rfl rfl) q2 _ (Tropic.spot_intro q7 q16 0 q2 19 rfl rfl) (@Tropic.Op.subRow q7 q2 q4))) _ (@Tropic.Lin.radd q7 q16 _ _
                                                              (@Tropic.spot_intro q7 q16 8 _ 19 rfl rfl) q4 _ (Tropic.spot_intro q7 q16 1 q4 19 rfl rfl) q3 _ (@Tropic.spot_intro q7 q16 7 q3 19 rfl rfl) (@Tropic.Op.subRow q7 q3 q4))
                                                            have q26 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q25)
                                                            have q27 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q15)
                                                            have q28 := Tropic.Lin.ofGood q7 q16 true q14 false q15 (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.spot_intro q7 q16 5 q15 19 rfl rfl) q27
                                                            have q29 := Tropic.Lin.plus q7 q16 true q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot
                                                              (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot
                                                              (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
                                                              (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot
                                                              (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))) q26 (Tropic.Pack.spot (Nat.pow 19 5)) q28
                                                            have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q16 2 q14 19 rfl rfl) _ _ (Tropic.spot_intro q7 q16 1 q4 19 rfl rfl) _ _ (Tropic.spot_intro q7 q16 0 q2 19 rfl rfl)
                                                              (Tropic.Op.subRow q7 q2 q4)
                                                            have q42 := Tropic.spot_intro q7 q16 8 (Tropic.Op.sub q7 q3 q4) 19 rfl rfl
                                                            have q43 := Tropic.spot_intro q7 q16 6 (Tropic.Op.sub q7 q3 (-q2)) 19 rfl rfl
                                                            have q44 := Tropic.Lin.ofGood _ _ true q14 false _ _ q43 (Tropic.Op.maxX q7 (-q2) (hintCast i))
                                                            have q56 := Tropic.checked q7 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
                                                            have q58 := fun (q1 : ¬Scale.Mod G q4) => have q21 := (fun (q5 : Tropic.Cmp q7 q8 q4 q2) => have q13 := (Tropic.Step.cmp_link _ _ _ _ q5 (Tropic.Step.cmp_z q7
                                                              (Scale.v G) q4 q10 q1) :); have q17 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q16 0 q2 19 rfl rfl) _ _ (Tropic.spot_intro q7 q16 3 q10 19 rfl rfl) (@mod G p R) q13
                                                              (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q18 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q16 1 q4 19 rfl rfl) _ _ (Tropic.spot_intro q7 q16 0 q2 19 rfl rfl) q5
                                                              (Tropic.Step.cmp_z q7 (Scale.v G) q4 q10 q1) (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q20 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q16 3 q10 19 rfl rfl) _ _
                                                              (Tropic.spot_intro q7 q16 1 q4 19 rfl rfl) q1 q12 _ (Tropic.Mag.plus _ _ _ _ q17 _ q18) q19 :); (Tropic.Mag.finish _ _ q20 :) :);
                                                              have q33 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q16 0 q2 19 rfl rfl) q21 :); have q39 := (fun (q32 : ¬Tropic.Cmp q7 q8 q4 q14) =>
                                                              have q34 := (Tropic.Lin.ofSmall q7 q16 false q4 true q14 (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q7 q16 2 q14 19 rfl rfl) q32 :);
                                                              have q35 := (Tropic.Lin.plus q7 q16 false q4 (Tropic.Pack.spot (Nat.pow 19 0)) q33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q34 :);
                                                              have q37 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q4 _ q36) _ q35 :); (Tropic.Lin.finish _ _ _ _ false _ (Tropic.spot_intro q7 q16 1 q4 19 rfl rfl) _ q37 0
                                                              (@Tropic.checked q7 q16 _ 19 rfl rfl) (Tropic.Step.cmp_z q7 (Scale.v G) q4 q10 q1) :) :); have q40 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39)
                                                              (Tropic.Step.cmp_z q7 (Scale.v G) q4 q10 q1) :); have q41 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q7 q2 q3 q40) :); have q45 := (Tropic.Lin.plus _ _ _ _
                                                              (Tropic.Pack.spot (Nat.pow 19 6)) q44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q42 q41) :); have q50 := (fun
                                                              (q47 : Tropic.Good q7 true true q14) => have q48 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minX q7 q2 q3) q47 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39)
                                                              (Tropic.Step.cmp_z q7 (Scale.v G) q4 q10 q1) q48 :) :); have q52 := (fun (q22 : ¬Tropic.Promo q7 true q14 q2) => have q30 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                              (Tropic.spot_intro q7 q16 0 q2 19 rfl rfl) q22 :); have q31 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q30 2 :);
                                                              have q46 := (Tropic.Lin.plus q7 q16 true q14 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) 2) q31 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6))
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))) q45 :); (Tropic.Lin.finish q7 q16 true q14 true (Tropic.Pack.spot (Nat.pow 19 2))
                                                              (Tropic.spot_intro q7 q16 2 q14 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                              (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                              (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                              (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.plus (Tropic.Pack.times
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))))
                                                              (Tropic.Lin.plus _ _ _ _ _ q29 _ q46) 0 (@Tropic.checked q7 q16 _ 19 rfl rfl) q50 :) :); have q53 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q52) :);
                                                              have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q16 1 q4 19 rfl rfl) _ _ (Tropic.spot_intro q7 q16 2 q14 19 rfl rfl) (Classical.byContradiction q39)
                                                              (Tropic.Step.cmp_z q7 (Scale.v G) q4 q10 q1) (Tropic.Mag.rootMark q7 q8) :); have q55 := (Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q16 2 q14 19 rfl rfl) _ _
                                                              (Tropic.spot_intro q7 q16 0 q2 19 rfl rfl) q53 q40 (Tropic.Mag.rootMark q7 q8) :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q16 0 q2 19 rfl rfl) _ _
                                                              (Tropic.spot_intro q7 q16 1 q4 19 rfl rfl) q21 (Tropic.Step.cmp_link _ q8 _ _ q53 q40) _ (Tropic.Mag.plus _ _ _ _ q54 _ q55) q56 :); (Tropic.Mag.finish _ _ q57 :)
                                                            exact Classical.byContradiction q58)

def head (i : ℤˢ) : Curve G where
  run x := min x (R.clip i)
  mono := fun _ _ h => min_le_min h le_rfl
  mod := fun _ m => m.min (R.clip_mod i)
  legal := by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) a) (legal_auto (clip R i) J))

theorem legal_clip : Legal R.clip := by unfold clip; exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ)
  (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty ↑R.r) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => max ρ.1.2 ρ.2) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty (-↑R.r)) J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℝ) (fun ρ => ↑ρ.2)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) a)))))
theorem legal_head : Legal R.head := by unfold head; (set_option backward.isDefEq.respectTransparency false in
                                                               let q6 := internalSpace Dyn
                                                               let q10 := fixed ℝ
                                                               have q59 := fun (q54 : NSA.Obj.El (fixed ℤ)) (q55 : NSA.Obj.El q10) (q56 : NSA.Obj.El q10) (q57 : q55 ≤ q56) => have q58 := (@le_rfl (NSA.Obj.El q10) instPreorderHy
                                                                 (clip R q54) :); (min_le_min q57 q58 :)
                                                               have q63 := fun (q60 : NSA.Obj.El (fixed ℤ)) (q61 : NSA.Obj.El q10) (q62 : Scale.Mod G q61) => Scale.Mod.min q62 (@clip_mod G p R q60)
                                                               have q78 := fun (q64 : NSA.Obj.El (fixed ℤ)) (q65 : Probe) => have q76 := (fun (q66 : Probe) (q67 : NSA.Obj.El (Arr q66.obj q65.obj)) (q68 : NSA.Obj.El q66.obj → NSA.Obj.El q10)
                                                                 (q69 : Plot q68) => have q72 := (fun (q70 : NSA.Obj.El q66.obj) => @instMinHy._proof_1 ℝ Real.instMin (q68 q70) (clip R q64) :); have q73 := (@legal_auto _ _ _
                                                                 (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q66 :); have q74 := (@legal_auto _ _ _ (NSA.instAllLegalEl q10) (clip R q64) q66 :);
                                                                 have q75 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q73 q69) q74 :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q72 q75 :) :);
                                                                 (@plot_fun q65 (fun i => NSA.Obj.El q10) (fun i x => NSA.Obj.El q10) q6 q6 (fun i => instLawElInternalSpaceDyn q10) (fun i x => instLawElInternalSpaceDyn q10) (fun i x =>
                                                                    min x (clip R q64)) q76 :)
                                                               exact fun (q1 : Probe) => have q53 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El (fixed ℤ)) (q5 : Plot q4) => have q19 := (fun
                                                                 (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → NSA.Obj.El q10) (q11 : Plot q9) => have q14 := (fun (q12 : NSA.Obj.El q7.obj) =>
                                                                 @instMinHy._proof_1 ℝ Real.instMin (q9 q12) (clip R (q4 (ieval q8 q12))) :); have q15 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
                                                                 (Option Unit))) Transfer.Prog.empty q7 :); have q16 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q7) (plot_id q7) :); have q17 := (Plot.app (@legal_clip G p R q7)
                                                                 (Plot.app (Plot.asLegal q5 q7) q16) :); have q18 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q15 q11) q17 :);
                                                                 (@Transfer.Prog.plot_read _ _ _ _ _ _ q14 q18 :) :); have q20 := (@plot_fun q2 (fun i => NSA.Obj.El q10) (fun i x => NSA.Obj.El q10) q6 q6 (fun i =>
                                                                 instLawElInternalSpaceDyn q10) (fun i x => instLawElInternalSpaceDyn q10) (fun i x => min x (clip R (q4 i))) q19 :); have q27 := (fun (q21 : NSA.Obj.El q2.obj) =>
                                                                 have q25 := (@le_rfl (NSA.Obj.El q10) instPreorderHy (clip R (q4 q21)) :); (fun (q22 : NSA.Obj.El q10) (q23 : NSA.Obj.El q10) (q24 : q22 ≤ q23) => min_le_min q24 q25 :) :);
                                                                 have q28 := (@plot_proof _ (fun i => Monotone fun x => min x (clip R (q4 i))) q27 :); have q29 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Curve.legal_mk G q2) q20) q27 q28 :);
                                                                 have q34 := (fun (q30 : NSA.Obj.El q2.obj) => fun (q31 : NSA.Obj.El q10) (q32 : Scale.Mod G q31) => Scale.Mod.min q32 (@clip_mod G p R (q4 q30)) :);
                                                                 have q35 := (@Plot.app _ _ _ _ _ _ _ _ q29 q34 (@plot_proof q2 _ q34) :); have q51 := (fun (q36 : NSA.Obj.El q2.obj) => fun (q37 : Probe) => have q48 := (fun (q38 : Probe)
                                                                 (q39 : NSA.Obj.El (Arr q38.obj q37.obj)) (q40 : NSA.Obj.El q38.obj → NSA.Obj.El q10) (q41 : Plot q40) => have q44 := (fun (q42 : NSA.Obj.El q38.obj) =>
                                                                 @instMinHy._proof_1 ℝ Real.instMin (q40 q42) (clip R (q4 q36)) :); have q45 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q38 :);
                                                                 have q46 := (@legal_auto _ _ _ (NSA.instAllLegalEl q10) (clip R (q4 q36)) q38 :); have q47 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ =>
                                                                 ℝ) q45 q41) q46 :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q44 q47 :) :); (@plot_fun q37 (fun i => NSA.Obj.El q10) (fun i x => NSA.Obj.El q10) q6 q6 (fun i =>
                                                                 instLawElInternalSpaceDyn q10) (fun i x => instLawElInternalSpaceDyn q10) (fun i x => min x (clip R (q4 q36))) q48 :) :); (@Plot.app _ _ _ _ _ _ _ _ q35 q51
                                                                 (@plot_proof q2 _ q51) :) :); (@plot_fun q1 (fun i => NSA.Obj.El (fixed ℤ)) (fun i x => Curve G) q6 (Space.hom q6 q6) (fun i => instLawElInternalSpaceDyn (fixed ℤ))
                                                                                                  (fun i x => Curve.instLawHomInternalSpaceDyn) (fun i i_1 =>
                                                                                                  { run := fun x => min x (clip R i_1), mono := q59 i_1, mod := q63 i_1, legal := q78 i_1 }) q53 :))

theorem clip_eq {j : ℤˢ} (a : -R.r ≤ j) (b : j ≤ R.r) : R.clip j = j := by
  unfold clip; (set_option backward.isDefEq.respectTransparency false in
                let q2 : (Hy ℝ) := hintCast R.r
                let q3 := -q2
                let q4 : (Hy ℝ) := hintCast j
                let q5 := max q3 q4
                let q6 := min q2 q5
                have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                let q9 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q4 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                have q10 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                let q11 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q5 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                let q12 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q11
                have q13 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q12
                have q14 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q10 q13
                have q15 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q5 q4) (Tropic.X.NF.atom q8 q5) (Tropic.X.NF.atom q8 q4) q14
                let q16 := Tropic.Op.sub q8 q6 q4
                have q17 := Tropic.X.D.good _ true q16 false _ _ q15 (Tropic.Op.maxY q8 q3 q4)
                let q19 := Tropic.Step.two q8
                let q20 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q6 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                have q21 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                let q22 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                have q23 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q22)
                have q24 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q21 q23
                have q25 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q2 q6) (Tropic.X.NF.atom q8 q2) (Tropic.X.NF.atom q8 q6) q24
                have q26 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q27 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8))
                have q28 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q26 q21 q27
                have q30 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                let q31 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q9
                have q32 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q31
                have q33 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q30 q32
                have q34 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q4 q2) (Tropic.X.NF.atom q8 q4) (Tropic.X.NF.atom q8 q2) q33
                have q35 := Tropic.X.Map.weak q8 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal j R.r
                have q36 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q4 q2)) q35 b
                have q37 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q38 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q37 q30 q27
                have q39 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q16 _ _ _ q34 q36) q38
                let q40 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q20
                have q41 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q40
                have q42 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q30 q41
                let q43 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q9
                have q44 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q43 q40
                have q45 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q42 q44
                have q46 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q10 q41
                let q47 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q43 q40
                have q48 := Tropic.X.NF.sub q8 q6 q4 q16 q40 q31 q47 (Tropic.Op.subRow q8 q6 q4) (Tropic.X.NF.atom q8 q6) (Tropic.X.NF.atom q8 q4) q46
                let q52 := Tropic.Step.one q8
                let q54 := Tropic.Op.sub q8 q5 q4
                have q57 := fun (q55 : Tropic.Good q8 false false q52) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q55)
                let q62 := Tropic.Step.zero q8
                have q63 := Tropic.X.NF.sub _ q62 _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) _ _ (Tropic.Op.negRow q8 q2) rfl (Tropic.X.NF.atom q8 q2) q30
                have q64 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q26 q13
                have q65 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q5 q3) (Tropic.X.NF.atom q8 q5) q63 q64
                have q66 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                let q67 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q11
                let q68 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q22
                have q69 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q12 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q22) q67 q68 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ)
                  (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q66 q26 q27
                let q71 : (Hy ℝ) := hintCast (-R.r)
                have q72 := Tropic.Op.aliasEq q8 q71 q3 (Cash.NSARules.int_neg R.r)
                have q73 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q22
                have q74 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q73 rfl
                have q75 := Tropic.X.NF.scale q8 q3 q71 q68 q68 0 1 0 0 rfl q72 q63 q74
                have q76 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q68
                have q77 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q8) q43 q68 q31 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q68 q10 q76
                let q78 := Tropic.Op.sub q8 q71 q4
                have q79 := Tropic.X.NF.sub q8 q71 q4 q78 q68 q31 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q43 q68) (Tropic.Op.subRow q8 q71 q4) q75 (Tropic.X.NF.atom q8 q4) q77
                have q80 := Tropic.X.Map.weak q8 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal (-R.r) j
                have q81 := Tropic.X.D.good _ _ q54 _ _ _ q79 (@Iff.mp _ (Tropic.Good q8 true true q78) q80 a)
                have q82 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q10 q30 q27
                have q83 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q67 q31
                let q84 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q67 q31
                have q85 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q84
                have q86 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q83 q30 q85
                have q88 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q89 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q67 q31 q12 q43 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q88 q37 q27
                let q90 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q12 q43
                have q93 := fun (q58 : ¬Tropic.Good q8 false false q54) => have q60 := (fun (q59 : ¬Tropic.Good q8 false false (Tropic.Op.sub q8 q5 q3)) => q58 (Tropic.Op.maxComp q8 q3 q4 q59) :); have q61 := (Tropic.Step.of_zero _ _ true
                  (Classical.byContradiction q60) :); have q70 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q54 _ _ _ q65 q61) q69 :); have q87 := (Tropic.X.D.plus _ _ _ _ _ _ q70 (Tropic.X.D.negate _ _ _ _ _ q81 q82) q86 :);
                  have q91 := (Tropic.X.D.doneNeg q8 true q54 q84 q90 q87 q15 q89 :); have q92 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxY q8 q3 q4) q91 :); (q58 q92 :)
                have q95 := fun (q53 : Tropic.Cmp q8 q19 q52 q54) => Tropic.Step.cmp_link _ _ _ _ q53 q57 (Classical.byContradiction q93)
                have q96 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q66 q10 q27
                have q97 := Tropic.X.D.negate q8 true q52 q90 q84 (Tropic.X.D.small _ true _ true _ _ q15 q95) q96
                have q98 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q99 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q43
                have q100 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q98 q99
                have q101 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q100 q44
                have q102 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q16 q52) q48 (Tropic.X.NF.one q8) q101
                have q103 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q21 q13
                have q104 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q5 q6) (Tropic.X.NF.atom q8 q5) (Tropic.X.NF.atom q8 q6) q103
                have q105 := Tropic.X.D.good _ true q52 false _ _ q104 (Tropic.Op.minY q8 q2 q5)
                let q106 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                have q107 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) q12 q106
                let q108 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q106 q12
                have q109 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q108 q43
                have q110 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q107 q109
                let q111 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q108 q43
                have q112 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q111
                have q113 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q110 q21 q112
                have q115 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q106
                have q116 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q88 q115
                have q117 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q67 q31 q108 q43 q106 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q106 q116 q37 q115
                have q120 := fun (q51 : ¬Tropic.Promo q8 false q52 (Tropic.Op.sub q8 q16 q52)) => have q114 := (Tropic.X.D.plus _ _ _ _ _ _ q105 (Tropic.X.D.lack _ _ _ _ _ q102 q51) q113 :);
                  have q118 := (Tropic.X.D.plus q8 true q52 q84 q111 q106 q97 q114 q117 :); have q119 := (Tropic.X.D.doneNeg _ _ _ _ _ q118 (Tropic.X.NF.one q8) q98 :); (Tropic.Step.pos_one _ q119 :)
                have q121 := Tropic.X.G.sub _ _ q62 _ _ (Tropic.X.G.zero q8 XRTrop.discrete) (XRTrop.hInt R.r) (Tropic.Op.negRow q8 q2)
                have q122 := Tropic.X.G.lo _ _ _ _ (XRTrop.hInt R.r) (Tropic.X.G.hi _ _ _ _ q121 (XRTrop.hInt j))
                have q123 := Tropic.X.G.sub _ _ _ _ _ q122 (XRTrop.hInt j) (Tropic.Op.subRow q8 q6 q4)
                have q126 := fun (q50 : ¬Tropic.Good q8 true true q16) => have q124 := (Tropic.X.Gap.pos _ _ (Tropic.X.G.gap _ _ _ q123 rfl) q50 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q120) q124 :)
                have q135 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q66 q21 q27
                have q137 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q66 q99
                have q138 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q8) q67 q40 q90 q43 q47 q137 q44
                have q142 := fun (q1 : ¬q6 = q4) => have q129 := (fun (q18 : ¬Tropic.Cmp q8 q19 q16 (Tropic.Op.sub q8 q2 q6)) => have q29 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q25 q18) q28 :);
                  have q49 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q29 q39 q45) q48 :); have q127 := (Tropic.Step.sign_zero _ _ q49 (Classical.byContradiction q126) :); have q128 := (@Iff.mpr _
                  (Tropic.Good q8 false false q16) (Tropic.Op.eqSub q8 q6 q4) q127 :); (q1 q128 :) :); have q132 := (fun (q130 : Tropic.Good q8 false false q16) => q1 (@Iff.mpr _ _ (Tropic.Op.eqSub q8 q6 q4) q130) :);
                  have q133 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q129) q132 :); have q134 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q8 q2 q5 q133) :); have q136 := (Tropic.X.D.negate _ _ _ _ _
                  (Tropic.X.D.good _ _ q16 _ _ _ q104 q134) q135 :); have q139 := (Tropic.X.D.plus q8 true q16 q90 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q67 q40) q47 q17 q136 q138 :); have q140 := (Tropic.Step.sign_zero _ _
                  (Tropic.X.D.donePos _ _ _ _ q139 q48) (Classical.byContradiction q126) :); have q141 := (@Iff.mpr _ (Tropic.Good q8 false false q16) (Tropic.Op.eqSub q8 q6 q4) q140 :); (q1 q141 :)
                exact Classical.byContradiction q142)

set_option maxHeartbeats 4000000 in
theorem clip_step (i) :
    R.clip (R.mark i) = R.mark i ∧ R.clip (R.mark i-1) = (R.mark i : ℝˢ)-1 := by
  have h := R.bounds i
  exact ⟨R.clip_eq h.1.le h.2, by
    rw [clip_eq] <;> (first
                      | (set_option backward.isDefEq.respectTransparency false in
                         let q2 : (Hy ℝ) := hintCast (mark R i - 1)
                         let q3 : (Hy ℝ) := hintCast (mark R i)
                         let q4 := q3 - 1
                         have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                         let q8 := Tropic.Op.sub q7 q2 q4
                         let q10 := Tropic.Step.one q7
                         have q11 := Tropic.Op.aliasEq q7 (hintCast 1) q10 Cash.NSARules.int_one
                         have q12 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                         have q13 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
                         have q14 := Tropic.X.NF.scale q7 q10 (hintCast 1) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7)
                           (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) 0 1 0 0 rfl q11 (Tropic.X.NF.one q7) q13
                         have q15 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q16 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q3 1 (@Cash.Proof.eps (Hy ℝ)
                           (Tropic.X.NF.setup q7))))
                         have q17 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q15 q16
                         have q18 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q3 (hintCast 1)) (Tropic.X.NF.atom q7 q3) q14 q17
                         let q19 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7)
                           (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q3 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
                         have q20 := Tropic.Op.aliasEq q7 q2 (q3 - hintCast 1) (Cash.NSARules.int_sub (mark R i) 1)
                         have q21 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q12 rfl
                         have q22 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q3 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
                         have q23 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
                         have q24 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7)
                           (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q3 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
                         have q25 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q21 q23 q24
                         have q26 := Tropic.X.NF.scale q7 (q3 - hintCast 1) q2 q19 q19 0 1 0 0 (@Eq.refl Bool true) q20 q18 q25
                         have q27 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q19
                         have q28 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q2 q4) q26 (@Tropic.X.NF.sub q7 q3 q10 q4 _ _ q19 (@Tropic.Op.subRow q7 q3 q10) (Tropic.X.NF.atom q7 q3) (Tropic.X.NF.one q7) q17) q27
                         have q34 := fun (q1 : ¬q2 = q4) => have q30 := (fun (q5 : ¬Tropic.Cmp q7 (Tropic.Step.two q7) q8 (Tropic.Step.zero q7)) => have q9 := (Tropic.X.D.small _ false _ false _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7))
                           (@Eq.refl (Hy ℝ) (Tropic.Step.zero q7)) q5 :); have q29 := (@Iff.mpr _ (Tropic.Good q7 false false q8) (Tropic.Op.eqSub q7 q2 q4) (Tropic.X.D.donePos _ _ _ _ q9 q28) :); (q1 q29 :) :); have q32 := (fun
                           (q31 : Tropic.Good q7 false false q8) => q1 (@Iff.mpr _ _ (Tropic.Op.eqSub q7 q2 q4) q31) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) q32 rfl :)
                         exact Classical.byContradiction q34)
                      | (set_option backward.isDefEq.respectTransparency false in
                         let q2 := mark R i - 1
                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                         have q5 := Tropic.X.Map.weak q4 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal (-R.r) q2
                         let q6 : (Hy ℝ) := hintCast (mark R i)
                         let q7 : (Hy ℝ) := hintCast (-R.r)
                         let q8 : (Hy ℝ) := hintCast R.r
                         have q9 := Tropic.Op.aliasEq q4 q7 (-q8) (Cash.NSARules.int_neg R.r)
                         let q10 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q8 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                         have q11 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) q10
                         have q12 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q11 rfl
                         have q13 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q14 := Tropic.X.NF.sub _ (Tropic.Step.zero q4) _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) _ _ (Tropic.Op.negRow q4 q8) rfl (Tropic.X.NF.atom q4 q8) q13
                         let q15 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q10
                         have q16 := Tropic.X.NF.scale q4 (-q8) q7 q15 q15 0 1 0 0 (@Eq.refl Bool true) q9 q14 q12
                         have q17 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         let q18 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q6 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                         let q19 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q18
                         have q20 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) q19
                         have q21 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q17 q20
                         have q22 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q6 q7) (Tropic.X.NF.atom q4 q6) q16 q21
                         let q23 := Tropic.Step.one q4
                         have q24 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q25 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) q19
                         let q26 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                         let q27 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                         have q28 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q4) q26 q19 q27 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) q19 q24 q25
                         have q29 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) q19 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q10)
                         have q30 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q28 q29
                         have q31 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (Tropic.Op.sub q4 q6 q7) q23) q22 (Tropic.X.NF.one q4) q30
                         have q32 := Tropic.X.Map.gap q4 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal (mark R i) (-R.r) rfl
                         have q33 := Tropic.X.Gap.pos _ _ q32 (@Iff.mp _ _ (@Tropic.X.Map.strict q4 _ _ _ _) (@And.left _ _ h))
                         let q34 : (Hy ℝ) := hintCast q2
                         let q35 := Tropic.Op.sub q4 q7 q34
                         let q36 : (Hy ℝ) := hintCast 1
                         have q37 := Tropic.Op.aliasEq q4 q36 q23 Cash.NSARules.int_one
                         have q38 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                         have q39 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
                         have q40 := Tropic.X.NF.scale q4 q23 q36 q27 q27 0 1 0 0 rfl q37 (Tropic.X.NF.one q4) q39
                         have q41 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q6 q36) (Tropic.X.NF.atom q4 q6) q40 q28
                         have q42 := Tropic.Op.aliasEq q4 q34 (q6 - q36) (Cash.NSARules.int_sub (mark R i) 1)
                         have q43 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q38 rfl
                         have q44 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) q18
                         have q45 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 rfl
                         have q46 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) q26 q19
                         let q47 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) q26 q19
                         have q48 := @Cash.Proof.mulR (Hy ℝ) (Tropic.X.NF.setup q4) q26 q19 q27 q26 q19 q47 q43 q45 q46
                         have q49 := Tropic.X.NF.scale q4 (q6 - q36) q34 q47 q47 0 1 0 0 (@Eq.refl Bool true) q42 q41 q48
                         have q50 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) q15
                         have q51 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q52 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q53 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4))
                         have q54 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q51 q52 q53
                         have q55 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q54 q50
                         have q56 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q7 q34) q16 q49 q55
                         have q57 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q58 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q24 q57 q53
                         have q59 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q58 q17 q53
                         have q60 := Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.good _ true q35 false _ _ q31 q33) q56 q59
                         have q62 := fun (q1 : ¬-R.r ≤ q2) => q1 (@Iff.mpr _ (Tropic.Good q4 true true q35) q5 q60)
                         exact Classical.byContradiction q62)
                      | (set_option backward.isDefEq.respectTransparency false in
                         have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                         let q4 : (Hy ℝ) := hintCast (mark R i - 1)
                         let q5 : (Hy ℝ) := hintCast R.r
                         let q6 : (Hy ℝ) := hintCast (mark R i)
                         let q7 : (Hy ℝ) := hintCast 1
                         let q8 := Tropic.Step.one q3
                         have q9 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))
                         have q10 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
                         have q11 := Tropic.X.NF.scale q3 q8 q7 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩)
                           (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) 0 1 0 0 rfl (Tropic.Op.aliasEq q3 q7 q8 Cash.NSARules.int_one) (Tropic.X.NF.one q3) q10
                         have q12 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         let q13 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q6 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))
                         let q14 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) q13
                         have q15 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q3) q14
                         have q16 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q12 q15
                         have q17 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q6 q7) (Tropic.X.NF.atom q3 q6) q11 q16
                         have q18 := Tropic.Op.aliasEq q3 q4 (q6 - q7) (Cash.NSARules.int_sub (mark R i) 1)
                         have q19 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q9 rfl
                         have q20 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q3) q13
                         have q21 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
                         have q22 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) q14
                         let q23 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) q14
                         have q24 := @Cash.Proof.mulR (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) q14 (@Cash.Proof.leaf (Hy ℝ)
                           (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) q14 q23 q19 q21 q22
                         have q25 := Tropic.X.NF.scale q3 (q6 - q7) q4 q23 q23 0 1 0 0 (@Eq.refl Bool true) q18 q17 q24
                         have q26 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q5 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q27 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)))
                         have q28 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q26 q27
                         have q29 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q28 q22
                         have q30 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q4 q5) q25 (Tropic.X.NF.atom q3 q5) q29
                         have q35 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q26 q15
                         have q36 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q6 q5) (Tropic.X.NF.atom q3 q6) (Tropic.X.NF.atom q3 q5) q35
                         have q37 := Tropic.X.Map.weak q3 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal (mark R i) R.r
                         have q38 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 q6 q5)) q37 (And.right h)
                         have q39 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q40 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q3))
                         have q41 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q26 q39 q40
                         have q42 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q8 _ _ _ q36 q38) q41
                         have q43 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q28 q39 q27
                         have q45 := fun (q1 : ¬mark R i - 1 ≤ R.r) => have q33 := (fun (q31 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 q4 q5)) => q1 (@Iff.mpr _ _ (@Tropic.X.Map.weak q3 _ _ _ _) (@Tropic.Step.sign_cover q3 _ q31)) :);
                           have q34 := (Tropic.X.D.good _ _ q8 _ _ _ q30 (Classical.byContradiction q33) :); have q44 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q34 q42 q43) (Tropic.X.NF.one q3) q12 :);
                           (Tropic.Step.pos_one _ q44 :)
                         exact Classical.byContradiction q45))⟩

set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
def track (j : ℤˢ) : Curve G where
  run x := R.head j x + (R.r - R.clip j)/2
  mono := fun _ _ h => add_le_add ((R.head j).mono h) le_rfl
  mod := fun x m => by (set_option backward.isDefEq.respectTransparency false in
                        let q2 := hintCast R.r - clip R j
                        have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        let q4 := q2 / 2
                        let q5 := (head R j).run x + q4
                        have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                        let q9 := Tropic.Step.one q8
                        have q11 := fun (q6 : Tropic.Good q8 false false q9) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q6)
                        let q13 := Tropic.Step.two q8
                        have q14 := Tropic.Op.flipMul q8 q2 (Tropic.Op.inv q8 2) q4 (Tropic.Op.divRow q8 q2 2)
                        have q15 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q8 2)
                        have q16 := Tropic.Op.scaleMul q8 (Tropic.Op.inv q8 2) q2 q4 2 1 q14 q15
                        let q17 : (Tropic.Basis q8) := { base := 19, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => q5) fun h => clip R j)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q2) fun h =>
                          hintCast R.r) (Tropic.fork q8 5 (fun h => q4) fun h => (head R j).run x)) }
                        have q18 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q17 5 q4 19 rfl rfl) _ _ (Tropic.spot_intro q8 q17 3 q2 19 rfl rfl) _ _ q16
                        have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ (@Tropic.Lin.rzTimes q8 q17 _ (@Tropic.Lin.radd q8 q17 _ _ (@Tropic.spot_intro q8 q17 6 _ 19 rfl rfl) q4 _
                          (Tropic.spot_intro q8 q17 5 q4 19 rfl rfl) q5 _ (@Tropic.spot_intro q8 q17 1 q5 19 rfl rfl) rfl) 2)
                        have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 _ _ (@Tropic.Lin.radd q8 _ q2 _ (@Tropic.spot_intro q8 _ 3 q2 19 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 2 _ 19 rfl rfl) _ _
                          (@Tropic.spot_intro q8 _ 4 _ 19 rfl rfl) (@Tropic.Op.subRow q8 _ _))) _ q19
                        have q21 := Tropic.spot_intro q8 q17 6 ((head R j).run x) 19 rfl rfl
                        have q27 := Tropic.checked q8 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                          (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) 19 rfl rfl
                        have q33 := Tropic.spot_intro q8 q17 4 (hintCast R.r) 19 rfl rfl
                        have q45 := Tropic.checked q8 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                          (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) 19 rfl rfl
                        have q47 := fun (q1 : ¬Scale.Mod G q5) => have q29 := (fun (q22 : Tropic.Cmp q8 q13 q5 ((head R j).run x)) => have q23 := (Tropic.Step.cmp_link _ _ _ _ q22 (Tropic.Step.cmp_z q8 (Scale.v G) q5 q9 q1) :);
                          have q24 := (Tropic.Mag.weak q8 q17 (Scale.v G) (Scale.v G) ((head R j).run x) (Tropic.Pack.spot (Nat.pow 19 6)) q21 q9 (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro q8 q17 0 q9 19 rfl rfl) (@Curve.mod _
                          (head R j) _ m) q23 (Tropic.Mag.rootMark q8 (Scale.v G)) :); have q25 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q17 1 q5 19 rfl rfl) _ _ q21 q22 (Tropic.Step.cmp_z q8 (Scale.v G) q5 q9 q1)
                          (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q26 := (Tropic.Mag.plus q8 q17 (Scale.v G) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) q24
                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) q25 :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q17 0 q9 19 rfl rfl) _ _
                          (Tropic.spot_intro q8 q17 1 q5 19 rfl rfl) q1 q11 _ q26 q27 :); (Tropic.Mag.finish _ _ q28 :) :); have q30 := (Tropic.Lin.ofSmall q8 q17 false q5 true ((head R j).run x) (Tropic.Pack.spot
                          (Nat.pow 19 6)) q21 q29 :); have q31 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) q30 2 :); have q32 := (Tropic.Lin.plus _ _ _ _ _
                          (Tropic.Lin.ofZero _ _ false q5 _ q20) _ q31 :); have q36 := (fun (q34 : Tropic.Cmp q8 q13 q5 (hintCast R.r)) => have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q17 0 q9 19 rfl rfl) _ _
                          (Tropic.spot_intro q8 q17 1 q5 19 rfl rfl) q1 q11 _ (@Tropic.Mag.plus q8 q17 _ _ (@Tropic.Mag.weak q8 q17 _ _ _ _ q33 q9 _ (Tropic.spot_intro q8 q17 0 q9 19 rfl rfl) (@mod G p R)
                          (@Tropic.Step.cmp_link q8 q13 q5 _ q34 (Tropic.Step.cmp_z q8 (Scale.v G) q5 q9 q1)) (Tropic.Mag.rootMark q8 (Scale.v G))) _ (@Tropic.Mag.weak q8 q17 _ q13 q5 _ (Tropic.spot_intro q8 q17 1 q5 19 rfl rfl) _ _ q33 q34
                          (Tropic.Step.cmp_z q8 (Scale.v G) q5 q9 q1) (Tropic.Mag.twoMark q8 (Scale.v G)))) (@Tropic.checked q8 q17 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q35 :) :); have q37 := (Tropic.Lin.ofSmall q8 q17 false q5 true
                          (hintCast R.r) (Tropic.Pack.spot (Nat.pow 19 4)) q33 q36 :); have q41 := (fun (q12 : ¬Tropic.Cmp q8 q13 q5 (clip R j)) => have q38 := (Tropic.Lin.ofSmall q8 q17 false q5 false (clip R j) (Tropic.Pack.spot
                          (Nat.pow 19 2)) (Tropic.spot_intro q8 q17 2 (clip R j) 19 rfl rfl) q12 :); have q39 := (Tropic.Lin.plus q8 q17 false q5 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q37 (Tropic.Pack.spot
                          (Nat.pow 19 2)) q38 :); (Tropic.Lin.finish q8 q17 false q5 true (Tropic.Pack.spot (Nat.pow 19 1)) (@Tropic.spot_intro q8 _ 1 q5 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 5)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 3)) 1)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                          (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) 2)) (Tropic.Pack.plus
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q39) 1 (@Tropic.checked q8 q17 _ 19 rfl rfl) (Tropic.Step.cmp_z q8
                          (Scale.v G) q5 q9 q1) :) :); have q42 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) (Tropic.Step.cmp_z q8 (Scale.v G) q5 q9 q1) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _
                          (Tropic.spot_intro q8 q17 2 (clip R j) 19 rfl rfl) _ _ (Tropic.spot_intro q8 q17 0 q9 19 rfl rfl) (@clip_mod G p R j) q42 (Tropic.Mag.rootMark q8 (Scale.v G)) :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _
                          (Tropic.spot_intro q8 q17 1 q5 19 rfl rfl) _ _ (Tropic.spot_intro q8 q17 2 (clip R j) 19 rfl rfl) (Classical.byContradiction q41) (Tropic.Step.cmp_z q8 (Scale.v G) q5 q9 q1) (Tropic.Mag.twoMark q8 (Scale.v G)) :);
                          have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q17 0 q9 19 rfl rfl) _ _ (Tropic.spot_intro q8 q17 1 q5 19 rfl rfl) q1 q11 _ (Tropic.Mag.plus _ _ _ _ q43 _ q44) q45 :);
                          (Tropic.Mag.finish _ _ q46 :)
                        exact Classical.byContradiction q47)
  legal := by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Plot.app (Plot.app (Curve.legal_run J) (legal_auto (head R j) J)) a)) (legal_auto ((↑R.r - clip R j) / 2) J))
theorem legal_track : Legal R.track := by unfold track; (set_option backward.isDefEq.respectTransparency false in
                                                         let q6 := internalSpace Dyn
                                                         let q10 := fixed ℝ
                                                         let q13 : (Hy ℝ) := hintCast R.r
                                                         have q26 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℝ)))
                                                         have q38 := @instIsOrderedAddMonoidHy _ _ _ Real.instIsOrderedAddMonoid
                                                         have q39 := @covariant_swap_add_of_covariant_add _ _ _ (@IsOrderedAddMonoid.toAddLeftMono _ _ _ q38)
                                                         have q40 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                         have q54 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         let q55 : Tropic.Kit := { K := NSA.Obj.El q10, field := instFieldHy, order := instLinearOrderHy, strict := q54 }
                                                         let q56 := Tropic.Step.one q55
                                                         have q58 := fun (q53 : Tropic.Good q55 false false q56) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q53)
                                                         let q60 := Tropic.Step.two q55
                                                         have q62 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q55 2)
                                                         let q63 := fun (h : ℕ) => q56
                                                         have q123 := fun (q117 : NSA.Obj.El (fixed ℤ)) (q118 : NSA.Obj.El q10) (q119 : NSA.Obj.El q10) (q120 : q118 ≤ q119) => have q121 := (@le_rfl (NSA.Obj.El q10) instPreorderHy
                                                           ((q13 - clip R q117) / 2) :); (@add_le_add _ _ _ (@IsOrderedAddMonoid.toAddLeftMono _ _ _ q38) q39 _ _ _ _ (@Curve.mono G (head R q117) _ _ q120) q121 :)
                                                         have q163 : (∀ (q124 : NSA.Obj.El (fixed ℤ)) (q125 : NSA.Obj.El q10), Scale.Mod G q125 → Scale.Mod G ((head R q124).run q125 + (q13 - clip R q124) / 2)) := fun (q124 : NSA.Obj.El
                                                           (fixed ℤ)) (q125 : NSA.Obj.El q10) (q126 : Scale.Mod G q125) => let q128 := ((q13 - clip R q124) / 2 :); let q129 := ((head R q124).run q125 + q128 :);
                                                           have q131 := (Tropic.Op.flipMul q55 (q13 - clip R q124) (Tropic.Op.inv q55 2) q128 (Tropic.Op.divRow q55 (q13 - clip R q124) 2) :); have q132 := (Tropic.spot_intro q55
                                                           ({ base := 19, env := Tropic.fork q55 2 (Tropic.fork q55 0 q63 (Tropic.fork q55 1 (fun h => q129) fun h => clip R q124)) (Tropic.fork q55 4 (Tropic.fork q55 3 (fun h =>
                                                           q13 - clip R q124) fun h => q13) (Tropic.fork q55 5 (fun h => q128) fun h => (head R q124).run q125)) }) 5 q128 19 rfl rfl :); have q133 := (Tropic.spot_intro q55
                                                           ({ base := 19, env := Tropic.fork q55 2 (Tropic.fork q55 0 q63 (Tropic.fork q55 1 (fun h => q129) fun h => clip R q124)) (Tropic.fork q55 4 (Tropic.fork q55 3 (fun h =>
                                                           q13 - clip R q124) fun h => q13) (Tropic.fork q55 5 (fun h => q128) fun h => (head R q124).run q125)) }) 3 (q13 - clip R q124) 19 rfl rfl :);
                                                           have q134 := (Tropic.Lin.rscale _ _ _ _ q132 _ _ q133 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q131 q62) :); have q135 := (Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q134) _
                                                           (@Tropic.Lin.rzTimes q55 _ _ (@Tropic.Lin.radd q55 _ _ _ (@Tropic.spot_intro q55 _ 6 _ 19 rfl rfl) q128 _ q132 q129 _ (@Tropic.spot_intro q55 _ 1 q129 19 rfl rfl) rfl) 2) :);
                                                           have q136 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q55 _ _ (@Tropic.Lin.radd q55 _ _ _ (@Tropic.spot_intro q55 _ 3 _ 19 rfl rfl) _ _
                                                           (@Tropic.spot_intro q55 _ 2 _ 19 rfl rfl) q13 _ (@Tropic.spot_intro q55 _ 4 q13 19 rfl rfl) (@Tropic.Op.subRow q55 q13 _))) _ q135 :); have q139 := (Tropic.spot_intro q55
                                                           ({ base := 19, env := Tropic.fork q55 2 (Tropic.fork q55 0 q63 (Tropic.fork q55 1 (fun h => q129) fun h => clip R q124)) (Tropic.fork q55 4 (Tropic.fork q55 3 (fun h =>
                                                           q13 - clip R q124) fun h => q13) (Tropic.fork q55 5 (fun h => q128) fun h => (head R q124).run q125)) }) 6 ((head R q124).run q125) 19 rfl rfl :);
                                                           have q140 := (Tropic.spot_intro q55 ({ base := 19, env := Tropic.fork q55 2 (Tropic.fork q55 0 q63 (Tropic.fork q55 1 (fun h => q129) fun h => clip R q124)) (Tropic.fork q55 4
                                                           (Tropic.fork q55 3 (fun h => q13 - clip R q124) fun h => q13) (Tropic.fork q55 5 (fun h => q128) fun h => (head R q124).run q125)) }) 0 q56 19 rfl rfl :);
                                                           have q151 := (Tropic.spot_intro q55 ({ base := 19, env := Tropic.fork q55 2 (Tropic.fork q55 0 q63 (Tropic.fork q55 1 (fun h => q129) fun h => clip R q124)) (Tropic.fork q55 4
                                                           (Tropic.fork q55 3 (fun h => q13 - clip R q124) fun h => q13) (Tropic.fork q55 5 (fun h => q128) fun h => (head R q124).run q125)) }) 4 q13 19 rfl rfl :);
                                                           have q153 := (Tropic.spot_intro q55 ({ base := 19, env := Tropic.fork q55 2 (Tropic.fork q55 0 q63 (Tropic.fork q55 1 (fun h => q129) fun h => clip R q124)) (Tropic.fork q55 4
                                                           (Tropic.fork q55 3 (fun h => q13 - clip R q124) fun h => q13) (Tropic.fork q55 5 (fun h => q128) fun h => (head R q124).run q125)) }) 2 (clip R q124) 19 rfl rfl :);
                                                           have q162 := (fun (q127 : ¬Scale.Mod G q129) => have q144 := (fun (q137 : Tropic.Cmp q55 q60 q129 ((head R q124).run q125)) => have q138 := (Tropic.Step.cmp_link _ _ _ _ q137
                                                           (Tropic.Step.cmp_z q55 (Scale.v G) q129 q56 q127) :); have q141 := (Tropic.Mag.weak _ _ _ _ _ _ q139 _ _ q140 (@Curve.mod _ (head R q124) _ q126) q138 (Tropic.Mag.rootMark q55
                                                           (Scale.v G)) :); have q142 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q55 _ 1 q129 19 rfl rfl) _ _ q139 q137 (Tropic.Step.cmp_z q55 (Scale.v G) q129 q56 q127)
                                                           (Tropic.Mag.twoMark q55 (Scale.v G)) :); have q143 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q55 _ 0 q56 19 rfl rfl) _ _
                                                           (@Tropic.spot_intro q55 _ 1 q129 19 rfl rfl) q127 q58 _ (Tropic.Mag.plus _ _ _ _ q141 _ q142) (@Tropic.checked q55 _ _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q143 :) :);
                                                           have q145 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q139 q144 :); have q146 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) q145 2 :);
                                                           have q147 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q129 _ q136) _ q146 :); have q150 := (fun (q148 : Tropic.Cmp q55 q60 q129 q13) =>
                                                           have q149 := (Tropic.Mag.forceOut _ _ _ _ _ _ q140 _ _ (@Tropic.spot_intro q55 _ 1 q129 19 rfl rfl) q127 q58 _ (@Tropic.Mag.plus q55 _ _ _ (@Tropic.Mag.weak q55 _ _ _ q13 _
                                                           (@Tropic.spot_intro q55 _ 4 q13 19 rfl rfl) q56 _ q140 (@mod G p R) (@Tropic.Step.cmp_link q55 q60 q129 q13 q148 (Tropic.Step.cmp_z q55 (Scale.v G) q129 q56 q127))
                                                           (Tropic.Mag.rootMark q55 (Scale.v G))) _ (@Tropic.Mag.weak q55 _ _ q60 q129 _ (@Tropic.spot_intro q55 _ 1 q129 19 rfl rfl) q13 _ (@Tropic.spot_intro q55 _ 4 q13 19 rfl rfl) q148
                                                           (Tropic.Step.cmp_z q55 (Scale.v G) q129 q56 q127) (Tropic.Mag.twoMark q55 (Scale.v G)))) (@Tropic.checked q55 _ _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q149 :) :);
                                                           have q152 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q151 q150 :); have q157 := (fun (q130 : ¬Tropic.Cmp q55 q60 q129 (clip R q124)) =>
                                                           have q154 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q153 q130 :); have q155 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q152
                                                           (Tropic.Pack.spot (Nat.pow 19 2)) q154 :); (Tropic.Lin.finish q55 ({ base := 19, env := Tropic.fork q55 2 (Tropic.fork q55 0 q63 (Tropic.fork q55 1 (fun h => q129) fun h =>
                                                                                                                                  clip R q124)) (Tropic.fork q55 4 (Tropic.fork q55 3 (fun h => q13 - clip R q124) fun h => q13)
                                                           (Tropic.fork q55 5 (fun h => q128) fun h => (head R q124).run q125)) }) false q129 true (Tropic.Pack.spot (Nat.pow 19 1)) (@Tropic.spot_intro q55 _ 1 q129 19 rfl rfl)
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 2)))
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 5)) 2)
                                                           (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 3)) 1)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6))
                                                           (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) 2))
                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Lin.plus _ _ _ _ _ q147 _ q155) 1
                                                           (@Tropic.checked q55 _ _ 19 rfl rfl) (Tropic.Step.cmp_z q55 (Scale.v G) q129 q56 q127) :) :); have q158 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q157)
                                                           (Tropic.Step.cmp_z q55 (Scale.v G) q129 q56 q127) :); have q159 := (Tropic.Mag.weak _ _ _ _ _ _ q153 _ _ q140 (@clip_mod G p R q124) q158 (Tropic.Mag.rootMark q55 (Scale.v G)) :);
                                                           have q160 := (Tropic.Mag.plus _ _ _ _ q159 _ (@Tropic.Mag.weak q55 _ _ q60 q129 _ (@Tropic.spot_intro q55 _ 1 q129 19 rfl rfl) _ _ q153 (Classical.byContradiction q157)
                                                           (Tropic.Step.cmp_z q55 (Scale.v G) q129 q56 q127) (Tropic.Mag.twoMark q55 (Scale.v G))) :); have q161 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                           (@Tropic.spot_intro q55 _ 0 q56 19 rfl rfl) _ _ (@Tropic.spot_intro q55 _ 1 q129 19 rfl rfl) q127 q58 _ q160 (@Tropic.checked q55 _ _ 19 rfl rfl) :);
                                                           (Tropic.Mag.finish _ _ q161 :) :); (Classical.byContradiction q162 :)
                                                         have q181 : (∀ (q164 : NSA.Obj.El (fixed ℤ)) (q165 : Probe), Plot fun (i : NSA.Obj.El q165.obj) (x : NSA.Obj.El q10) => (head R q164).run x + (q13 - clip R q164) / OfNat.ofNat
                                                           (nat_lit 2)) := fun (q164 : NSA.Obj.El (fixed ℤ)) (q165 : Probe) => let q171 := ((q13 - clip R q164) / 2 :); have q179 := (fun (q166 : Probe) (q167 : NSA.Obj.El
                                                           (Arr q166.obj q165.obj)) (q168 : NSA.Obj.El q166.obj → NSA.Obj.El q10) (q169 : Plot q168) => have q173 := (fun (q170 : NSA.Obj.El q166.obj) => @instAddHy._proof_1 ℝ Real.instAdd
                                                           ((head R q164).run (q168 q170)) q171 :); have q174 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q166 :); have q175 := (@legal_auto _ _ _
                                                           (@Curve.instAllLegal G) (head R q164) q166 :); have q176 := (Plot.app (Plot.app (@Curve.legal_run G q166) q175) q169 :); have q177 := (@legal_auto _ _ _
                                                           (NSA.instAllLegalEl q10) q171 q166 :); have q178 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q174 q176) q177 :);
                                                           (@Transfer.Prog.plot_read _ _ _ _ _ _ q173 q178 :) :); (@plot_fun q165 (fun i => NSA.Obj.El q10) (fun i x => NSA.Obj.El q10) q6 q6 (fun i => instLawElInternalSpaceDyn q10)
                                                                                                                     (fun i x => instLawElInternalSpaceDyn q10) (fun i x => (head R q164).run x + q171) q179 :)
                                                         exact fun (q1 : Probe) => have q116 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El (fixed ℤ)) (q5 : Plot q4) => have q32 := (fun
                                                           (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → NSA.Obj.El q10) (q11 : Plot q9) => have q15 := (fun (q12 : NSA.Obj.El q7.obj) =>
                                                           @instAddHy._proof_1 ℝ Real.instAdd ((head R (q4 (ieval q8 q12))).run (q9 q12)) ((q13 - clip R (q4 (ieval q8 q12))) / 2) :); have q16 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
                                                           (Option Unit))) Transfer.Prog.empty q7 :); have q17 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q7) (plot_id q7) :); have q18 := (Plot.app (@legal_head G p R q7) (Plot.app
                                                           (Plot.asLegal q5 q7) q17) :); have q19 := (Plot.app (Plot.app (@Curve.legal_run G q7) q18) q11 :); have q22 := (fun (q20 : NSA.Obj.El q7.obj) =>
                                                           @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (q13 - clip R (q4 (ieval q8 q20))) 2 :); have q25 := (fun (q23 : NSA.Obj.El q7.obj) => @instSubHy._proof_1 ℝ Real.instSub q13
                                                           (clip R (q4 (ieval q8 q23))) :); have q27 := (@legal_auto _ _ _ q26 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q10 Transfer.Prog.empty q13) q7 :); have q28 := (Plot.app
                                                           (@legal_clip G p R q7) (Plot.app (Plot.asLegal q5 q7) q17) :); have q29 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q25 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q27 q28) :);
                                                           have q30 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q16 q29) (@legal_auto _ _ _ (NSA.instAllLegalEl q10) 2 q7) :);
                                                           have q31 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q16 q19) (@Transfer.Prog.plot_read _ _ _ _ _ _ q22 q30) :);
                                                           (@Transfer.Prog.plot_read _ _ _ _ _ _ q15 q31 :) :); have q33 := (@plot_fun q2 (fun i => NSA.Obj.El q10) (fun i x => NSA.Obj.El q10) q6 q6 (fun i => instLawElInternalSpaceDyn q10)
                                                           (fun i x => instLawElInternalSpaceDyn q10) (fun i x => (head R (q4 i)).run x + (q13 - clip R (q4 i)) / 2) q32 :); have q44 := (fun (q34 : NSA.Obj.El q2.obj) => have q41 := (@le_rfl
                                                           (NSA.Obj.El q10) instPreorderHy ((q13 - clip R (q4 q34)) / 2) :); (fun (q35 : NSA.Obj.El q10) (q36 : NSA.Obj.El q10) (q37 : q35 ≤ q36) => @add_le_add _ _ _
                                                           (@IsOrderedAddMonoid.toAddLeftMono _ _ _ q38) q39 _ _ _ _ (@Curve.mono G (head R (q4 q34)) _ _ q37) q41 :) :); have q45 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                                                           (@Curve.legal_mk G q2) q33) q44 (@plot_proof q2 _ q44) :); have q94 : (∀ (q46 : NSA.Obj.El q2.obj) (q47 : NSA.Obj.El q10), Scale.Mod G q47 → Scale.Mod G ((head R
                                                                                                                        (q4 q46)).run q47 + (q13 - clip R (q4 q46)) / 2)) := (fun (q46 : NSA.Obj.El q2.obj) (q47 : NSA.Obj.El q10)
                                                           (q48 : Scale.Mod G q47) => let q50 := ((head R (q4 q46)).run q47 :); let q51 := ((q13 - clip R (q4 q46)) / 2 :); let q52 := (q50 + q51 :); have q61 := (Tropic.Op.flipMul q55
                                                           (q13 - clip R (q4 q46)) (Tropic.Op.inv q55 2) q51 (Tropic.Op.divRow q55 (q13 - clip R (q4 q46)) 2) :); have q64 := (Tropic.spot_intro q55
                                                           ({ base := 19, env := Tropic.fork q55 2 (Tropic.fork q55 0 q63 (Tropic.fork q55 1 (fun h => q52) fun h => clip R (q4 q46))) (Tropic.fork q55 4 (Tropic.fork q55 3 (fun h =>
                                                           q13 - clip R (q4 q46)) fun h => q13) (Tropic.fork q55 5 (fun h => q51) fun h => q50)) }) 5 q51 19 rfl rfl :); have q65 := (Tropic.spot_intro q55
                                                           ({ base := 19, env := Tropic.fork q55 2 (Tropic.fork q55 0 q63 (Tropic.fork q55 1 (fun h => q52) fun h => clip R (q4 q46))) (Tropic.fork q55 4 (Tropic.fork q55 3 (fun h =>
                                                           q13 - clip R (q4 q46)) fun h => q13) (Tropic.fork q55 5 (fun h => q51) fun h => q50)) }) 3 (q13 - clip R (q4 q46)) 19 rfl rfl :);
                                                           have q66 := (Tropic.Lin.rscale _ _ _ _ q64 _ _ q65 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q61 q62) :); have q67 := (Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q66) _
                                                           (@Tropic.Lin.rzTimes q55 _ _ (@Tropic.Lin.radd q55 _ q50 _ (@Tropic.spot_intro q55 _ 6 q50 19 rfl rfl) q51 _ q64 q52 _ (@Tropic.spot_intro q55 _ 1 q52 19 rfl rfl) rfl) 2) :);
                                                           have q68 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q55 _ _ (@Tropic.Lin.radd q55 _ _ _ (@Tropic.spot_intro q55 _ 3 _ 19 rfl rfl) _ _
                                                           (@Tropic.spot_intro q55 _ 2 _ 19 rfl rfl) q13 _ (@Tropic.spot_intro q55 _ 4 q13 19 rfl rfl) (@Tropic.Op.subRow q55 q13 _))) _ q67 :); have q71 := (Tropic.spot_intro q55
                                                           ({ base := 19, env := Tropic.fork q55 2 (Tropic.fork q55 0 q63 (Tropic.fork q55 1 (fun h => q52) fun h => clip R (q4 q46))) (Tropic.fork q55 4 (Tropic.fork q55 3 (fun h =>
                                                           q13 - clip R (q4 q46)) fun h => q13) (Tropic.fork q55 5 (fun h => q51) fun h => q50)) }) 6 q50 19 rfl rfl :); have q72 := (Tropic.spot_intro q55
                                                           ({ base := 19, env := Tropic.fork q55 2 (Tropic.fork q55 0 q63 (Tropic.fork q55 1 (fun h => q52) fun h => clip R (q4 q46))) (Tropic.fork q55 4 (Tropic.fork q55 3 (fun h =>
                                                           q13 - clip R (q4 q46)) fun h => q13) (Tropic.fork q55 5 (fun h => q51) fun h => q50)) }) 0 q56 19 rfl rfl :); have q82 := (Tropic.spot_intro q55
                                                           ({ base := 19, env := Tropic.fork q55 2 (Tropic.fork q55 0 q63 (Tropic.fork q55 1 (fun h => q52) fun h => clip R (q4 q46))) (Tropic.fork q55 4 (Tropic.fork q55 3 (fun h =>
                                                           q13 - clip R (q4 q46)) fun h => q13) (Tropic.fork q55 5 (fun h => q51) fun h => q50)) }) 4 q13 19 rfl rfl :); have q83 := (Tropic.spot_intro q55
                                                           ({ base := 19, env := Tropic.fork q55 2 (Tropic.fork q55 0 q63 (Tropic.fork q55 1 (fun h => q52) fun h => clip R (q4 q46))) (Tropic.fork q55 4 (Tropic.fork q55 3 (fun h =>
                                                           q13 - clip R (q4 q46)) fun h => q13) (Tropic.fork q55 5 (fun h => q51) fun h => q50)) }) 2 (clip R (q4 q46)) 19 rfl rfl :); have q90 := (Tropic.spot_intro q55
                                                           ({ base := 19, env := Tropic.fork q55 2 (Tropic.fork q55 0 q63 (Tropic.fork q55 1 (fun h => q52) fun h => clip R (q4 q46))) (Tropic.fork q55 4 (Tropic.fork q55 3 (fun h =>
                                                           q13 - clip R (q4 q46)) fun h => q13) (Tropic.fork q55 5 (fun h => q51) fun h => q50)) }) 1 q52 19 rfl rfl :); have q91 := (Tropic.checked q55
                                                           ({ base := 19, env := Tropic.fork q55 2 (Tropic.fork q55 0 q63 (Tropic.fork q55 1 (fun h => q52) fun h => clip R (q4 q46))) (Tropic.fork q55 4 (Tropic.fork q55 3 (fun h =>
                                                           q13 - clip R (q4 q46)) fun h => q13) (Tropic.fork q55 5 (fun h => q51) fun h => q50)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) 19 rfl rfl :); have q93 := (fun (q49 : ¬Scale.Mod G q52) => have q76 := (fun
                                                           (q69 : Tropic.Cmp q55 q60 q52 q50) => have q70 := (Tropic.Step.cmp_link _ _ _ _ q69 (Tropic.Step.cmp_z q55 (Scale.v G) q52 q56 q49) :);
                                                           have q73 := (Tropic.Mag.weak _ _ _ _ _ _ q71 _ _ q72 (@Curve.mod _ (head R (q4 q46)) _ q48) q70 (Tropic.Mag.rootMark q55 (Scale.v G)) :); have q74 := (Tropic.Mag.weak _ _ _ _ _ _
                                                           (@Tropic.spot_intro q55 _ 1 q52 19 rfl rfl) _ _ q71 q69 (Tropic.Step.cmp_z q55 (Scale.v G) q52 q56 q49) (Tropic.Mag.twoMark q55 (Scale.v G)) :);
                                                           have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q55 _ 0 q56 19 rfl rfl) _ _ (@Tropic.spot_intro q55 _ 1 q52 19 rfl rfl) q49 q58 _
                                                           (Tropic.Mag.plus _ _ _ _ q73 _ q74) (@Tropic.checked q55 _ _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q75 :) :); have q77 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q71 q76) 2 :); have q78 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q52 _ q68) _ q77 :);
                                                           have q81 := (fun (q79 : Tropic.Cmp q55 q60 q52 q13) => have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ q72 _ _ (@Tropic.spot_intro q55 _ 1 q52 19 rfl rfl) q49 q58 _
                                                           (@Tropic.Mag.plus q55 _ _ _ (@Tropic.Mag.weak q55 _ _ _ q13 _ (@Tropic.spot_intro q55 _ 4 q13 19 rfl rfl) q56 _ q72 (@mod G p R) (@Tropic.Step.cmp_link q55 q60 q52 q13 q79
                                                           (Tropic.Step.cmp_z q55 (Scale.v G) q52 q56 q49)) (Tropic.Mag.rootMark q55 (Scale.v G))) _ (@Tropic.Mag.weak q55 _ _ q60 q52 _ (@Tropic.spot_intro q55 _ 1 q52 19 rfl rfl) q13 _
                                                           (@Tropic.spot_intro q55 _ 4 q13 19 rfl rfl) q79 (Tropic.Step.cmp_z q55 (Scale.v G) q52 q56 q49) (Tropic.Mag.twoMark q55 (Scale.v G)))) (@Tropic.checked q55 _ _ 19 rfl rfl) :);
                                                           (Tropic.Mag.finish _ _ q80 :) :); have q86 := (fun (q59 : ¬Tropic.Cmp q55 q60 q52 (clip R (q4 q46))) => have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 19 4))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q82 q81) (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q83 q59) :); (Tropic.Lin.finish q55
                                                           ({ base := 19, env := Tropic.fork q55 2 (Tropic.fork q55 0 q63 (Tropic.fork q55 1 (fun h => q52) fun h => clip R (q4 q46))) (Tropic.fork q55 4 (Tropic.fork q55 3 (fun h =>
                                                           q13 - clip R (q4 q46)) fun h => q13) (Tropic.fork q55 5 (fun h => q51) fun h => q50)) }) false q52 true (Tropic.Pack.spot (Nat.pow 19 1)) (@Tropic.spot_intro q55 _ 1 q52 19 rfl rfl)
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 2)))
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 5)) 2)
                                                           (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 3)) 1)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6))
                                                           (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) 2))
                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Lin.plus _ _ _ _ _ q78 _ q84) 1
                                                           (@Tropic.checked q55 _ _ 19 rfl rfl) (Tropic.Step.cmp_z q55 (Scale.v G) q52 q56 q49) :) :); have q87 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q86)
                                                           (Tropic.Step.cmp_z q55 (Scale.v G) q52 q56 q49) :); have q88 := (Tropic.Mag.weak _ _ _ _ _ _ q83 _ _ q72 (@clip_mod G p R (q4 q46)) q87 (Tropic.Mag.rootMark q55 (Scale.v G)) :);
                                                           have q89 := (Tropic.Mag.plus _ _ _ _ q88 _ (@Tropic.Mag.weak q55 _ _ q60 q52 _ (@Tropic.spot_intro q55 _ 1 q52 19 rfl rfl) _ _ q83 (Classical.byContradiction q86)
                                                           (Tropic.Step.cmp_z q55 (Scale.v G) q52 q56 q49) (Tropic.Mag.twoMark q55 (Scale.v G))) :); have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _ q72 _ _ q90 q49 q58 _ q89 q91 :);
                                                           (Tropic.Mag.finish _ _ q92 :) :); (Classical.byContradiction q93 :) :); have q95 := (@Plot.app _ _ _ _ _ _ _ _ q45 q94 (@plot_proof q2 _ q94) :);
                                                           have q114 : (∀ (q96 : NSA.Obj.El q2.obj) (q97 : Probe), Plot fun (i : NSA.Obj.El q97.obj) (x : NSA.Obj.El q10) => (head R (q4 q96)).run x + (q13 - clip R (q4 q96)) / OfNat.ofNat
                                                             (nat_lit 2)) := (fun (q96 : NSA.Obj.El q2.obj) => let q103 := ((q13 - clip R (q4 q96)) / 2 :); (fun (q97 : Probe) => have q111 := (fun (q98 : Probe) (q99 : NSA.Obj.El
                                                           (Arr q98.obj q97.obj)) (q100 : NSA.Obj.El q98.obj → NSA.Obj.El q10) (q101 : Plot q100) => have q105 := (fun (q102 : NSA.Obj.El q98.obj) => @instAddHy._proof_1 ℝ Real.instAdd
                                                           ((head R (q4 q96)).run (q100 q102)) q103 :); have q106 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q98 :); have q107 := (@legal_auto _ _ _
                                                           (@Curve.instAllLegal G) (head R (q4 q96)) q98 :); have q108 := (Plot.app (Plot.app (@Curve.legal_run G q98) q107) q101 :); have q109 := (@legal_auto _ _ _
                                                           (NSA.instAllLegalEl q10) q103 q98 :); have q110 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q106 q108) q109 :);
                                                           (@Transfer.Prog.plot_read _ _ _ _ _ _ q105 q110 :) :); (@plot_fun q97 (fun i => NSA.Obj.El q10) (fun i x => NSA.Obj.El q10) q6 q6 (fun i => instLawElInternalSpaceDyn q10)
                                                           (fun i x => instLawElInternalSpaceDyn q10) (fun i x => (head R (q4 q96)).run x + q103) q111 :) :) :); (@Plot.app _ _ _ _ _ _ _ _ q95 q114 (@plot_proof q2 _ q114) :) :);
                                                           (@plot_fun q1 (fun i => NSA.Obj.El (fixed ℤ)) (fun i x => Curve G) q6 (Space.hom q6 q6) (fun i => instLawElInternalSpaceDyn (fixed ℤ)) (fun i x => Curve.instLawHomInternalSpaceDyn)
                                                              (fun i j => { run := fun x => (head R j).run x + (q13 - clip R j) / 2, mono := q123 j, mod := fun x m => q163 j x m, legal := q181 j }) q116 :))

set_option maxHeartbeats 4000000 in
/-- Two-state spin ±1/2. -/
def spin (G : Scale) (j : ℤˢ) : Curve G where
  run x := if (j : ℝˢ) ≤ x then 1/2 else -(1/2)
  mono := by intro x y h; dsimp; split_ifs <;> (first
                                                | (set_option backward.isDefEq.respectTransparency false in
                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                   let q3 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                                                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                   let q6 := Tropic.Op.sub q5 q3 q3
                                                   have q7 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => q6) fun h => q3 }) 0 q6 5 rfl rfl
                                                   have q8 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => q6) fun h => q3 }) 1 q3 5 rfl rfl
                                                   have q9 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q8 (Tropic.Op.subRow q5 q3 q3)
                                                   have q10 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzNeg _ _ _ q9)
                                                   have q15 := fun (q1 : ¬q3 ≤ q3) => have q13 := (fun (q11 : Tropic.Good q5 true true q6) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q3 q3) q11) :);
                                                     (Tropic.Lin.finish q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => q6) fun h => q3 }) true q6 true (Tropic.Pack.spot (Nat.pow 5 0)) (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl)
                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.spot (Nat.pow 5 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) q10 0
                                                        (@Tropic.checked q5 _ _ 5 rfl rfl) q13 :)
                                                   exact Classical.byContradiction q15)
                                                | (set_option backward.isDefEq.respectTransparency false in
                                                   rename_i qi1 qi2
                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                   let q5 := Tropic.Op.sub q4 x y
                                                   let q6 := Tropic.Op.sub q4 (hintCast j) x
                                                   let q7 := Tropic.Op.sub q4 (hintCast j) y
                                                   let q8 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => y) fun h => x)) (Tropic.fork q4 3 (fun h => q6)
                                                     (Tropic.fork q4 4 (fun h => hintCast j) fun h => q7)) }
                                                   have q9 := Tropic.spot_intro q4 q8 4 (hintCast j) 13 rfl rfl
                                                   have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 3 q6 13 rfl rfl) _ _ (Tropic.spot_intro q4 q8 2 x 13 rfl rfl) _ _ q9 (Tropic.Op.subRow q4 (hintCast j) x)
                                                   have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 5 q7 13 rfl rfl) _ _ (Tropic.spot_intro q4 q8 1 y 13 rfl rfl) _ _ q9 (Tropic.Op.subRow q4 (hintCast j) y)
                                                   have q12 := Tropic.Lin.rzPlus _ _ _ q10 _ (Tropic.Lin.rzNeg _ _ _ q11)
                                                   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 0 q5 13 rfl rfl) _ _ (Tropic.spot_intro q4 q8 1 y 13 rfl rfl) _ _ (Tropic.spot_intro q4 q8 2 x 13 rfl rfl)
                                                     (Tropic.Op.subRow q4 x y)
                                                   have q14 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q13 _ q12)
                                                   have q15 := @Iff.mp _ (Tropic.Good q4 true true q5) (Tropic.Op.leSub q4 x y) h
                                                   have q16 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q4 q8 0 q5 13 rfl rfl) q15
                                                   have q17 := @Iff.mp _ (Tropic.Good q4 true true q6) (Tropic.Op.leSub q4 (hintCast j) x) qi1
                                                   have q18 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q4 q8 3 q6 13 rfl rfl) q17
                                                   have q19 := Tropic.Lin.plus q4 q8 true q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) q18
                                                   have q22 := fun (q20 : Tropic.Good q4 true true q7) => Iff.mp (Iff.refl (¬hintCast j ≤ y)) qi2 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ y) q20)
                                                   have q23 := Tropic.Lin.finish q4 q8 true q7 true (Tropic.Pack.spot (Nat.pow 13 5)) (@Tropic.spot_intro _ _ 5 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Lin.plus _ _ _ _ _ q14 _ q19) 0 (@Tropic.checked q4 q8 _ 13 rfl rfl) q22
                                                   have q24 := fun (q1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (1 / 2) (-(1 / 2)))) => q23
                                                   exact Classical.byContradiction q24)
                                                | (set_option backward.isDefEq.respectTransparency false in
                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                   let q3 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                                                   let q4 := -q3
                                                   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                   let q7 := Tropic.Step.zero q6
                                                   let q8 := Tropic.Op.sub q6 q4 q3
                                                   let q9 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q4) fun h => q3) (Tropic.fork q6 2 (fun h => q7) fun h => q8) }
                                                   have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q9 0 q4 11 rfl rfl) _ _ (Tropic.spot_intro q6 q9 1 q3 11 rfl rfl) _ _ (Tropic.spot_intro q6 q9 2 q7 11 rfl rfl)
                                                     (Tropic.Op.negRow q6 q3)
                                                   have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q9 3 q8 11 rfl rfl) _ _ (Tropic.spot_intro q6 q9 1 q3 11 rfl rfl) _ _ (Tropic.spot_intro q6 q9 0 q4 11 rfl rfl)
                                                     (Tropic.Op.subRow q6 q4 q3)
                                                   have q12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q10) _ (Tropic.Lin.rzNeg _ _ _ q11)
                                                   have q13 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q7)
                                                   have q14 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q6 q9 2 q7 11 rfl rfl) q13
                                                   have q21 := Tropic.Op.scaleMul _ _ _ q3 _ _ (Tropic.Op.divRow q6 (Tropic.Step.one q6) 2) (Tropic.Op.oneRow q6)
                                                   have q22 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
                                                   have q23 := Tropic.Op.scalePos q6 q3 1 0 (Tropic.Op.chain _ q3 _ 1 1 _ _ q21 q22)
                                                   have q24 := Tropic.checked q6 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                                     (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
                                                     (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.spot
                                                     (Nat.pow 11 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) 2))) 11 rfl rfl
                                                   have q26 := fun (q1 : ¬q4 ≤ q3) => have q17 := (fun (q15 : ¬Tropic.Good q6 true false q8) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q4 q3) (@Tropic.Step.sign_cover q6 q8 q15)) :);
                                                     have q18 := (Tropic.Lin.ofGood q6 q9 true q3 false q8 (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q6 q9 3 q8 11 rfl rfl) (Classical.byContradiction q17) :);
                                                     have q19 := (Tropic.Lin.plus q6 q9 true q3 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q14 (Tropic.Pack.spot (Nat.pow 11 3)) q18 :); have q20 := (Tropic.Lin.plus _ _ _ _ _
                                                     (Tropic.Lin.ofZero _ _ true q3 _ q12) _ q19 :); (Tropic.Lin.finish q6 q9 true q3 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q6 q9 1 q3 11 rfl rfl) (Tropic.Pack.plus
                                                                                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot
                                                                                                        (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                        (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))))
                                                                                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.spot (Nat.pow 11 3)))) q20 1 q24 q23 :)
                                                   exact Classical.byContradiction q26)
                                                | (set_option backward.isDefEq.respectTransparency false in
                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                   let q3 : (NSA.Obj.El (fixed ℝ)) := -(1 / 2)
                                                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                   let q6 := Tropic.Op.sub q5 q3 q3
                                                   have q7 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => q6) fun h => q3 }) 0 q6 5 rfl rfl
                                                   have q8 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => q6) fun h => q3 }) 1 q3 5 rfl rfl
                                                   have q9 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q8 (Tropic.Op.subRow q5 q3 q3)
                                                   have q10 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzNeg _ _ _ q9)
                                                   have q15 := fun (q1 : ¬q3 ≤ q3) => have q13 := (fun (q11 : Tropic.Good q5 true true q6) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q3 q3) q11) :);
                                                     (Tropic.Lin.finish q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => q6) fun h => q3 }) true q6 true (Tropic.Pack.spot (Nat.pow 5 0)) (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl)
                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.spot (Nat.pow 5 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) q10 0
                                                        (@Tropic.checked q5 _ _ 5 rfl rfl) q13 :)
                                                   exact Classical.byContradiction q15))
  mod := by intros; split_ifs <;> (first
                                   | (set_option backward.isDefEq.respectTransparency false in
                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      let q3 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                                      have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                      let q7 := Tropic.Step.one q6
                                      have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                      have q11 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
                                      have q12 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Op.inv q6 2) }) 2 (Tropic.Op.inv q6 2) 11 rfl rfl
                                      have q13 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Op.inv q6 2) }) 0 q7 11 rfl rfl
                                      have q14 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q12 _ _ q13 _ _ q11)
                                      have q15 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q6 _ q3 _ (@Tropic.spot_intro q6 _ 1 q3 11 rfl rfl) _ _ q12 1 1 (@Tropic.Op.scaleMul q6 q7 _ q3 1 1 (@Tropic.Op.divRow q6 q7 _)
                                        (@Tropic.Op.oneRow q6)))
                                      have q16 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.rzTimes _ _ _ q15 2)
                                      have q18 := Tropic.Op.scaleMul _ _ _ q3 _ _ (Tropic.Op.divRow q6 q7 2) (Tropic.Op.oneRow q6)
                                      have q19 := Tropic.Op.scalePos q6 q3 1 0 (Tropic.Op.chain _ q3 _ 1 1 _ _ q18 q11)
                                      have q21 := fun (q10 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q3 q7) => have q17 := (Tropic.Lin.plus q6 ({ base := 11, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h =>
                                        Tropic.Op.inv q6 2) }) true q3 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                        (Nat.pow 11 0)) 1)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                        (Nat.pow 11 2)) 1)))) 2)) (Tropic.Lin.ofZero _ _ true q3 _ q16) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q13 q10) :);
                                        (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q6 _ 1 q3 11 rfl rfl) _ q17 1 (@Tropic.checked q6 _ _ 11 rfl rfl) q19 :)
                                      have q22 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Op.inv q6 2) }) 1 q3 11 rfl rfl
                                      have q24 := Tropic.checked q6 ({ base := 11, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Op.inv q6 2) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
                                      have q26 := fun (q1 : ¬Scale.Mod G q3) => have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ q13 (Classical.byContradiction q21) (Tropic.Step.cmp_z q6 (Scale.v G) q3 q7 q1) (Tropic.Mag.twoMark q6
                                        (Scale.v G)) :); have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q22 q1 q9 _ q23 q24 :); (Tropic.Mag.finish _ _ q25 :)
                                      exact Classical.byContradiction q26)
                                   | (set_option backward.isDefEq.respectTransparency false in
                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      let q3 : (NSA.Obj.El (fixed ℝ)) := -(1 / 2)
                                      have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                      let q7 := Tropic.Step.one q6
                                      have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                      have q11 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q6 q7 2) (Tropic.Op.oneRow q6)
                                      let q12 := Tropic.Step.zero q6
                                      let q13 : (Tropic.Basis q6) := { base := 19, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Op.inv q6 2) (Tropic.fork q6 3 (fun h => 1 / 2)
                                        fun h => q12)) }
                                      have q14 := Tropic.spot_intro q6 q13 2 (Tropic.Op.inv q6 2) 19 rfl rfl
                                      have q15 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q13 3 (1 / 2) 19 rfl rfl) _ _ q14 _ _ q11
                                      have q16 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 q3 _ (@Tropic.spot_intro q6 q13 1 q3 19 rfl rfl) _ _ (Tropic.spot_intro q6 q13 3 (1 / 2) 19 rfl rfl) q12 _
                                        (@Tropic.spot_intro q6 q13 4 q12 19 rfl rfl) (@Tropic.Op.negRow q6 _))) 2
                                      have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q15 2) _ q16
                                      have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q6 _ _ _ (@Tropic.spot_intro q6 _ 2 _ 19 rfl rfl) q7 _ (@Tropic.spot_intro q6 _ 0 q7 19 rfl rfl) 2 1 (@Tropic.Op.scaleInv q6 _ 0 1
                                        (@Tropic.Op.castRow q6 2))) _ q17
                                      have q19 := Tropic.Lin.ofGood _ _ false q3 true _ _ (Tropic.spot_intro q6 q13 4 q12 19 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q12)
                                      have q20 := Tropic.Lin.times q6 q13 false q3 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q19 2
                                      have q27 := Tropic.checked q6 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) 19 rfl rfl
                                      have q29 := fun (q1 : ¬Scale.Mod G q3) => have q25 := (fun (q10 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q3 q7) => have q21 := (Tropic.Lin.ofSmall q6 q13 false q3 false q7 (Tropic.Pack.spot (Nat.pow 19 0))
                                        (Tropic.spot_intro q6 q13 0 q7 19 rfl rfl) q10 :); have q22 := (Tropic.Lin.plus q6 q13 false q3 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) 2) q20 (Tropic.Pack.spot
                                        (Nat.pow 19 0)) q21 :); have q23 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q3 _ q18) _ q22 :); (Tropic.Lin.finish q6 q13 false q3 true (Tropic.Pack.spot (Nat.pow 19 1))
                                        (@Tropic.spot_intro q6 _ 1 q3 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 2) (Tropic.Pack.swap (Tropic.Pack.times
                                        (Tropic.Pack.spot (Nat.pow 19 0)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                        (Tropic.Pack.spot (Nat.pow 19 2)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.spot (Nat.pow 19 3)))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) 2) (Tropic.Pack.spot (Nat.pow 19 0)))) q23 1
                                        (@Tropic.checked q6 q13 _ 19 rfl rfl) (Tropic.Step.cmp_z q6 (Scale.v G) q3 q7 q1) :) :); have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 1 q3 19 rfl rfl) _ _
                                        (Tropic.spot_intro q6 q13 0 q7 19 rfl rfl) (Classical.byContradiction q25) (Tropic.Step.cmp_z q6 (Scale.v G) q3 q7 q1) (Tropic.Mag.twoMark q6 (Scale.v G)) :);
                                        have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q6 q13 1 q3 19 rfl rfl) q1 q9 _ q26 q27 :); (Tropic.Mag.finish _ _ q28 :)
                                      exact Classical.byContradiction q29))
  legal := by exact fun I => plot_fun fun J r x a => plot_ite (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto
                (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty ↑j) J) a)) (legal_auto (1 / 2) J) (legal_auto (-(1 / 2)) J)
theorem legal_spin : Legal (spin G) := by unfold spin; (set_option backward.isDefEq.respectTransparency false in
                                                        let q6 := internalSpace Dyn
                                                        let q10 := fixed ℝ
                                                        let q20 : (NSA.Obj.El q10) := 1 / 2
                                                        let q22 := -q20
                                                        have q33 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                        let q34 : (NSA.Obj.El q10) := 1 / 2
                                                        let q35 := -q34
                                                        have q42 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                        let q43 : Tropic.Kit := { K := NSA.Obj.El q10, field := instFieldHy, order := instLinearOrderHy, strict := q42 }
                                                        let q44 := Tropic.Op.sub q43 q34 q34
                                                        have q45 := Tropic.spot_intro q43 ({ base := 5, env := Tropic.fork q43 0 (fun h => q44) fun h => q34 }) 0 q44 5 rfl rfl
                                                        have q46 := Tropic.spot_intro q43 ({ base := 5, env := Tropic.fork q43 0 (fun h => q44) fun h => q34 }) 1 q34 5 rfl rfl
                                                        have q47 := Tropic.Lin.radd _ _ _ _ q45 _ _ q46 _ _ q46 (Tropic.Op.subRow q43 q34 q34)
                                                        have q48 := Tropic.Lin.ofZero _ _ true q44 _ (Tropic.Lin.rzNeg _ _ _ q47)
                                                        have q53 := fun (q41 : ¬q34 ≤ q34) => have q51 := (fun (q49 : Tropic.Good q43 true true q44) => q41 (@Iff.mpr _ _ (@Tropic.Op.leSub q43 q34 q34) q49) :);
                                                          (Tropic.Lin.finish q43 ({ base := 5, env := Tropic.fork q43 0 (fun h => q44) fun h => q34 }) true q44 true (Tropic.Pack.spot (Nat.pow 5 0)) (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl)
                                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.spot (Nat.pow 5 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 5 1))))) q48 0 (@Tropic.checked q43 _ _ 5 rfl rfl) q51 :)
                                                        have q86 := Tropic.spot_intro q43 ({ base := 11, env := Tropic.fork q43 1 (Tropic.fork q43 0 (fun h => q35) fun h => q34) (Tropic.fork q43 2 (fun h => Tropic.Step.zero q43) fun h =>
                                                          Tropic.Op.sub q43 q35 q34) }) 0 q35 11 rfl rfl
                                                        have q87 := Tropic.spot_intro q43 ({ base := 11, env := Tropic.fork q43 1 (Tropic.fork q43 0 (fun h => q35) fun h => q34) (Tropic.fork q43 2 (fun h => Tropic.Step.zero q43) fun h =>
                                                          Tropic.Op.sub q43 q35 q34) }) 1 q34 11 rfl rfl
                                                        have q88 := Tropic.spot_intro q43 ({ base := 11, env := Tropic.fork q43 1 (Tropic.fork q43 0 (fun h => q35) fun h => q34) (Tropic.fork q43 2 (fun h => Tropic.Step.zero q43) fun h =>
                                                          Tropic.Op.sub q43 q35 q34) }) 2 (Tropic.Step.zero q43) 11 rfl rfl
                                                        have q89 := Tropic.Lin.radd _ _ _ _ q86 _ _ q87 _ _ q88 (Tropic.Op.negRow q43 q34)
                                                        have q90 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q43 _ _ _ (@Tropic.spot_intro q43 _ 3 _ 11 rfl rfl) q34 _ q87 q35 _ q86 (@Tropic.Op.subRow q43 q35 q34))
                                                        have q91 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q89) _ q90
                                                        have q95 := Tropic.spot_intro q43 ({ base := 11, env := Tropic.fork q43 1 (Tropic.fork q43 0 (fun h => q35) fun h => q34) (Tropic.fork q43 2 (fun h => Tropic.Step.zero q43) fun h =>
                                                          Tropic.Op.sub q43 q35 q34) }) 3 (Tropic.Op.sub q43 q35 q34) 11 rfl rfl
                                                        have q97 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El q10) (Tropic.Step.zero q43))
                                                        let q100 := Tropic.Step.one q43
                                                        have q101 := Tropic.Op.scaleMul _ _ _ q34 _ _ (Tropic.Op.divRow q43 q100 2) (Tropic.Op.oneRow q43)
                                                        have q102 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q43 2)
                                                        have q103 := Tropic.Op.scalePos q43 q34 1 0 (Tropic.Op.chain _ q34 _ 1 1 _ _ q101 q102)
                                                        have q105 := fun (q85 : ¬q35 ≤ q34) => have q94 := (fun (q92 : ¬Tropic.Good q43 true false (Tropic.Op.sub q43 q35 q34)) => q85 (@Iff.mpr _ _ (@Tropic.Op.leSub q43 q35 q34)
                                                          (@Tropic.Step.sign_cover q43 _ q92)) :); have q96 := (Tropic.Lin.ofGood _ _ _ q34 _ _ _ q95 (Classical.byContradiction q94) :); have q98 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofGood _ _ _ q34 _ _ _ q88 q97) (Tropic.Pack.spot (Nat.pow 11 3)) q96 :); have q99 := (Tropic.Lin.plus _ _ _ _ _
                                                          (Tropic.Lin.ofZero _ _ true q34 _ q91) _ q98 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q43 _ 1 q34 11 rfl rfl) _ q99 1 (@Tropic.checked q43 _ _ 11 rfl rfl) q103 :)
                                                        let q111 := Tropic.Op.sub q43 q35 q35
                                                        have q112 := Tropic.spot_intro q43 ({ base := 5, env := Tropic.fork q43 0 (fun h => q111) fun h => q35 }) 0 q111 5 rfl rfl
                                                        have q113 := Tropic.spot_intro q43 ({ base := 5, env := Tropic.fork q43 0 (fun h => q111) fun h => q35 }) 1 q35 5 rfl rfl
                                                        have q114 := Tropic.Lin.radd _ _ _ _ q112 _ _ q113 _ _ q113 (Tropic.Op.subRow q43 q35 q35)
                                                        have q115 := Tropic.Lin.ofZero _ _ true q111 _ (Tropic.Lin.rzNeg _ _ _ q114)
                                                        have q120 := fun (q110 : ¬q35 ≤ q35) => have q118 := (fun (q116 : Tropic.Good q43 true true q111) => q110 (@Iff.mpr _ _ (@Tropic.Op.leSub q43 q35 q35) q116) :);
                                                          (Tropic.Lin.finish q43 ({ base := 5, env := Tropic.fork q43 0 (fun h => q111) fun h => q35 }) true q111 true (Tropic.Pack.spot (Nat.pow 5 0)) (@Tropic.spot_intro q43 _ 0 _ 5 rfl rfl)
                                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.spot (Nat.pow 5 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 5 1))))) q115 0 (@Tropic.checked q43 _ _ 5 rfl rfl) q118 :)
                                                        have q135 := fun (q133 : Tropic.Good q43 false false q100) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q133)
                                                        let q137 := Tropic.Step.two q43
                                                        have q138 := Tropic.spot_intro q43 ({ base := 11, env := Tropic.fork q43 0 (fun h => q100) (Tropic.fork q43 1 (fun h => q34) fun h => Tropic.Op.inv q43 2) }) 1 q34 11 rfl rfl
                                                        have q139 := Tropic.spot_intro q43 ({ base := 11, env := Tropic.fork q43 0 (fun h => q100) (Tropic.fork q43 1 (fun h => q34) fun h => Tropic.Op.inv q43 2) }) 2
                                                          (Tropic.Op.inv q43 2) 11 rfl rfl
                                                        have q140 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q138 _ _ q139 _ _ q101)
                                                        have q141 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q43 _ _ (@Tropic.Lin.rscale q43 _ _ _ (@Tropic.spot_intro q43 _ 2 _ 11 rfl rfl) q100 _
                                                          (@Tropic.spot_intro q43 _ 0 q100 11 rfl rfl) 2 1 q102)) _ (Tropic.Lin.rzTimes _ _ _ q140 2)
                                                        have q142 := Tropic.spot_intro q43 ({ base := 11, env := Tropic.fork q43 0 (fun h => q100) (Tropic.fork q43 1 (fun h => q34) fun h => Tropic.Op.inv q43 2) }) 0 q100 11 rfl rfl
                                                        have q145 := fun (q136 : ¬Tropic.Cmp q43 q137 q34 q100) => have q143 := (Tropic.Lin.plus q43 ({ base := 11, env := Tropic.fork q43 0 (fun h => q100) (Tropic.fork q43 1 (fun h => q34)
                                                          fun h => Tropic.Op.inv q43 2) }) true q34 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 2) (Tropic.Pack.swap
                                                          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 1)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 1)
                                                          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 1)))) 2)) (Tropic.Lin.ofZero _ _ true q34 _ q141) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))
                                                          (Tropic.Lin.ofSmall _ _ true _ true _ _ q142 q136) :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q43 _ 1 q34 11 rfl rfl) _ q143 1
                                                                                                                    (@Tropic.checked q43 _ _ 11 rfl rfl) q103 :)
                                                        have q148 := fun (q132 : ¬Scale.Mod G q34) => have q146 := (Tropic.Mag.weak _ _ _ _ _ _ q138 _ _ q142 (Classical.byContradiction q145) (Tropic.Step.cmp_z q43 (Scale.v G) q34 q100 q132)
                                                          (Tropic.Mag.twoMark q43 (Scale.v G)) :); have q147 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q43 _ 0 q100 11 rfl rfl) _ _
                                                          (@Tropic.spot_intro q43 _ 1 q34 11 rfl rfl) q132 q135 _ q146 (@Tropic.checked q43 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q147 :)
                                                        have q155 := Tropic.spot_intro q43 ({ base := 19, env := Tropic.fork q43 1 (Tropic.fork q43 0 (fun h => q100) fun h => q35) (Tropic.fork q43 2 (fun h => Tropic.Op.inv q43 2)
                                                          (Tropic.fork q43 3 (fun h => q34) fun h => Tropic.Step.zero q43)) }) 1 q35 19 rfl rfl
                                                        have q156 := Tropic.spot_intro q43 ({ base := 19, env := Tropic.fork q43 1 (Tropic.fork q43 0 (fun h => q100) fun h => q35) (Tropic.fork q43 2 (fun h => Tropic.Op.inv q43 2)
                                                          (Tropic.fork q43 3 (fun h => q34) fun h => Tropic.Step.zero q43)) }) 3 q34 19 rfl rfl
                                                        have q157 := Tropic.spot_intro q43 ({ base := 19, env := Tropic.fork q43 1 (Tropic.fork q43 0 (fun h => q100) fun h => q35) (Tropic.fork q43 2 (fun h => Tropic.Op.inv q43 2)
                                                          (Tropic.fork q43 3 (fun h => q34) fun h => Tropic.Step.zero q43)) }) 4 (Tropic.Step.zero q43) 19 rfl rfl
                                                        have q158 := Tropic.Lin.radd _ _ _ _ q155 _ _ q156 _ _ q157 (Tropic.Op.negRow q43 q34)
                                                        have q159 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q158) 2
                                                        have q160 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q43 _ _ (@Tropic.Lin.rscale q43 _ q34 _ (@Tropic.spot_intro q43 _ 3 q34 19 rfl rfl) _ _
                                                          (@Tropic.spot_intro q43 _ 2 _ 19 rfl rfl) 1 1 q101) 2) _ q159
                                                        have q161 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q43 _ _ _ (@Tropic.spot_intro q43 _ 2 _ 19 rfl rfl) q100 _ (@Tropic.spot_intro q43 _ 0 q100 19 rfl rfl) 2 1 q102) _ q160
                                                        have q162 := Tropic.Lin.ofGood _ _ false q35 true _ _ q157 rfl
                                                        have q163 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q162 2
                                                        have q164 := Tropic.spot_intro q43 ({ base := 19, env := Tropic.fork q43 1 (Tropic.fork q43 0 (fun h => q100) fun h => q35) (Tropic.fork q43 2 (fun h => Tropic.Op.inv q43 2)
                                                          (Tropic.fork q43 3 (fun h => q34) fun h => Tropic.Step.zero q43)) }) 0 q100 19 rfl rfl
                                                        have q172 := fun (q153 : ¬Scale.Mod G q35) => have q169 := (fun (q154 : ¬Tropic.Cmp q43 q137 q35 q100) => have q165 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q164 q154 :);
                                                          have q166 := (Tropic.Lin.plus _ _ _ _ _ q163 (Tropic.Pack.spot (Nat.pow 19 0)) q165 :); have q167 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q35 _ q161) _ q166 :);
                                                          (Tropic.Lin.finish q43 ({ base := 19, env := Tropic.fork q43 1 (Tropic.fork q43 0 (fun h => q100) fun h => q35) (Tropic.fork q43 2 (fun h => Tropic.Op.inv q43 2) (Tropic.fork q43 3
                                                          (fun h => q34) fun h => Tropic.Step.zero q43)) }) false q35 true (Tropic.Pack.spot (Nat.pow 19 1)) (@Tropic.spot_intro q43 _ 1 q35 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 1))) (Tropic.Pack.plus
                                                          (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 1))) 2)
                                                          (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 19 4))))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) 2) (Tropic.Pack.spot (Nat.pow 19 0)))) q167 1
                                                          (@Tropic.checked q43 _ _ 19 rfl rfl) (Tropic.Step.cmp_z q43 (Scale.v G) q35 q100 q153) :) :); have q170 := (Tropic.Mag.weak _ _ _ _ _ _ q155 _ _ q164 (Classical.byContradiction q169)
                                                          (Tropic.Step.cmp_z q43 (Scale.v G) q35 q100 q153) (Tropic.Mag.twoMark q43 (Scale.v G)) :); have q171 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                          (@Tropic.spot_intro q43 _ 0 q100 19 rfl rfl) _ _ (@Tropic.spot_intro q43 _ 1 q35 19 rfl rfl) q153 q135 _ q170 (@Tropic.checked q43 _ _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q171 :)
                                                        have q184 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℝ)))
                                                        have q207 := fun (q196 : NSA.Obj.El (fixed ℤ)) ⦃q197 : NSA.Obj.El q10⦄ (q198 : Scale.Mod G q197) => have q202 := (fun (q199 : hintCast q196 ≤ q197) => have q200 := (@if_pos _
                                                          (LinearOrder.toDecidableLE (hintCast q196) q197) q199 (NSA.Obj.El q10) q34 q35 :); (Eq.mpr (id (@congrArg _ Prop _ _ (Scale.Mod G) q200)) (Classical.byContradiction q148) :) :);
                                                          have q206 := (fun (q203 : ¬hintCast q196 ≤ q197) => have q204 := (@if_neg _ (LinearOrder.toDecidableLE (hintCast q196) q197) q203 (NSA.Obj.El q10) q34 q35 :); (Eq.mpr (id
                                                          (@congrArg _ Prop _ _ (Scale.Mod G) q204)) (Classical.byContradiction q172) :) :); (dite _ q202 q206 :)
                                                        exact fun (q1 : Probe) => have q195 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El (fixed ℤ)) (q5 : Plot q4) => have q25 := (fun
                                                          (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → NSA.Obj.El q10) (q11 : Plot q9) => have q12 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
                                                          (Option Unit))) Transfer.Prog.empty q7 :); have q15 := (fun (q13 : NSA.Obj.El q7.obj) => @hintCast._proof_1 ℝ Real.instIntCast (q4 (ieval q8 q13)) :); have q16 := (Plot.app
                                                          (@legal_ieval_const q7.obj q2.obj q8 q7) (plot_id q7) :); have q17 := (Transfer.Prog.plot_push _ (fun ρ => ℤ) q12 (Plot.app (Plot.asLegal q5 q7) q16) :);
                                                          have q18 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => hintCast (q4 (ieval q8 i))) q12 (@Transfer.Prog.plot_read _ _ _ _ _ _ q15 q17) :);
                                                          have q19 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q18 q11) :); have q21 := (@legal_auto _ _ _
                                                          (NSA.instAllLegalEl q10) q20 q7 :); have q23 := (@legal_auto _ _ _ (NSA.instAllLegalEl q10) q22 q7 :); (@plot_ite _ _ _ _ _ (fun i => LinearOrder.toDecidableLE (hintCast (q4
                                                          (ieval q8 i))) (q9 i)) _ _ q19 q21 q23 :) :); have q26 := (@plot_fun q2 (fun i => NSA.Obj.El q10) (fun i x => NSA.Obj.El q10) q6 q6 (fun i => instLawElInternalSpaceDyn q10)
                                                          (fun i x => instLawElInternalSpaceDyn q10) (fun i x => if hintCast (q4 i) ≤ x then q20 else q22) q25 :);
                                                          have q125 : (∀ (q27 : NSA.Obj.El q2.obj) ⦃q28 q29 : NSA.Obj.El q10⦄, q28 ≤ q29 → (if hintCast (q4 q27) ≤ q28 then q34 else q35) ≤ if hintCast
                                                            (q4 q27) ≤ q29 then q34 else q35) := (fun (q27 : NSA.Obj.El q2.obj) => let q32 : (Hy ℝ) := hintCast (q4 q27);
                                                          have q124 : (∀ ⦃q28 q29 : NSA.Obj.El q10⦄, q28 ≤ q29 → (if q32 ≤ q28 then q34 else q35) ≤ if q32 ≤ q29 then q34 else q35) := (fun ⦃q28 : NSA.Obj.El q10⦄ ⦃q29 : NSA.Obj.El q10⦄ (q30 : q28 ≤ q29) =>
                                                          have q55 := (fun (q39 : q32 ≤ q29) => have q40 := (@if_pos _ (LinearOrder.toDecidableLE q32 q29) q39 (NSA.Obj.El q10) q34 q35 :); (Eq.mpr (id (@congrArg _ Prop _ _ (LE.le q34) q40))
                                                          (Classical.byContradiction q53) :) :); let q59 := (Tropic.Op.sub q43 q32 q29 :); have q60 := (Tropic.spot_intro q43
                                                          ({ base := 13, env := Tropic.fork q43 2 (Tropic.fork q43 0 (fun h => Tropic.Op.sub q43 q28 q29) (Tropic.fork q43 1 (fun h => q29) fun h => q28)) (Tropic.fork q43 3 (fun h =>
                                                          Tropic.Op.sub q43 q32 q28) (Tropic.fork q43 4 (fun h => q32) fun h => q59)) }) 3 (Tropic.Op.sub q43 q32 q28) 13 rfl rfl :); have q61 := (Tropic.spot_intro q43
                                                          ({ base := 13, env := Tropic.fork q43 2 (Tropic.fork q43 0 (fun h => Tropic.Op.sub q43 q28 q29) (Tropic.fork q43 1 (fun h => q29) fun h => q28)) (Tropic.fork q43 3 (fun h =>
                                                          Tropic.Op.sub q43 q32 q28) (Tropic.fork q43 4 (fun h => q32) fun h => q59)) }) 2 q28 13 rfl rfl :); have q62 := (Tropic.spot_intro q43
                                                          ({ base := 13, env := Tropic.fork q43 2 (Tropic.fork q43 0 (fun h => Tropic.Op.sub q43 q28 q29) (Tropic.fork q43 1 (fun h => q29) fun h => q28)) (Tropic.fork q43 3 (fun h =>
                                                          Tropic.Op.sub q43 q32 q28) (Tropic.fork q43 4 (fun h => q32) fun h => q59)) }) 4 q32 13 rfl rfl :); have q63 := (Tropic.Lin.radd _ _ _ _ q60 _ _ q61 _ _ q62
                                                          (Tropic.Op.subRow q43 q32 q28) :); have q64 := (Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q43 _ q59 _ (@Tropic.spot_intro q43 _ 5 q59 13 rfl rfl) q29 _
                                                          (@Tropic.spot_intro q43 _ 1 q29 13 rfl rfl) q32 _ q62 (@Tropic.Op.subRow q43 q32 q29)) :); have q65 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q43 _ _ _
                                                          (@Tropic.spot_intro q43 _ 0 _ 13 rfl rfl) q29 _ (@Tropic.spot_intro q43 _ 1 q29 13 rfl rfl) q28 _ (@Tropic.spot_intro q43 _ 2 q28 13 rfl rfl) (@Tropic.Op.subRow q43 q28 q29)) _
                                                          (Tropic.Lin.rzPlus _ _ _ q63 _ q64) :); have q66 := (Tropic.spot_intro q43
                                                          ({ base := 13, env := Tropic.fork q43 2 (Tropic.fork q43 0 (fun h => Tropic.Op.sub q43 q28 q29) (Tropic.fork q43 1 (fun h => q29) fun h => q28)) (Tropic.fork q43 3 (fun h =>
                                                          Tropic.Op.sub q43 q32 q28) (Tropic.fork q43 4 (fun h => q32) fun h => q59)) }) 0 (Tropic.Op.sub q43 q28 q29) 13 rfl rfl :); have q67 := (@Iff.mp _ (Tropic.Good q43 true true
                                                          (Tropic.Op.sub q43 q28 q29)) (Tropic.Op.leSub q43 q28 q29) q30 :); have q78 := (fun (q31 : q32 ≤ q28) => have q36 := (@if_pos _ (LinearOrder.toDecidableLE q32 q28) q31
                                                          (NSA.Obj.El q10) q34 q35 :); have q37 := (@congrArg _ (NSA.Obj.El q10 → Prop) _ _ LE.le q36 :); have q38 := (id (congrFun' q37 (if q32 ≤ q29 then q34 else q35)) :);
                                                          have q68 := (@Iff.mp _ (Tropic.Good q43 true true (Tropic.Op.sub q43 q32 q28)) (Tropic.Op.leSub q43 q32 q28) q31 :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Lin.ofGood _ _ _ q59 _ _ _ q66 q67) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Lin.ofGood _ _ _ q59 _ _ _ q60 q68) :);
                                                          have q70 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q59 _ q65) _ q69 :); have q77 := (fun (q56 : ¬q32 ≤ q29) => have q57 := (@if_neg _
                                                          (LinearOrder.toDecidableLE q32 q29) q56 (NSA.Obj.El q10) q34 q35 :); have q73 := (fun (q71 : Tropic.Good q43 true true q59) => Iff.mp (Iff.refl (¬q32 ≤ q29)) q56 (@Iff.mpr _ _
                                                          (@Tropic.Op.leSub q43 q32 q29) q71) :); have q74 := (Tropic.Lin.finish q43
                                                          ({ base := 13, env := Tropic.fork q43 2 (Tropic.fork q43 0 (fun h => Tropic.Op.sub q43 q28 q29) (Tropic.fork q43 1 (fun h => q29) fun h => q28)) (Tropic.fork q43 3 (fun h =>
                                                          Tropic.Op.sub q43 q32 q28) (Tropic.fork q43 4 (fun h => q32) fun h => q59)) }) true q59 true (Tropic.Pack.spot (Nat.pow 13 5)) (@Tropic.spot_intro q43 _ 5 _ 13 rfl rfl)
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 13 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 13 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) q70 0
                                                          (@Tropic.checked q43 _ _ 13 rfl rfl) q73 :); have q75 := (Classical.byContradiction (fun (q58 : ¬q34 ≤ q35) => q74) :); (Eq.mpr (id (@congrArg _ Prop _ _ (LE.le q34) q57)) q75 :) :);
                                                          (Eq.mpr q38 (dite _ q55 q77) :) :); have q107 := (fun (q83 : q32 ≤ q29) => have q84 := (@if_pos _ (LinearOrder.toDecidableLE q32 q29) q83 (NSA.Obj.El q10) q34 q35 :); (Eq.mpr (id
                                                          (@congrArg _ Prop _ _ (LE.le q35) q84)) (Classical.byContradiction q105) :) :); have q122 := (fun (q108 : ¬q32 ≤ q29) => have q109 := (@if_neg _
                                                          (LinearOrder.toDecidableLE q32 q29) q108 (NSA.Obj.El q10) q34 q35 :); (Eq.mpr (id (@congrArg _ Prop _ _ (LE.le q35) q109)) (Classical.byContradiction q120) :) :); have q123 := (fun
                                                          (q79 : ¬q32 ≤ q28) => have q80 := (@if_neg _ (LinearOrder.toDecidableLE q32 q28) q79 (NSA.Obj.El q10) q34 q35 :); have q81 := (@congrArg _ (NSA.Obj.El q10 → Prop) _ _ LE.le q80 :);
                                                          have q82 := (id (congrFun' q81 (if q32 ≤ q29 then q34 else q35)) :); (Eq.mpr q82 (dite _ q107 q122) :) :); (id (dite _ q78 q123) :) :); (q124 :) :);
                                                          have q126 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Curve.legal_mk G q2) q26) q125 (@plot_proof q2 _ q125) :); have q176 := (fun (q127 : NSA.Obj.El q2.obj) =>
                                                          fun ⦃q128 : NSA.Obj.El q10⦄ (q129 : Scale.Mod G q128) => have q150 := (fun (q130 : hintCast (q4 q127) ≤ q128) => have q131 := (@if_pos _ (LinearOrder.toDecidableLE (hintCast
                                                          (q4 q127)) q128) q130 (NSA.Obj.El q10) q34 q35 :); (Eq.mpr (id (@congrArg _ Prop _ _ (Scale.Mod G) q131)) (Classical.byContradiction q148) :) :); have q174 := (fun (q151 : ¬hintCast
                                                          (q4 q127) ≤ q128) => have q152 := (@if_neg _ (LinearOrder.toDecidableLE (hintCast (q4 q127)) q128) q151 (NSA.Obj.El q10) q34 q35 :); (Eq.mpr (id (@congrArg _ Prop _ _
                                                          (Scale.Mod G) q152)) (Classical.byContradiction q172) :) :); (dite _ q150 q174 :) :); have q177 := (@Plot.app _ _ _ _ _ _ _ _ q126 q176 (@plot_proof q2 _ q176) :); have q193 := (fun
                                                          (q178 : NSA.Obj.El q2.obj) => fun (q179 : Probe) => have q190 := (fun (q180 : Probe) (q181 : NSA.Obj.El (Arr q180.obj q179.obj)) (q182 : NSA.Obj.El q180.obj → NSA.Obj.El q10)
                                                          (q183 : Plot q182) => have q185 := (@legal_auto _ _ _ q184 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q10 Transfer.Prog.empty (hintCast (q4 q178))) q180 :);
                                                          have q186 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q185 q183) :); have q187 := (@legal_auto _ _ _
                                                          (NSA.instAllLegalEl q10) q34 q180 :); have q188 := (@legal_auto _ _ _ (NSA.instAllLegalEl q10) q35 q180 :); (@plot_ite _ _ _ _ _ (fun i => LinearOrder.toDecidableLE (hintCast
                                                          (q4 q178)) (q182 i)) _ _ q186 q187 q188 :) :); (@plot_fun q179 (fun i => NSA.Obj.El q10) (fun i x => NSA.Obj.El q10) q6 q6 (fun i => instLawElInternalSpaceDyn q10) (fun i x =>
                                                          instLawElInternalSpaceDyn q10) (fun i x => if hintCast (q4 q178) ≤ x then q34 else q35) q190 :) :); (@Plot.app _ _ _ _ _ _ _ _ q177 q193 (@plot_proof q2 _ q193) :) :);
                                                          (@plot_fun q1 (fun i => NSA.Obj.El (fixed ℤ)) (fun i x => Curve G) q6 (Space.hom q6 q6) (fun i => instLawElInternalSpaceDyn (fixed ℤ)) (fun i x => Curve.instLawHomInternalSpaceDyn)
                                                             (fun i j => { run := fun x => if hintCast j ≤ x then q20 else q22, mono := spin._proof_1 j, mod := q207 j, legal := spin._proof_3 j }) q195 :))

theorem spin_run (j : ℤˢ) (x : ℝˢ) :
    spin G j x = if (j : ℝˢ) ≤ x then 1/2 else -(1/2) := rfl
set_option maxHeartbeats 4000000 in
theorem spin_tame (j) : (spin G j).Tame p := by intro x _; rw [spin_run]; split_ifs <;> (first
                                                                                         | (set_option backward.isDefEq.respectTransparency false in
                                                                                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                            let q3 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                                                                                            have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                            let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                            let q7 := Tropic.Step.one q6
                                                                                            have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                                                                            have q11 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
                                                                                            have q12 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h =>
                                                                                              Tropic.Op.inv q6 2) }) 2 (Tropic.Op.inv q6 2) 11 rfl rfl
                                                                                            have q13 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h =>
                                                                                              Tropic.Op.inv q6 2) }) 0 q7 11 rfl rfl
                                                                                            have q14 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q12 _ _ q13 _ _ q11)
                                                                                            have q15 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q6 _ q3 _ (@Tropic.spot_intro q6 _ 1 q3 11 rfl rfl) _ _ q12 1 1
                                                                                              (@Tropic.Op.scaleMul q6 q7 _ q3 1 1 (@Tropic.Op.divRow q6 q7 _) (@Tropic.Op.oneRow q6)))
                                                                                            have q16 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.rzTimes _ _ _ q15 2)
                                                                                            have q18 := Tropic.Op.scaleMul _ _ _ q3 _ _ (Tropic.Op.divRow q6 q7 2) (Tropic.Op.oneRow q6)
                                                                                            have q19 := Tropic.Op.scalePos q6 q3 1 0 (Tropic.Op.chain _ q3 _ 1 1 _ _ q18 q11)
                                                                                            have q21 := fun (q10 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q3 q7) => have q17 := (Tropic.Lin.plus q6
                                                                                              ({ base := 11, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Op.inv q6 2) }) true q3 (Tropic.Pack.plus
                                                                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                              (Nat.pow 11 0)) 1)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 1)
                                                                                              (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 1)))) 2)) (Tropic.Lin.ofZero _ _ true q3 _ q16) (Tropic.Pack.swap
                                                                                              (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q13 q10) :);
                                                                                              (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q6 _ 1 q3 11 rfl rfl) _ q17 1 (@Tropic.checked q6 _ _ 11 rfl rfl) q19 :)
                                                                                            have q22 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h =>
                                                                                              Tropic.Op.inv q6 2) }) 1 q3 11 rfl rfl
                                                                                            have q24 := Tropic.checked q6 ({ base := 11, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Op.inv q6 2) })
                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
                                                                                            have q26 := fun (q1 : ¬Grow (Scale.R.val p) q3 1) => have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ q13 (Classical.byContradiction q21)
                                                                                              (Tropic.Step.cmp_z q6 (Scale.R.val p) q3 q7 q1) (Tropic.Mag.twoMark q6 (Scale.R.val p)) :);
                                                                                              have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q22 q1 q9 _ q23 q24 :); (Tropic.Mag.finish _ _ q25 :)
                                                                                            exact Classical.byContradiction q26)
                                                                                         | (set_option backward.isDefEq.respectTransparency false in
                                                                                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                            let q3 : (NSA.Obj.El (fixed ℝ)) := -(1 / 2)
                                                                                            have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                            let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                            let q7 := Tropic.Step.one q6
                                                                                            have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                                                                            have q11 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q6 q7 2) (Tropic.Op.oneRow q6)
                                                                                            let q12 := Tropic.Step.zero q6
                                                                                            let q13 : (Tropic.Basis q6) := { base := 19, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h =>
                                                                                              Tropic.Op.inv q6 2) (Tropic.fork q6 3 (fun h => 1 / 2) fun h => q12)) }
                                                                                            have q14 := Tropic.spot_intro q6 q13 2 (Tropic.Op.inv q6 2) 19 rfl rfl
                                                                                            have q15 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q13 3 (1 / 2) 19 rfl rfl) _ _ q14 _ _ q11
                                                                                            have q16 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 q3 _ (@Tropic.spot_intro q6 q13 1 q3 19 rfl rfl) _ _
                                                                                              (Tropic.spot_intro q6 q13 3 (1 / 2) 19 rfl rfl) q12 _ (@Tropic.spot_intro q6 q13 4 q12 19 rfl rfl) (@Tropic.Op.negRow q6 _))) 2
                                                                                            have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q15 2) _ q16
                                                                                            have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q6 _ _ _ (@Tropic.spot_intro q6 _ 2 _ 19 rfl rfl) q7 _
                                                                                              (@Tropic.spot_intro q6 _ 0 q7 19 rfl rfl) 2 1 (@Tropic.Op.scaleInv q6 _ 0 1 (@Tropic.Op.castRow q6 2))) _ q17
                                                                                            have q19 := Tropic.Lin.ofGood _ _ false q3 true _ _ (Tropic.spot_intro q6 q13 4 q12 19 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q12)
                                                                                            have q20 := Tropic.Lin.times q6 q13 false q3 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q19 2
                                                                                            have q27 := Tropic.checked q6 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                              (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) 19 rfl rfl
                                                                                            have q29 := fun (q1 : ¬Grow (Scale.R.val p) q3 1) => have q25 := (fun (q10 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q3 q7) =>
                                                                                              have q21 := (Tropic.Lin.ofSmall q6 q13 false q3 false q7 (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro q6 q13 0 q7 19 rfl rfl) q10 :);
                                                                                              have q22 := (Tropic.Lin.plus q6 q13 false q3 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) 2) q20 (Tropic.Pack.spot
                                                                                              (Nat.pow 19 0)) q21 :); have q23 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q3 _ q18) _ q22 :);
                                                                                              (Tropic.Lin.finish q6 q13 false q3 true (Tropic.Pack.spot (Nat.pow 19 1)) (@Tropic.spot_intro q6 _ 1 q3 19 rfl rfl) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                              (Nat.pow 19 0)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 3)) 1)
                                                                                              (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) 2)))
                                                                                              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) 2) (Tropic.Pack.spot (Nat.pow 19 0)))) q23 1
                                                                                              (@Tropic.checked q6 q13 _ 19 rfl rfl) (Tropic.Step.cmp_z q6 (Scale.R.val p) q3 q7 q1) :) :); have q26 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                              (Tropic.spot_intro q6 q13 1 q3 19 rfl rfl) _ _ (Tropic.spot_intro q6 q13 0 q7 19 rfl rfl) (Classical.byContradiction q25) (Tropic.Step.cmp_z q6
                                                                                              (Scale.R.val p) q3 q7 q1) (Tropic.Mag.twoMark q6 (Scale.R.val p)) :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                              (Tropic.spot_intro q6 q13 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q6 q13 1 q3 19 rfl rfl) q1 q9 _ q26 q27 :); (Tropic.Mag.finish _ _ q28 :)
                                                                                            exact Classical.byContradiction q29))

set_option maxHeartbeats 4000000 in
theorem track_ends (x : ℝˢ) (h : -(R.r:ℝˢ) ≤ x) (k : x ≤ R.r) :
    R.track R.r x - R.track (-R.r) x = x := by
  dsimp [track,head,clip]
  push_cast
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hintCast R.r
   let q3 := -q2
   let q4 := max q3 q2
   let q5 := min q2 q4
   let q6 := min x q5
   have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q8 := max q3 (-hintCast R.r)
   let q9 := min q2 q8
   let q10 := min x q9
   let q11 := q6 + (q2 - q5) / 2 - (q10 + (q2 - q9) / 2)
   have q12 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q13 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q12 }
   let q14 := Tropic.Op.sub q13 q4 q2
   let q15 := Tropic.Op.sub q13 q8 q9
   let q16 := Tropic.Op.sub q13 q4 q5
   let q17 := Tropic.Op.sub q13 x q6
   let q18 := Tropic.Op.sub q13 q9 q10
   let q19 := Tropic.Op.sub q13 q11 x
   let q20 : (Tropic.Basis q13) := { base := 75, env := Tropic.fork q13 13 (Tropic.fork q13 6 (Tropic.fork q13 2 (Tropic.fork q13 0 (fun h => Tropic.Op.sub q13 q4 q3) (Tropic.fork q13 1 (fun h => q3) fun h => q4)) (Tropic.fork q13 4
                                       (Tropic.fork q13 3 (fun h => q14) fun h => q2) (Tropic.fork q13 5 (fun h => Tropic.Op.sub q13 q8 q3) fun h => q8))) (Tropic.fork q13 9 (Tropic.fork q13 7 (fun h => Tropic.Op.sub q13 q2 q9)
                                       (Tropic.fork q13 8 (fun h => q9) fun h => q15)) (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => Tropic.Op.sub q13 q3 x) fun h => x) (Tropic.fork q13 12 (fun h => Tropic.Op.sub q13 x q2) fun h =>
                                       Tropic.Step.zero q13)))) (Tropic.fork q13 20 (Tropic.fork q13 16 (Tropic.fork q13 14 (fun h => Tropic.Op.sub q13 q2 q5) (Tropic.fork q13 15 (fun h => q5) fun h => q16)) (Tropic.fork q13 18
     (Tropic.fork q13 17 (fun h => q17) fun h => q6) (Tropic.fork q13 19 (fun h => (q2 - q5) / 2) fun h => q6 + (q2 - q5) / 2))) (Tropic.fork q13 24 (Tropic.fork q13 22 (Tropic.fork q13 21 (fun h => q18) fun h => q10) (Tropic.fork q13 23
     (fun h => (q2 - q9) / 2) fun h => q10 + (q2 - q9) / 2)) (Tropic.fork q13 26 (Tropic.fork q13 25 (fun h => q11) fun h => q19) (Tropic.fork q13 27 (fun h => Tropic.Op.sub q13 q5 q6) fun h => Tropic.Op.sub q13 x q10)))) }
   have q21 := Tropic.spot_intro q13 q20 0 (Tropic.Op.sub q13 q4 q3) 75 rfl rfl
   have q22 := Tropic.Lin.radd _ _ _ _ q21 _ _ (Tropic.spot_intro q13 q20 1 q3 75 rfl rfl) _ _ (Tropic.spot_intro q13 q20 2 q4 75 rfl rfl) (Tropic.Op.subRow q13 q4 q3)
   have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q13 q20 3 q14 75 rfl rfl) _ _ (Tropic.spot_intro q13 q20 4 q2 75 rfl rfl) _ _ (Tropic.spot_intro q13 q20 2 q4 75 rfl rfl) (Tropic.Op.subRow q13 q4 q2)
   have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q22) _ q23
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q13 q20 _ _ (@Tropic.spot_intro q13 q20 7 _ 75 rfl rfl) q9 _ (@Tropic.spot_intro q13 q20 8 q9 75 rfl rfl) q2 _ (Tropic.spot_intro q13 q20 4 q2 75 rfl rfl)
     (@Tropic.Op.subRow q13 q2 q9)) _ (@Tropic.Lin.rzNeg q13 q20 _ (@Tropic.Lin.radd q13 q20 q15 _ (@Tropic.spot_intro q13 q20 9 q15 75 rfl rfl) q9 _ (@Tropic.spot_intro q13 q20 8 q9 75 rfl rfl) q8 _
     (@Tropic.spot_intro q13 q20 6 q8 75 rfl rfl) (@Tropic.Op.subRow q13 q8 q9)))
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q13 q20 _ _ (@Tropic.spot_intro q13 q20 5 _ 75 rfl rfl) q3 _ (Tropic.spot_intro q13 q20 1 q3 75 rfl rfl) q8 _ (@Tropic.spot_intro q13 q20 6 q8 75 rfl rfl)
     (@Tropic.Op.subRow q13 q8 q3)) _ q25
   have q27 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q26)
   have q28 := Tropic.Lin.ofGood _ _ true q15 false _ _ q21 (Tropic.Op.maxX q13 q3 q2)
   have q29 := Tropic.Lin.plus _ _ _ _ _ q27 (Tropic.Pack.spot (Nat.pow 75 0)) q28
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q13 q20 _ q22 _ (@Tropic.Lin.rzNeg q13 q20 _ q23)) _ (@Tropic.Lin.rzPlus q13 q20 _ (@Tropic.Lin.radd q13 q20 _ _ (@Tropic.spot_intro q13 q20 10 _ 75 rfl rfl) x _
     (@Tropic.spot_intro q13 q20 11 x 75 rfl rfl) q3 _ (Tropic.spot_intro q13 q20 1 q3 75 rfl rfl) (@Tropic.Op.subRow q13 q3 x)) _ (@Tropic.Lin.radd q13 q20 _ _ (@Tropic.spot_intro q13 q20 12 _ 75 rfl rfl) q2 _
     (Tropic.spot_intro q13 q20 4 q2 75 rfl rfl) x _ (@Tropic.spot_intro q13 q20 11 x 75 rfl rfl) (@Tropic.Op.subRow q13 x q2)))
   have q36 := Tropic.spot_intro q13 q20 10 (Tropic.Op.sub q13 q3 x) 75 rfl rfl
   have q37 := @Iff.mp _ (Tropic.Good q13 true true (Tropic.Op.sub q13 q3 x)) (Tropic.Op.leSub q13 q3 x) h
   have q38 := Tropic.spot_intro q13 q20 12 (Tropic.Op.sub q13 x q2) 75 rfl rfl
   have q39 := @Iff.mp _ (Tropic.Good q13 true true (Tropic.Op.sub q13 x q2)) (Tropic.Op.leSub q13 x q2) k
   have q40 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 10))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q36 q37) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 12))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q38 q39)
   have q45 := fun (q30 : ¬Tropic.Good q13 false false q14) => have q33 := (fun (q32 : ¬Tropic.Good q13 false false (Tropic.Op.sub q13 q4 q3)) => q30 (Tropic.Op.maxComp q13 q3 q2 q32) :); have q34 := (Tropic.Step.of_zero _ _ true
     (Classical.byContradiction q33) :); have q35 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q31) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 0))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q21 q34) :); have q43 := (fun
     (q41 : Tropic.Good q13 true true q14) => have q42 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxY q13 q3 q2) q41 :); (q30 q42 :) :);
     (Tropic.Lin.finish q13 q20 true q14 true (Tropic.Pack.spot (Nat.pow 75 3)) (Tropic.spot_intro q13 q20 3 q14 75 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 75 0)) (Tropic.Pack.spot (Nat.pow 75 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 3)) (Tropic.Pack.spot
        (Nat.pow 75 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 10)) (Tropic.Pack.spot (Nat.pow 75 11))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 75 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 12)) (Tropic.Pack.spot (Nat.pow 75 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 11)))))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 75 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 12))))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q40) 0
        (@Tropic.checked q13 q20 _ 75 rfl rfl) q43 :)
   have q46 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q45)
   have q47 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q13 q20 3 q14 75 rfl rfl) q46
   have q49 := fun (q48 : ¬Tropic.Good q13 false false (Tropic.Op.sub q13 q8 q3)) => q48 (Tropic.Op.maxComp q13 q3 q3 q48)
   have q50 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q49)
   have q51 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q13 q20 5 _ 75 rfl rfl) q50
   have q53 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q13 q20 _ (@Tropic.Lin.radd q13 q20 q3 _ (Tropic.spot_intro q13 q20 1 q3 75 rfl rfl) q2 _ (Tropic.spot_intro q13 q20 4 q2 75 rfl rfl) _ _ (@Tropic.spot_intro q13 q20 13 _ 75 rfl rfl)
     (@Tropic.Op.negRow q13 q2))) _ (@Tropic.Lin.rzPlus q13 q20 _ q23 _ (@Tropic.Lin.radd q13 q20 _ _ (@Tropic.spot_intro q13 q20 14 _ 75 rfl rfl) q5 _ (@Tropic.spot_intro q13 q20 15 q5 75 rfl rfl) q2 _
     (Tropic.spot_intro q13 q20 4 q2 75 rfl rfl) (@Tropic.Op.subRow q13 q2 q5)))
   have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q13 q20 _ (@Tropic.Lin.radd q13 q20 q16 _ (@Tropic.spot_intro q13 q20 16 q16 75 rfl rfl) q5 _ (@Tropic.spot_intro q13 q20 15 q5 75 rfl rfl) q4 _
     (Tropic.spot_intro q13 q20 2 q4 75 rfl rfl) (@Tropic.Op.subRow q13 q4 q5))) _ (@Tropic.Lin.rzTimes q13 q20 _ (@Tropic.Lin.radd q13 q20 q17 _ (@Tropic.spot_intro q13 q20 17 q17 75 rfl rfl) q6 _
     (@Tropic.spot_intro q13 q20 18 q6 75 rfl rfl) x _ (@Tropic.spot_intro q13 q20 11 x 75 rfl rfl) (@Tropic.Op.subRow q13 x q6)) 2)
   have q55 := Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro q13 q20 19 _ 75 rfl rfl) _ _ (@Tropic.spot_intro q13 q20 14 _ 75 rfl rfl) _ _ (@Tropic.Op.scaleMul q13 _ _ _ 2 1 (@Tropic.Op.flipMul q13 _ _ _ (@Tropic.Op.divRow q13 _ _))
     (@Tropic.Op.scaleInv q13 _ 0 1 (@Tropic.Op.castRow q13 2)))
   have q56 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q13 q20 _ (@Tropic.Lin.radd q13 q20 q6 _ (@Tropic.spot_intro q13 q20 18 q6 75 rfl rfl) _ _ (@Tropic.spot_intro q13 q20 19 _ 75 rfl rfl) _ _
     (@Tropic.spot_intro q13 q20 20 _ 75 rfl rfl) rfl)) 2
   have q57 := Tropic.Lin.rzPlus _ _ _ q54 _ (Tropic.Lin.rzPlus _ _ _ q55 _ q56)
   have q58 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q13 q20 _ _ (@Tropic.spot_intro q13 q20 5 _ 75 rfl rfl) q3 _ (Tropic.spot_intro q13 q20 1 q3 75 rfl rfl) q8 _ (@Tropic.spot_intro q13 q20 6 q8 75 rfl rfl)
     (@Tropic.Op.subRow q13 q8 q3)) _ (@Tropic.Lin.rzNeg q13 q20 _ (@Tropic.Lin.radd q13 q20 _ _ (@Tropic.spot_intro q13 q20 7 _ 75 rfl rfl) q9 _ (@Tropic.spot_intro q13 q20 8 q9 75 rfl rfl) q2 _ (Tropic.spot_intro q13 q20 4 q2 75 rfl rfl)
     (@Tropic.Op.subRow q13 q2 q9)))
   have q59 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q13 q20 _ (@Tropic.Lin.radd q13 q20 q18 _ (@Tropic.spot_intro q13 q20 21 q18 75 rfl rfl) q10 _ (@Tropic.spot_intro q13 q20 22 q10 75 rfl rfl) q9 _
     (@Tropic.spot_intro q13 q20 8 q9 75 rfl rfl) (@Tropic.Op.subRow q13 q9 q10))) 2
   have q60 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q13 q20 _ (@Tropic.Lin.radd q13 q20 q15 _ (@Tropic.spot_intro q13 q20 9 q15 75 rfl rfl) q9 _ (@Tropic.spot_intro q13 q20 8 q9 75 rfl rfl) q8 _
     (@Tropic.spot_intro q13 q20 6 q8 75 rfl rfl) (@Tropic.Op.subRow q13 q8 q9))) _ q59
   have q61 := Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro q13 q20 23 _ 75 rfl rfl) _ _ (@Tropic.spot_intro q13 q20 7 _ 75 rfl rfl) _ _ (@Tropic.Op.scaleMul q13 _ _ _ 2 1 (@Tropic.Op.flipMul q13 _ _ _ (@Tropic.Op.divRow q13 _ _))
     (@Tropic.Op.scaleInv q13 _ 0 1 (@Tropic.Op.castRow q13 2)))
   have q62 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q61) _ (@Tropic.Lin.rzTimes q13 q20 _ (@Tropic.Lin.radd q13 q20 q10 _ (@Tropic.spot_intro q13 q20 22 q10 75 rfl rfl) _ _ (@Tropic.spot_intro q13 q20 23 _ 75 rfl rfl) _ _
     (@Tropic.spot_intro q13 q20 24 _ 75 rfl rfl) rfl) 2)
   have q63 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q13 q20 _ (@Tropic.Lin.radd q13 q20 q11 _ (@Tropic.spot_intro q13 q20 25 q11 75 rfl rfl) _ _ (@Tropic.spot_intro q13 q20 24 _ 75 rfl rfl) _ _
     (@Tropic.spot_intro q13 q20 20 _ 75 rfl rfl) (@Tropic.Op.subRow q13 _ _)) 2) _ (@Tropic.Lin.rzTimes q13 q20 _ (@Tropic.Lin.radd q13 q20 q19 _ (Tropic.spot_intro q13 q20 26 q19 75 rfl rfl) x _
     (@Tropic.spot_intro q13 q20 11 x 75 rfl rfl) q11 _ (@Tropic.spot_intro q13 q20 25 q11 75 rfl rfl) (@Tropic.Op.subRow q13 q11 x)) 2)
   have q64 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q58 _ q60) _ (Tropic.Lin.rzPlus _ _ _ q62 _ q63)
   have q65 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q53 _ q57) _ q64
   have q66 := Tropic.spot_intro q13 q20 13 (Tropic.Step.zero q13) 75 rfl rfl
   have q67 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q19 _ q65) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 13))) (Tropic.Lin.ofGood _ _ false q19 true _ _ q66 rfl)
   have q68 := Tropic.Lin.ofGood _ _ false q19 true _ _ (Tropic.spot_intro q13 q20 3 q14 75 rfl rfl) (Classical.byContradiction q45)
   let q70 := Tropic.Step.two q13
   have q75 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q13 q20 _ _ (@Tropic.spot_intro q13 q20 14 _ 75 rfl rfl) q5 _ (@Tropic.spot_intro q13 q20 15 q5 75 rfl rfl) q2 _ (Tropic.spot_intro q13 q20 4 q2 75 rfl rfl)
     (@Tropic.Op.subRow q13 q2 q5)) _ (@Tropic.Lin.rzNeg q13 q20 _ (@Tropic.Lin.radd q13 q20 q16 _ (Tropic.spot_intro q13 q20 16 q16 75 rfl rfl) q5 _ (@Tropic.spot_intro q13 q20 15 q5 75 rfl rfl) q4 _
     (Tropic.spot_intro q13 q20 2 q4 75 rfl rfl) (@Tropic.Op.subRow q13 q4 q5)))
   have q76 := Tropic.Lin.ofZero _ _ true q16 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q75)
   have q77 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q13 q20 3 q14 75 rfl rfl) q46
   have q87 := fun (q74 : ¬Tropic.Good q13 false false q16) => have q79 := (fun (q78 : ¬Tropic.Good q13 false false (Tropic.Op.sub q13 q2 q5)) => q74 (Tropic.Op.minComp q13 q2 q4 q78) :); have q80 := (Tropic.Step.of_zero _ _ true
     (Classical.byContradiction q79) :); have q81 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q13 q20 14 _ 75 rfl rfl) q80 :); have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 3))) q77
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 14))) q81 :); have q85 := (fun (q83 : Tropic.Good q13 true true q16) => have q84 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minY q13 q2 q4) q83 :); (q74 q84 :) :);
     (Tropic.Lin.finish q13 q20 true q16 true (Tropic.Pack.spot (Nat.pow 75 16)) (Tropic.spot_intro q13 q20 16 q16 75 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 3))
        (Tropic.Pack.spot (Nat.pow 75 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 14)) (Tropic.Pack.spot (Nat.pow 75 15))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 75 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 16)) (Tropic.Pack.spot (Nat.pow 75 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 2)))))))
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 14))))) (Tropic.Lin.plus _ _ _ _ _ q76 _ q82) 0 (@Tropic.checked q13 q20 _ 75 rfl rfl) q85 :)
   have q94 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q13 q20 _ (@Tropic.Lin.radd q13 q20 q17 _ (Tropic.spot_intro q13 q20 17 q17 75 rfl rfl) q6 _ (@Tropic.spot_intro q13 q20 18 q6 75 rfl rfl) x _
     (@Tropic.spot_intro q13 q20 11 x 75 rfl rfl) (@Tropic.Op.subRow q13 x q6))) _ (@Tropic.Lin.rzPlus q13 q20 _ (@Tropic.Lin.radd q13 q20 _ _ (@Tropic.spot_intro q13 q20 27 _ 75 rfl rfl) q6 _
     (@Tropic.spot_intro q13 q20 18 q6 75 rfl rfl) q5 _ (@Tropic.spot_intro q13 q20 15 q5 75 rfl rfl) (@Tropic.Op.subRow q13 q5 q6)) _ (@Tropic.Lin.radd q13 q20 _ _ q38 q2 _ (Tropic.spot_intro q13 q20 4 q2 75 rfl rfl) x _
     (@Tropic.spot_intro q13 q20 11 x 75 rfl rfl) (@Tropic.Op.subRow q13 x q2)))
   have q95 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q13 q20 _ (@Tropic.Lin.rzNeg q13 q20 _ q23) _ (@Tropic.Lin.radd q13 q20 q16 _ (Tropic.spot_intro q13 q20 16 q16 75 rfl rfl) q5 _ (@Tropic.spot_intro q13 q20 15 q5 75 rfl rfl) q4 _
     (Tropic.spot_intro q13 q20 2 q4 75 rfl rfl) (@Tropic.Op.subRow q13 q4 q5))) _ q94
   have q96 := Tropic.Lin.ofGood _ _ true q17 false _ _ (Tropic.spot_intro q13 q20 3 q14 75 rfl rfl) (Tropic.Op.maxY q13 q3 q2)
   have q97 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q95) (Tropic.Pack.spot (Nat.pow 75 3)) q96
   have q98 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q87)
   have q99 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q13 q20 16 q16 75 rfl rfl) q98
   have q100 := Tropic.spot_intro q13 q20 27 (Tropic.Op.sub q13 q5 q6) 75 rfl rfl
   have q108 := fun (q93 : ¬Tropic.Good q13 false false q17) => have q101 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q13 x q5 q93) :); have q102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 27)))
     (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q100 q101) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 12))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q38 q39) :); have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 75 16))) q99 _ q102 :); have q106 := (fun (q104 : Tropic.Good q13 true true q17) => have q105 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minX q13 x q5) q104 :); (q93 q105 :) :);
     (Tropic.Lin.finish q13 q20 true q17 true (Tropic.Pack.spot (Nat.pow 75 17)) (Tropic.spot_intro q13 q20 17 q17 75 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 3)) (Tropic.Pack.spot (Nat.pow 75 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 16)) (Tropic.Pack.spot
        (Nat.pow 75 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 17)) (Tropic.Pack.spot (Nat.pow 75 18)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 27)) (Tropic.Pack.spot (Nat.pow 75 18))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 75 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 12)) (Tropic.Pack.spot (Nat.pow 75 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 11))))))) (Tropic.Pack.spot (Nat.pow 75 3)))
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 16))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 12))))))
        (Tropic.Lin.plus _ _ _ _ _ q97 _ q103) 0 (@Tropic.checked q13 q20 _ 75 rfl rfl) q106 :)
   have q113 := Tropic.Lin.ofGood _ _ false q19 true _ _ (@Tropic.spot_intro q13 q20 5 _ 75 rfl rfl) (Classical.byContradiction q49)
   have q117 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q13 q20 _ _ (@Tropic.spot_intro q13 q20 5 _ 75 rfl rfl) q3 _ (Tropic.spot_intro q13 q20 1 q3 75 rfl rfl) q8 _ (@Tropic.spot_intro q13 q20 6 q8 75 rfl rfl)
     (@Tropic.Op.subRow q13 q8 q3)) _ (@Tropic.Lin.rzNeg q13 q20 _ (@Tropic.Lin.radd q13 q20 q15 _ (Tropic.spot_intro q13 q20 9 q15 75 rfl rfl) q9 _ (@Tropic.spot_intro q13 q20 8 q9 75 rfl rfl) q8 _
     (@Tropic.spot_intro q13 q20 6 q8 75 rfl rfl) (@Tropic.Op.subRow q13 q8 q9)))
   have q118 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q13 q20 _ (@Tropic.Lin.radd q13 q20 q18 _ (Tropic.spot_intro q13 q20 21 q18 75 rfl rfl) q10 _ (@Tropic.spot_intro q13 q20 22 q10 75 rfl rfl) q9 _
     (@Tropic.spot_intro q13 q20 8 q9 75 rfl rfl) (@Tropic.Op.subRow q13 q9 q10))) _ (@Tropic.Lin.radd q13 q20 _ _ q36 x _ (@Tropic.spot_intro q13 q20 11 x 75 rfl rfl) q3 _ (Tropic.spot_intro q13 q20 1 q3 75 rfl rfl)
     (@Tropic.Op.subRow q13 q3 x))
   have q119 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q13 q20 _ _ (@Tropic.spot_intro q13 q20 28 _ 75 rfl rfl) q10 _ (@Tropic.spot_intro q13 q20 22 q10 75 rfl rfl) x _ (@Tropic.spot_intro q13 q20 11 x 75 rfl rfl)
     (@Tropic.Op.subRow q13 x q10)) _ q118
   have q120 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzPlus _ _ _ q117 _ q119)
   have q121 := Tropic.Lin.plus _ _ _ _ _ q120 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 5))) (@Tropic.Lin.ofGood q13 q20 _ q18 _ _ _ (@Tropic.spot_intro q13 q20 5 _ 75 rfl rfl) q50)
   have q122 := Tropic.Lin.ofGood _ _ true q18 false _ _ (Tropic.spot_intro q13 q20 9 q15 75 rfl rfl) (Tropic.Op.minY q13 q2 q8)
   have q133 := fun (q116 : ¬Tropic.Good q13 false false q18) => have q124 := (fun (q123 : ¬Tropic.Good q13 false false (Tropic.Op.sub q13 x q10)) => q116 (Tropic.Op.minComp q13 x q9 q123) :); have q125 := (Tropic.Step.of_zero _ _ true
     (Classical.byContradiction q124) :); have q126 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q13 q20 28 _ 75 rfl rfl) q125 :); have q127 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 28))) q126
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 10))) (@Tropic.Lin.ofGood q13 q20 _ q18 _ _ _ q36 q37) :); have q128 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 75 9)) q122 _ q127 :); have q131 := (fun
     (q129 : Tropic.Good q13 true true q18) => have q130 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minY q13 x q9) q129 :); (q116 q130 :) :);
     (Tropic.Lin.finish q13 q20 true q18 true (Tropic.Pack.spot (Nat.pow 75 21)) (Tropic.spot_intro q13 q20 21 q18 75 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 75 5)) (Tropic.Pack.spot (Nat.pow 75 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 9)) (Tropic.Pack.spot
        (Nat.pow 75 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 28)) (Tropic.Pack.spot (Nat.pow 75 22))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 75 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 21)) (Tropic.Pack.spot (Nat.pow 75 22))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 75 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 10)) (Tropic.Pack.spot (Nat.pow 75 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 1))))))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 75 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 9)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 10))))))
        (Tropic.Lin.plus _ _ _ _ _ q121 _ q128) 0 (@Tropic.checked q13 q20 _ 75 rfl rfl) q131 :)
   have q134 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q13 q20 21 q18 75 rfl rfl) (Classical.byContradiction q133)
   have q135 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 75 21)) q134 2
   have q152 := fun (q1 : ¬q11 = x) => have q73 := (fun (q71 : Tropic.Good q13 false false q19) => q1 (@Iff.mpr _ _ (@Tropic.Op.eqSub q13 q11 x) q71) :); have q89 := (fun (q69 : Tropic.Cmp q13 q70 q19 q16) =>
     Tropic.Step.cmp_link _ _ _ _ q69 q73 (Classical.byContradiction q87) :); have q90 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q13 q20 16 q16 75 rfl rfl) q89 :); have q91 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 75 3))) q68 (Tropic.Pack.spot (Nat.pow 75 16)) q90 :); have q110 := (fun (q92 : Tropic.Cmp q13 q70 q19 q17) => Tropic.Step.cmp_link _ _ _ _ q92 q73 (Classical.byContradiction q108) :);
     have q111 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q13 q20 17 q17 75 rfl rfl) q110 :); have q112 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 17))) q111 2 :);
     have q114 := (Tropic.Lin.plus _ _ _ _ _ q112 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 5))) q113 :); have q139 := (fun (q52 : ¬Tropic.Good q13 false false (Tropic.Op.sub q13 q2 q9)) =>
     have q115 := (Tropic.Lin.ofGood _ _ false q19 false _ _ (Tropic.spot_intro q13 q20 9 q15 75 rfl rfl) (Tropic.Op.minComp q13 q2 q8 q52) :); have q136 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 75 9)) q115 _ q135 :);
     have q137 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q67 _ q91) _ (Tropic.Lin.plus _ _ _ _ _ q114 _ q136) :); (Tropic.Lin.finish q13 q20 false q19 false (Tropic.Pack.spot (Nat.pow 75 26))
     (Tropic.spot_intro q13 q20 26 q19 75 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 75 1)) (Tropic.Pack.spot (Nat.pow 75 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 3)) (Tropic.Pack.spot (Nat.pow 75 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 14)) (Tropic.Pack.spot (Nat.pow 75 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 4)))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 16)) (Tropic.Pack.spot (Nat.pow 75 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 2))))) (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 17)) (Tropic.Pack.spot (Nat.pow 75 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 11)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 75 19)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 14)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 18)) (Tropic.Pack.spot
     (Nat.pow 75 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 20))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 5)) (Tropic.Pack.spot
     (Nat.pow 75 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 7)) (Tropic.Pack.spot (Nat.pow 75 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 75 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 9)) (Tropic.Pack.spot (Nat.pow 75 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 6))))) (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 21)) (Tropic.Pack.spot (Nat.pow 75 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 8))))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 23)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 7)) 1)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 75 22)) (Tropic.Pack.spot (Nat.pow 75 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 24)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 75 25)) (Tropic.Pack.spot (Nat.pow 75 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 20)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 26)) (Tropic.Pack.spot
     (Nat.pow 75 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 25)))) 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 3))) (Tropic.Pack.spot
     (Nat.pow 75 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 17))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 5)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 75 9)) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 21)) 2)))) q137 1 (@Tropic.checked q13 q20 _ 75 rfl rfl) q73 :) :); have q140 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q139) :);
     have q141 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q13 q20 7 _ 75 rfl rfl) q140 :); have q142 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 5))) q51 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 75 7))) q141 :); have q143 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 3))) q47 _ q142 :); have q150 := (fun (q144 : Tropic.Good q13 true true q15) => have q145 := (Tropic.Step.sign_zero _ _
     (Tropic.Op.minY q13 q2 q8) q144 :); have q146 := (Tropic.Lin.ofGood _ _ false q19 false _ _ (Tropic.spot_intro q13 q20 9 q15 75 rfl rfl) q145 :); have q147 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 75 9)) q146 _ q135 :);
     have q148 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q67 _ q91) _ (Tropic.Lin.plus _ _ _ _ _ q114 _ q147) :); (Tropic.Lin.finish q13 q20 false q19 false (Tropic.Pack.spot (Nat.pow 75 26))
     (Tropic.spot_intro q13 q20 26 q19 75 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 75 1)) (Tropic.Pack.spot (Nat.pow 75 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 3)) (Tropic.Pack.spot (Nat.pow 75 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 14)) (Tropic.Pack.spot (Nat.pow 75 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 4)))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 16)) (Tropic.Pack.spot (Nat.pow 75 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 2))))) (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 17)) (Tropic.Pack.spot (Nat.pow 75 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 11)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 75 19)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 14)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 18)) (Tropic.Pack.spot
     (Nat.pow 75 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 20))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 5)) (Tropic.Pack.spot
     (Nat.pow 75 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 7)) (Tropic.Pack.spot (Nat.pow 75 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 75 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 9)) (Tropic.Pack.spot (Nat.pow 75 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 6))))) (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 21)) (Tropic.Pack.spot (Nat.pow 75 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 8))))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 23)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 7)) 1)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 75 22)) (Tropic.Pack.spot (Nat.pow 75 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 24)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 75 25)) (Tropic.Pack.spot (Nat.pow 75 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 20)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 26)) (Tropic.Pack.spot
     (Nat.pow 75 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 25)))) 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 3))) (Tropic.Pack.spot
     (Nat.pow 75 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 17))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 5)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 75 9)) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 21)) 2)))) q148 1 (@Tropic.checked q13 q20 _ 75 rfl rfl) q73 :) :);
     (Tropic.Lin.finish q13 q20 true q15 true (Tropic.Pack.spot (Nat.pow 75 9)) (@Tropic.spot_intro _ _ 9 _ 75 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 0)) (Tropic.Pack.spot (Nat.pow 75 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 3)) (Tropic.Pack.spot
        (Nat.pow 75 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 5)) (Tropic.Pack.spot (Nat.pow 75 1))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 75 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 7)) (Tropic.Pack.spot (Nat.pow 75 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 4)))) (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 9)) (Tropic.Pack.spot (Nat.pow 75 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 6)))))))) (Tropic.Pack.spot (Nat.pow 75 0))) (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 75 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 7)))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q143) 0
        (@Tropic.checked q13 q20 _ 75 rfl rfl) q150 :)
   exact Classical.byContradiction q152)

set_option maxHeartbeats 4000000 in
theorem track_step (i : R.Edge) (x : ℝˢ) (h : ↑(hfloor x) = x) :
    R.track (R.mark i) x - R.track (R.mark i - 1) x = spin G (R.mark i) x := by
  dsimp [track,head]
  obtain ⟨a,b⟩ := R.clip_step i
  rw [a,b,spin_run]
  rw [← h]
  split_ifs <;> (first
                 | (set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1
                    let q2 : (Hy ℝ) := hintCast (hfloor x)
                    let q3 : (Hy ℝ) := hintCast (mark R i)
                    let q4 := min q2 q3
                    let q5 : (Hy ℝ) := hintCast R.r
                    have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q7 := (q5 - q3) / 2
                    let q8 := q4 + q7
                    let q9 := q3 - 1
                    let q10 := min q2 q9
                    let q11 := q5 - q9
                    let q12 := q11 / 2
                    let q13 := q10 + q12
                    let q14 := q8 - q13
                    let q15 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                    have q16 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q17 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q16 }
                    let q19 := Tropic.Op.sub q17 q3 q4
                    let q23 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q4 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))
                    have q24 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    let q25 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))
                    let q26 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) q25
                    have q27 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) q26
                    have q28 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q24 q27
                    have q29 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q2 q4) (Tropic.X.NF.atom q17 q2) (Tropic.X.NF.atom q17 q4) q28
                    have q30 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q31 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17))
                    have q32 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q24 q30 q31
                    have q34 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    let q35 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q3 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))
                    let q36 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) q35
                    have q37 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) q36
                    have q38 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q34 q37
                    have q39 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q3 q2) (Tropic.X.NF.atom q17 q3) (Tropic.X.NF.atom q17 q2) q38
                    have q40 := @Iff.mp _ (Tropic.Good q17 true true (Tropic.Op.sub q17 q3 q2)) (Tropic.Op.leSub q17 q3 q2) qi1
                    have q41 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q42 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q41 q34 q31
                    have q43 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q19 _ _ _ q39 q40) q42
                    let q44 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) q23
                    let q45 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) q35
                    have q46 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q44 q45
                    have q47 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q44 q45)
                    have q48 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q46 q34 q47
                    have q49 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) q36
                    have q50 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) q23) q36 q44 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q36 q24 q49
                    have q51 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q3 q4) (Tropic.X.NF.atom q17 q3) (Tropic.X.NF.atom q17 q4) q50
                    have q52 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q53 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q54 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q17) q44 q45 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) q23) q36 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) (@Cash.Proof.z (Hy ℝ)
                      (Tropic.X.NF.setup q17)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q52 q53 q31
                    have q57 := fun (q18 : ¬Tropic.Good q17 false false q19) => have q21 := (fun (q20 : ¬Tropic.Good q17 false false (Tropic.Op.sub q17 q2 q4)) => q18 (Tropic.Op.minComp q17 q2 q3 q20) :);
                      have q22 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q21) :); have q33 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q19 _ _ _ q29 q22) q32 :); have q55 := (Tropic.X.D.doneNeg _ _ _ _ _
                      (Tropic.X.D.plus _ _ _ _ _ _ q33 q43 q48) q51 q54 :); have q56 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minY q17 q2 q3) q55 :); (q18 q56 :)
                    let q58 := Tropic.Op.sub q17 q14 q15
                    have q59 := Tropic.X.D.good _ false q58 true _ _ q51 (Classical.byContradiction q57)
                    have q60 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q24 q41 q31
                    let q61 := Tropic.Step.one q17
                    have q62 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q63 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q62 q49
                    let q64 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))
                    let q65 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q64 q36
                    have q66 := Tropic.X.NF.sub q17 q3 q61 q9 q36 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))) q65 (Tropic.Op.subRow q17 q3 q61) (Tropic.X.NF.atom q17 q3)
                      (Tropic.X.NF.one q17) q63
                    have q67 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) q65
                    let q68 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q10 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))
                    have q69 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q68 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q70 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q69 q67
                    have q71 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q9 q10) q66 (Tropic.X.NF.atom q17 q10) q70
                    let q73 := Tropic.Step.two q17
                    have q75 := Tropic.Op.scaleMul _ _ _ q15 _ _ (Tropic.Op.divRow q17 q61 2) (Tropic.Op.oneRow q17)
                    have q76 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q17 2)
                    have q78 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))
                    have q79 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q17) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q78 rfl
                    let q80 := Tropic.Op.inv q17 2
                    let q81 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 1⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))
                    have q82 := Tropic.X.NF.scale q17 q61 q80 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))) q81 1 1 0 1 rfl q76 (Tropic.X.NF.one q17) q79
                    have q83 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q17) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q78 rfl
                    have q84 := Tropic.X.NF.scale q17 q80 q15 q81 q81 0 1 0 0 rfl q75 q82 q83
                    have q87 := fun (q74 : ¬Tropic.Cmp q17 q73 q15 q61) => have q77 := (Tropic.X.D.small _ false _ false q61 _ (Tropic.X.NF.one q17) q74 :); have q85 := (Tropic.X.D.donePos _ _ _ _
                      (Tropic.X.D.scale _ _ _ _ _ _ _ _ q77 q79) q84 :); (Tropic.Op.scalePos q17 q15 1 0 (Tropic.Op.chain _ q15 _ 1 1 _ _ q75 q76) (Tropic.Step.of_zero q17 q15 true q85) :)
                    have q90 := fun (q88 : Tropic.Good q17 false false q15) => Tropic.Op.scalePos q17 q15 1 0 (Tropic.Op.chain _ q15 _ 1 1 _ _ q75 q76) (Tropic.Step.of_zero q17 q15 true q88)
                    have q93 := fun (q91 : ¬Tropic.Good q17 true false q15) => Tropic.Op.scalePos q17 q15 1 0 (Tropic.Op.chain _ q15 _ 1 1 _ _ q75 q76) (Tropic.Step.sign_cover _ _ q91)
                    have q94 := Tropic.X.D.good _ _ q61 _ _ q81 q84 (Classical.byContradiction q93)
                    have q95 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q17) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q78 rfl
                    have q96 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q94 q95) (Tropic.X.NF.one q17)
                    have q98 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q87) q90
                    have q100 := fun (q97 : Tropic.Cmp q17 q73 q61 q19) => Tropic.Step.cmp_link _ _ _ _ q97 q98 (Classical.byContradiction q57)
                    have q101 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q51 q100) q60
                    have q102 := Tropic.X.D.good _ true q61 false _ _ q29 (Tropic.Op.minX q17 q2 q3)
                    have q103 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q45 q26
                    have q104 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) q45
                    have q105 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q24 q104
                    have q106 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q105 q103
                    have q107 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) q26
                    let q108 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) q68
                    let q109 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) q68
                    have q110 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q17) q26 q108 q109 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q26 q69 q107
                    have q111 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q2 q10) (Tropic.X.NF.atom q17 q2) (Tropic.X.NF.atom q17 q10) q110
                    have q112 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q30 q69 q31
                    have q114 := Tropic.X.D.good _ true q61 false _ _ q71 (Tropic.Op.minY q17 q2 q9)
                    have q115 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    let q116 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) q25
                    have q117 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) q116
                    have q118 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q115 q117
                    have q119 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q65 q116
                    have q120 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q118 q119
                    have q121 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) q64
                    have q122 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q53 q121
                    have q123 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q17) q45 q26 q65 q116 q64 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q64 q122 q30 q121
                    have q127 := fun (q72 : ¬Tropic.Cmp q17 q73 q61 (Tropic.Op.sub q17 q2 q10)) => have q113 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q111 q72) q112 :); have q124 := (Tropic.X.D.plus q17 true q61
                      (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q45 q26) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q65 q116) q64 (Tropic.X.D.plus _ _ _ _ _ _ q102 q101 q106)
                      (Tropic.X.D.plus _ _ _ _ _ _ q113 q114 q120) q123 :); have q125 := (Tropic.X.D.doneNeg _ _ _ _ _ q124 (Tropic.X.NF.one q17) q62 :);
                      (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q87) q90 (Tropic.Step.sign_zero _ _ q96 q125) :)
                    have q128 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q127) q98
                    have q129 := Tropic.X.D.good _ false q58 false _ _ q71 (Tropic.Op.minComp q17 q2 q9 q128)
                    have q130 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q17) q44 q64
                    let q131 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q64 q44
                    have q132 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) q131
                    have q133 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q130 q53 q132
                    have q134 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q131 q108
                    have q135 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q133 q134
                    have q136 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q59 q60) q129 q135
                    have q137 := Tropic.Op.scaleMul _ _ _ _ _ _ (@Tropic.Op.flipMul q17 _ q80 q7 (@Tropic.Op.divRow q17 _ _)) q76
                    let q138 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q5 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))
                    let q139 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) q138
                    have q140 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) q139
                    have q141 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q53 q140
                    have q142 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q5 q3) (Tropic.X.NF.atom q17 q5) (Tropic.X.NF.atom q17 q3) q141
                    have q143 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q17) q35
                    have q144 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q17) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q143 rfl
                    have q145 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q17) q138
                    have q146 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q17) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q145 rfl
                    let q147 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 1⟩) q35
                    let q148 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 1⟩) q138
                    have q149 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q147 q148
                    have q150 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ q144 q146 q149
                    let q151 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q147 q148
                    have q152 := Tropic.X.NF.scale q17 (q5 - q3) q7 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q45 q139) q151 1 1 0 1 (@Eq.refl Bool true) q137 q142 q150
                    have q153 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q44 q147
                    let q154 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q44 q147
                    have q155 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q154 q148
                    have q156 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q153 q155
                    have q157 := Tropic.X.NF.add q17 q4 q7 q8 q44 q151 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q154 q148) (@Eq.refl (Hy ℝ) q8) (Tropic.X.NF.atom q17 q4) q152 q156
                    have q158 := Tropic.Op.flipMul q17 q11 q80 q12 (Tropic.Op.divRow q17 q11 2)
                    have q159 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q160 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q159 q53 q31
                    have q161 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ)
                      (Tropic.X.NF.setup q17))) q45) q139 q65 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q139 q160 q140
                    have q162 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q5 q9) (Tropic.X.NF.atom q17 q5) q66 q161
                    have q163 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q81 q147
                    have q164 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ q79 q144 q163
                    let q165 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q81 q147
                    have q166 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q165 q148
                    have q167 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ q164 q146 q166
                    let q168 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q165 q148
                    have q169 := Tropic.X.NF.scale q17 q11 q12 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.eps
                      (Hy ℝ) (Tropic.X.NF.setup q17))) q45) q139) q168 1 1 0 1 (@Eq.refl Bool true) (Tropic.Op.scaleMul _ _ _ _ _ _ q158 q76) q162 q167
                    have q170 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q17) q109 q148
                    let q171 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q148 q109
                    have q172 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q165 q171
                    have q173 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q170 q172
                    have q174 := Tropic.X.NF.add q17 q10 q12 q13 q109 q168 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q165 q171) (@Eq.refl (Hy ℝ) q13) (Tropic.X.NF.atom q17 q10) q169 q173
                    have q175 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) q148
                    have q176 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q69 q175
                    have q177 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17)) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                    have q178 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) q44
                    have q179 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q177 q178
                    have q180 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q179 q153
                    have q181 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q180 q176 q155
                    have q182 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q8 q13) q157 q174 q181
                    have q183 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17)) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                    have q184 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 1⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))) q44
                    have q185 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q183 q184
                    have q186 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 1⟩) (@Cash.Proof.eps (Hy ℝ)
                      (Tropic.X.NF.setup q17))) q44) q108
                    have q187 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q185 q186
                    have q188 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q14 q15) q182 q84 q187
                    have q189 := @Iff.mpr _ (Tropic.Good q17 false false q58) (Tropic.Op.eqSub q17 q14 q15) (Tropic.X.D.donePos _ _ _ _ q136 q188)
                    exact Classical.byContradiction (fun (q1 : ¬q14 = q15) => q1 q189))
                 | (set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1
                    let q2 : (Hy ℝ) := hintCast (hfloor x)
                    let q3 : (Hy ℝ) := hintCast (mark R i)
                    let q4 := min q2 q3
                    let q5 : (Hy ℝ) := hintCast R.r
                    have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q7 := (q5 - q3) / 2
                    let q8 := q4 + q7
                    let q9 := q3 - 1
                    let q10 := min q2 q9
                    let q11 := q5 - q9
                    let q12 := q11 / 2
                    let q13 := q10 + q12
                    let q14 := q8 - q13
                    let q15 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                    let q16 := -q15
                    have q18 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q19 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q18 }
                    let q20 := Tropic.Step.two q19
                    let q21 := Tropic.Op.sub q19 q14 q16
                    let q22 := Tropic.Op.sub q19 q2 q10
                    let q25 := Tropic.Step.one q19
                    have q27 := Tropic.Op.scaleMul _ _ _ q15 _ _ (Tropic.Op.divRow q19 q25 2) (Tropic.Op.oneRow q19)
                    have q28 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q19 2)
                    have q30 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q19) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q19))
                    have q31 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q30 rfl
                    let q32 := Tropic.Op.inv q19 2
                    let q33 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q19) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q19))
                    let q34 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q19) (⟨1, 0, 1⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q19))
                    have q35 := Tropic.X.NF.scale q19 q25 q32 q33 q34 1 1 0 1 rfl q28 (Tropic.X.NF.one q19) q31
                    have q36 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q30 rfl
                    have q37 := Tropic.X.NF.scale q19 q32 q15 q34 q34 0 1 0 0 rfl q27 q35 q36
                    have q40 := fun (q26 : ¬Tropic.Cmp q19 q20 q15 q25) => have q29 := (Tropic.X.D.small _ false _ false q25 _ (Tropic.X.NF.one q19) q26 :); have q38 := (Tropic.X.D.donePos _ _ _ _
                      (Tropic.X.D.scale _ _ _ _ _ _ _ _ q29 q31) q37 :); (Tropic.Op.scalePos q19 q15 1 0 (Tropic.Op.chain _ q15 _ 1 1 _ _ q27 q28) (Tropic.Step.of_zero q19 q15 true q38) :)
                    have q43 := fun (q41 : Tropic.Good q19 false false q15) => Tropic.Op.scalePos q19 q15 1 0 (Tropic.Op.chain _ q15 _ 1 1 _ _ q27 q28) (Tropic.Step.of_zero q19 q15 true q41)
                    have q46 := fun (q44 : ¬Tropic.Good q19 true false q15) => Tropic.Op.scalePos q19 q15 1 0 (Tropic.Op.chain _ q15 _ 1 1 _ _ q27 q28) (Tropic.Step.sign_cover _ _ q44)
                    have q47 := Tropic.X.D.good _ _ q25 _ _ q34 q37 (Classical.byContradiction q46)
                    have q48 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q30 rfl
                    have q49 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q47 q48) (Tropic.X.NF.one q19)
                    let q50 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q19) q4 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q19))
                    have q51 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q19) q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    let q52 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q19) q2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q19))
                    let q53 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q19) (⟨1, 0, 0⟩) q52
                    have q54 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q19) q53
                    have q55 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q51 q54
                    have q56 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q19 q2 q4) (Tropic.X.NF.atom q19 q2) (Tropic.X.NF.atom q19 q4) q55
                    have q57 := Tropic.X.D.good _ true q25 false _ _ q56 (Tropic.Op.minX q19 q2 q3)
                    let q58 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q19) q3 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q19))
                    let q59 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q19) (⟨1, 0, 0⟩) q58
                    have q60 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q19) q59
                    have q61 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q51 q60
                    have q62 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q19 q3 q4) (Tropic.X.NF.atom q19 q3) (Tropic.X.NF.atom q19 q4) q61
                    have q63 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q19) q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q64 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q19) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q19))
                    have q65 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q51 q63 q64
                    let q67 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q19) (⟨0, 1, 0⟩) q58
                    have q68 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q19) q67
                    have q69 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q51 q68
                    have q70 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q19) q67 q53
                    have q71 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q69 q70
                    have q73 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q43
                    have q75 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q19) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q19)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q76 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q75 q60
                    let q77 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q19) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q19))
                    let q78 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q19) q77 q59
                    have q79 := Tropic.X.NF.sub q19 q3 q25 q9 q59 q33 q78 (Tropic.Op.subRow q19 q3 q25) (Tropic.X.NF.atom q19 q3) (Tropic.X.NF.one q19) q76
                    have q80 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q19) q78
                    let q81 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q19) q10 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q19))
                    have q82 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q19) q81 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q83 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q82 q80
                    have q84 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q19 q9 q10) q79 (Tropic.X.NF.atom q19 q10) q83
                    have q86 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q75 q63 q64
                    let q87 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q19) (⟨0, 1, 0⟩) q81
                    let q88 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q19) q33 q67
                    let q89 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q19) (⟨1, 0, 0⟩) q81
                    have q90 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q19) q78 q87 q88 q89 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q19)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q19)) (@Cash.Proof.z (Hy ℝ)
                      (Tropic.X.NF.setup q19)) q86 q82 q64
                    let q92 := Tropic.Op.sub q19 q3 q2
                    have q93 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q19) q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q94 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q19) q59
                    let q95 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q19) (⟨0, 1, 0⟩) q52
                    have q96 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q19) q59 q95 q53 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q19)) q59 q93 q94
                    have q97 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q19 q3 q2) (Tropic.X.NF.atom q19 q3) (Tropic.X.NF.atom q19 q2) q96
                    have q98 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q19) q59 q95
                    have q99 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q19) q78 q95 q33 q59 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q19) q59 q95) q76 q98
                    have q100 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q19 q92 q25) q97 (Tropic.X.NF.one q19) q99
                    have q101 := Tropic.X.G.sub _ _ _ _ _ (XRTrop.hInt (mark R i)) (XRTrop.hInt (hfloor x)) (Tropic.Op.subRow q19 q3 q2)
                    have q104 := fun (q102 : Tropic.Good q19 true true q92) => Iff.mp (@Iff.refl _) qi1 (@Iff.mpr _ _ (@Tropic.Op.leSub q19 q3 q2) q102)
                    have q105 := Tropic.X.Gap.pos _ _ (Tropic.X.G.gap _ _ _ q101 rfl) q104
                    have q106 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q19) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q19)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q107 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q19) q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q108 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q106 q107 q64
                    have q109 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q19) q89 q95
                    let q110 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q19) q95 q89
                    have q111 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q19) q110
                    have q112 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q108 q109 q111
                    have q114 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q19) q81 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q115 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q19) q95 q89 q53 q87 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q19)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q19)) (@Cash.Proof.z (Hy ℝ)
                      (Tropic.X.NF.setup q19)) q93 q114 q64
                    have q116 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q19) q53
                    have q117 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q19) q53 q87 q89 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q19)) q53 q82 q116
                    let q118 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q19) q53 q87
                    have q119 := Tropic.X.NF.sub q19 q2 q10 q22 q53 q89 q118 (Tropic.Op.subRow q19 q2 q10) (Tropic.X.NF.atom q19 q2) (Tropic.X.NF.atom q19 q10) q117
                    have q121 := fun (q74 : ¬Tropic.Good q19 false false q22) => have q85 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q19 q2 q9 q74) :); have q91 := (Tropic.X.D.negate _ _ _ _ _
                      (Tropic.X.D.good _ _ q22 _ _ _ q84 q85) q90 :); have q113 := (Tropic.X.D.plus _ _ _ _ _ _ q91 (Tropic.X.D.good _ true q22 false _ _ q100 q105) q112 :); have q120 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minX q19 q2 q9)
                      (Tropic.X.D.doneNeg _ _ _ _ _ q113 q119 q115) :); (q74 q120 :)
                    have q123 := fun (q72 : Tropic.Cmp q19 q20 q25 q22) => Tropic.Step.cmp_link _ _ _ _ q72 q73 (Classical.byContradiction q121)
                    have q124 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q19) q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q125 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q124 q82 q64
                    have q126 := Tropic.X.D.negate q19 true q25 q118 q110 (Tropic.X.D.small _ true _ true _ _ q119 q123) q125
                    have q127 := Tropic.X.D.good _ true q25 false _ _ q84 (Tropic.Op.minY q19 q2 q9)
                    have q128 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q19) q95
                    have q129 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q19) q95 q89 q87 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q19)) q95 q114 q128
                    have q130 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q19) q78 q95
                    let q131 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q19) q78 q95
                    have q132 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q19) q78 q87 q110 q95 q131 q129 q130
                    have q133 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q19) q77
                    have q134 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q107 q133
                    have q135 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q19) q67 q53 q78 q95 q77 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q19)) q77 q134 q124 q133
                    have q139 := fun (q24 : ¬Tropic.Cmp q19 q20 q25 (Tropic.Op.sub q19 q3 q4)) => have q66 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q62 q24) q65 :); have q136 := (Tropic.X.D.plus q19 true q25
                      (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q19) q67 q53) q131 q77 (Tropic.X.D.plus _ _ _ _ _ _ q57 q66 q71) (Tropic.X.D.plus _ _ _ _ _ _ q126 q127 q132) q135 :); have q137 := (Tropic.X.D.doneNeg _ _ _ _ _ q136
                      (Tropic.X.NF.one q19) q75 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q43 (Tropic.Step.sign_zero _ _ q49 q137) :)
                    have q141 := fun (q23 : ¬Tropic.Good q19 false false (Tropic.Op.sub q19 q2 q4)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q139) q73 (Tropic.Op.minComp q19 q2 q3 q23)
                    have q142 := Tropic.X.D.good _ false q21 true _ _ q56 (Classical.byContradiction q141)
                    have q143 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q51 q124 q64
                    have q144 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q19) q87
                    have q145 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q19) q53 q87 q95 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q19)) q87 q93 q144
                    let q146 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q19) (⟨1, 0, 0⟩) q50
                    have q147 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q19) q146 q87
                    have q148 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q145 q147
                    have q150 := Tropic.Op.scaleMul _ _ _ _ _ _ (@Tropic.Op.flipMul q19 _ q32 q7 (@Tropic.Op.divRow q19 _ _)) q28
                    let q151 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q19) q5 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q19))
                    let q152 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q19) (⟨1, 0, 0⟩) q151
                    have q153 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q19) q152
                    have q154 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q107 q153
                    have q155 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q19 q5 q3) (Tropic.X.NF.atom q19 q5) (Tropic.X.NF.atom q19 q3) q154
                    have q156 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q19) q58
                    have q157 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q156 rfl
                    have q158 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q19) q151
                    have q159 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q158 rfl
                    let q160 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q19) (⟨0, 1, 1⟩) q58
                    let q161 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q19) (⟨1, 0, 1⟩) q151
                    have q162 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q19) q160 q161
                    have q163 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q157 q159 q162
                    let q164 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q19) q160 q161
                    have q165 := Tropic.X.NF.scale q19 (q5 - q3) q7 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q19) q67 q152) q164 1 1 0 1 (@Eq.refl Bool true) q150 q155 q163
                    have q166 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q19) q146 q160
                    let q167 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q19) q146 q160
                    have q168 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q19) q167 q161
                    have q169 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q166 q168
                    have q170 := Tropic.X.NF.add q19 q4 q7 q8 q146 q164 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q19) q167 q161) (@Eq.refl (Hy ℝ) q8) (Tropic.X.NF.atom q19 q4) q165 q169
                    have q171 := Tropic.Op.flipMul q19 q11 q32 q12 (Tropic.Op.divRow q19 q11 2)
                    have q172 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q108 q153
                    have q173 := Tropic.X.NF.sub q19 q5 q9 q11 q152 q78 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q19) q88 q152) (Tropic.Op.subRow q19 q5 q9) (Tropic.X.NF.atom q19 q5) q79 q172
                    have q174 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q19) q34 q160
                    have q175 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q31 q157 q174
                    let q176 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q19) q34 q160
                    have q177 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q19) q176 q161
                    have q178 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q175 q159 q177
                    let q179 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q19) q176 q161
                    have q180 := Tropic.X.NF.scale q19 q11 q12 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q19) q88 q152) q179 1 1 0 1 (@Eq.refl Bool true) (Tropic.Op.scaleMul _ _ _ _ _ _ q171 q28) q173 q178
                    have q181 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q19) q89 q161
                    let q182 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q19) q161 q89
                    have q183 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q19) q176 q182
                    have q184 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q181 q183
                    have q185 := Tropic.X.NF.add q19 q10 q12 q13 q89 q179 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q19) q176 q182) (@Eq.refl (Hy ℝ) q13) (Tropic.X.NF.atom q19 q10) q180 q184
                    have q186 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q19) q161
                    have q187 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q82 q186
                    have q188 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q19) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q19)) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                    have q189 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q19) q146
                    have q190 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q188 q189
                    have q191 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q190 q166
                    have q192 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q191 q187 q168
                    have q193 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q19 q8 q13) q170 q185 q192
                    have q194 := Tropic.X.NF.sub _ (Tropic.Step.zero q19) _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q19)) _ _ (Tropic.Op.negRow q19 q15) rfl q37 q188
                    have q195 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q19) q146 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q19) (⟨0, 1, 1⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q19)))
                    have q196 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q19) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q19) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q19) (⟨0, 1, 1⟩) (@Cash.Proof.eps (Hy ℝ)
                      (Tropic.X.NF.setup q19))) q146) q87
                    have q197 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q195 q196
                    have q198 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q19 q14 q16) q193 q194 q197
                    have q205 := fun (q1 : ¬q14 = q16) => have q200 := (fun (q17 : ¬Tropic.Cmp q19 q20 q21 q22) => have q149 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q142 q143)
                      (Tropic.X.D.small _ false _ false _ _ q119 q17) q148 :); have q199 := (@Iff.mpr _ (Tropic.Good q19 false false q21) (Tropic.Op.eqSub q19 q14 q16) (Tropic.X.D.donePos _ _ _ _ q149 q198) :); (q1 q199 :) :);
                      have q203 := (fun (q201 : Tropic.Good q19 false false q21) => q1 (@Iff.mpr _ _ (Tropic.Op.eqSub q19 q14 q16) q201) :);
                      (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q200) q203 (Classical.byContradiction q121) :)
                    exact Classical.byContradiction q205))

theorem pair (h : X.ZBox R.r) (Z : E.Ray) :
    X.pair Z = Scale.sum (fun i => (X.bend (spin G (R.mark i))).pair Z) := by
  have t := R.telescope (fun j => (X.bend (R.track j)).pair Z) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Ray.legal_pair J) (Plot.app (Plot.app (Ray.legal_bend J) (legal_auto X J)) (Plot.app (legal_track R J) a)))
                                                                     (legal_auto Z J))
  refine Eq.trans ?_ (t.trans ?_)
  · (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Flag.pair (X.val w) (Z.val w) = Flag.pair (Flag.rescore (X.val w) (track R R.r).run (track R R.r).mono (track R R.r).mod (track R R.r).legal) (Z.val w) - Flag.pair (Flag.rescore (X.val w) (track R
       (-R.r)).run (track R (-R.r)).mono (track R (-R.r)).mod (track R (-R.r)).legal) (Z.val w) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @id (∀ (w : NSA.Obj.El E.Ω), Flag.pair (X.val w) (Z.val w) = Flag.pair ((Ray.bend X (track R R.r)).val w) (Z.val w) - Flag.pair ((Ray.bend X (track R (-R.r))).val w) (Z.val w)) q0
        exact Stat.same (@Ray.stat_pair G κ C E X Z) (@Stat.sub G κ C E _ _ _ _ (@Ray.stat_pair G κ C E _ Z) (@Ray.stat_pair G κ C E _ Z)) q1)); intro w; 
                      (suffices q0 : ∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → (@And (@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor x)) x) (@And (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast
                         (-R.r)) x) (x ≤ hintCast R.r))) → x * y = (track R R.r).run x * y - (track R (-R.r)).run x * y from (by
                          set_option backward.isDefEq.respectTransparency false in
                          have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (Z.val w) (stageOf (X.val w) (Z.val w))
                          have q2 := @Stage.Eval.y G κ C (E.V w) (X.val w) (Z.val w) (stageOf (X.val w) (Z.val w))
                          have q3 := Stage.Eval.rescore q1 _ (@Curve.mono G (track R R.r)) (@Curve.mod G (track R R.r)) (@Curve.legal G (track R R.r))
                          have q4 := Stage.Eval.rescore q1 _ (@Curve.mono G (track R (-R.r))) (@Curve.mod G (track R (-R.r))) (@Curve.legal G (track R (-R.r)))
                          have q5 := Stage.Val.sub (Stage.Eval.pair q3 q2) (Stage.Eval.pair q4 q2)
                          have q6 := Stage.usingHyp _ (Stage.eq (Stage.Eval.pair q1 q2) q5) (@Stage.Two.hyp G κ C _ _ _ _ _ _ (@stage_ZOn G κ C _ _ _ _ _ _ q1 _ _)) (h w)
                          exact Stage.finish _ q6 q0))
    push_cast; rintro x _ _ _ ⟨_,a,b⟩
    rw [← sub_mul,R.track_ends x a b]
  · (suffices q0 : ∀ (i : NSA.Obj.El (Edge R)), Ray.pair (Ray.bend X (track R (mark R i))) Z - Ray.pair (Ray.bend X (track R (mark R i - 1))) Z = Ray.pair (Ray.bend X (spin G (mark R i))) Z from (by
        set_option backward.isDefEq.respectTransparency false in
        have q19 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Edge R)) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) X q1 :); have q5 := (Plot.app (@legal_track G p R q1) (Plot.app
          (@legal_mark G p R q1) q3) :); have q6 := (Plot.app (Plot.app (@Ray.legal_bend G κ C E q1) q4) q5 :); have q7 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) Z q1 :); have q8 := (Plot.app (Plot.app
          (@Ray.legal_pair G κ C E q1) q6) q7 :); have q11 := (fun (q9 : NSA.Obj.El q1.obj) => @instSubHy._proof_1 ℤ Int.instSub (mark R (q2 q9)) 1 :); have q12 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
          (Option Unit))) Transfer.Prog.empty q1 :); have q13 := (Transfer.Prog.plot_push _ (fun ρ => ℤ) q12 (Plot.app (@legal_mark G p R q1) q3) :); have q14 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℤ)) 1 q1 :);
          have q15 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q11 (Transfer.Prog.plot_push _ (fun ρ => ℤ) q13 q14) :); have q16 := (Plot.app (Plot.app (@Ray.legal_bend G κ C E q1) q4) (Plot.app (@legal_track G p R q1) q15) :);
          have q17 := (Plot.app (Plot.app (@Ray.legal_pair G κ C E q1) q16) q7 :); (Plot.app (Plot.app (@Scale.legal_sub G q1) q8) q17 :)
        have q20 := @legal_fun (NSA.Obj.El (Edge R)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Edge R)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Ray.pair
          (Ray.bend X (track R (mark R i))) Z - Ray.pair (Ray.bend X (track R (mark R i - 1))) Z) q19
        have q21 := @instSmallEdge G p R
        have q22 := @Scale.small_hFinite _ _ q21
        have q23 := @testable_sub _ (HFinset.pred (HFinset.univ (Edge R))) (@Scale.Small.testable _ _ q21)
        have q24 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q23
        have q25 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q21)
        have q26 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Edge R)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (Edge R)))) (fun i => Ray.pair (Ray.bend X (track R (mark R i))) Z - Ray.pair (Ray.bend X
          (track R (mark R i - 1))) Z) q20
        have q35 := fun (q27 : Probe) (q28 : NSA.Obj.El q27.obj → NSA.Obj.El (Edge R)) (q29 : Plot q28) => have q30 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) X q27 :); have q31 := (Plot.app (@legal_spin G q27) (Plot.app
          (@legal_mark G p R q27) q29) :); have q32 := (Plot.app (Plot.app (@Ray.legal_bend G κ C E q27) q30) q31 :); have q33 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) Z q27 :);
          (Plot.app (Plot.app (@Ray.legal_pair G κ C E q27) q32) q33 :)
        have q36 := @legal_fun (NSA.Obj.El (Edge R)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Edge R)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Ray.pair
          (Ray.bend X (spin G (mark R i))) Z) q35
        have q37 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Edge R)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (Edge R)))) (fun i => Ray.pair (Ray.bend X (spin G (mark R i))) Z) q36
        have q38 := @instSupportCount (Edge R) (HFinset.univ (Edge R))
        have q39 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q24 q25 _ q38
        have q40 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ q26 q37 True.intro q0)); intro i; 
                        (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Flag.pair (Flag.rescore (X.val w) (track R (mark R i)).run (track R (mark R i)).mono (track R (mark R i)).mod (track R (mark R i)).legal) (Z.val w) - Flag.pair (Flag.rescore
                           (X.val w) (track R (mark R i - 1)).run (track R (mark R i - 1)).mono (track R (mark R i - 1)).mod (track R (mark R i - 1)).legal) (Z.val w) = Flag.pair (Flag.rescore (X.val w) (spin G (mark R i)).run (spin G
                           (mark R i)).mono (spin G (mark R i)).mod (spin G (mark R i)).legal) (Z.val w) from (by
                            set_option backward.isDefEq.respectTransparency false in
                            have q1 := @Ray.stat_pair G κ C E (Ray.bend X (spin G (mark R i))) Z
                            have q2 := @id (∀ (w : NSA.Obj.El E.Ω), Flag.pair ((Ray.bend X (track R (mark R i))).val w) (Z.val w) - Flag.pair ((Ray.bend X (track R (mark R i - 1))).val w) (Z.val w) = Flag.pair ((Ray.bend X (spin G
                              (mark R i))).val w) (Z.val w)) q0
                            exact Stat.same (@Stat.sub G κ C E _ _ _ _ (@Ray.stat_pair G κ C E _ Z) (@Ray.stat_pair G κ C E _ Z)) q1 q2)); intro w; 
                                          (suffices q0 : ∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → (@And (@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor x)) x) (@And (@LE.le (NSA.Obj.El
                                             (fixed ℝ)) _ (hintCast (-R.r)) x) (x ≤ hintCast R.r))) → (track R (mark R i)).run x * y - (track R (mark R i - 1)).run x * y = (spin G (mark R i)).run x * y from (by
                                              set_option backward.isDefEq.respectTransparency false in
                                              have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (Z.val w) (stageOf (X.val w) (Z.val w))
                                              have q2 := Stage.Eval.rescore q1 _ (@Curve.mono G (track R (mark R i))) (@Curve.mod G (track R (mark R i))) (@Curve.legal G (track R (mark R i)))
                                              have q3 := @Stage.Eval.y G κ C (E.V w) (X.val w) (Z.val w) (stageOf (X.val w) (Z.val w))
                                              have q4 := Stage.Eval.rescore q1 _ (@Curve.mono G (track R (mark R i - 1))) (@Curve.mod G (track R (mark R i - 1))) (@Curve.legal G (track R (mark R i - 1)))
                                              have q5 := Stage.Val.sub (Stage.Eval.pair q2 q3) (Stage.Eval.pair q4 q3)
                                              have q6 := Stage.Eval.rescore q1 _ (@Curve.mono G (spin G (mark R i))) (@Curve.mod G (spin G (mark R i))) (@Curve.legal G (spin G (mark R i)))
                                              have q7 := Stage.usingHyp _ (Stage.eq q5 (Stage.Eval.pair q6 q3)) (@Stage.Two.hyp G κ C _ _ _ _ _ _ (@stage_ZOn G κ C _ _ _ _ _ _ q1 _ _)) (h w)
                                              exact Stage.finish _ q7 q0))
    rintro x _ _ _ ⟨a,_,_⟩
    rw [← sub_mul,R.track_step i x a]

def turn {n : ℕˢ} (i : HFin n) : HFin n := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin (delta% ρ.2)) (fun ρ => Fin (delta% (delta% ρ.1).2)) (fun ρ => Fin.rev (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin
  (delta% ρ.2)) (HFin n) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) i) (HFin n) (by
                                               (set_option backward.isDefEq.respectTransparency false in
                                                have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                                  (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q13 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2
                                                  (q6.run i))) (q8 : Rep q6.stage i q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage)
                                                  (Rep.reidx q3 q6) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ q7 q9 q8 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :);
                                                  have q12 := (@Transfer.Prog.fits q6.stage ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => Fin ρ.1.2) (fun ρ => Fin.rev ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2)
                                                  (HFin n) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) i) (HFin n) (fun i => ⟨⟨PUnit.unit, q2 (q6.run i)⟩, q7 i⟩) q10 q11 :);
                                                  (Transfer.doneBase q6.stage _ q12 :) :); (Transfer.discharge _ _ (HFin n) _ _ q5 q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q14 :)
                                                exact Transfer.doneClose _ _ q16))

theorem mark_turn (i : R.Edge) : R.mark (turn i) = 1 - R.mark i := by
  have c := R.count_val
  unfold mark
  (suffices q0 : ∀ (capture : ℕ) (capture_1 : ℤ), Nat.cast capture = Nat.cast 2 * capture_1 → ∀ (i : Fin capture), -capture_1 + Nat.cast (Fin.rev i).val + 1 = 1 - (-capture_1 + Nat.cast i.val + 1) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := count R
      have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q16 := -R.r
      let q17 : (Hy ℤ) := hnatCast (hval (turn i))
      have q21 := @hnatCast._proof_1 ℤ instNatCastInt (hval (turn i))
      let q29 := HFin q4
      have q38 := fun (q23 : ShelfModel.Stage) => have q36 := (fun (q24 : ShelfModel.Sample → ℕ) (q25 : Rep q23 q4 q24) => have q34 := (fun (q26 : Reidx q23) (q27 : (i : ShelfModel.Sample) → Fin (q24 (q26.run i)))
        (q28 : Rep q26.stage i q27) => have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q24 (q26.run i)) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx q25 q26) :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) q29 _ i _ q27 q30 q28 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q30 :); have q33 := (@Transfer.Prog.fits q26.stage
        ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => Fin ρ.1.2) (fun ρ => Fin.rev ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q29 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4) i) q29
        (fun i => ⟨⟨PUnit.unit, q24 (q26.run i)⟩, q27 i⟩) q31 q32 :); (Transfer.doneBase q26.stage _ q33 :) :); (Transfer.discharge _ _ q29 _ _ (@Transfer.Prog.rep_readType q23 _ _ _ _ (@Transfer.Prog.models_push q23
        (PUnit.{1}) _ _ _ q4 _ q24 (@Transfer.Prog.models_empty q23) q25)) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 Type ℕ) q36 :)
      let q49 := q16 + hnatCast (hval i)
      let q50 := q49 + 1
      have q52 := @instAddHy._proof_1 ℤ Int.instAdd q16 (hnatCast (hval i))
      have q73 := fun (q1 : ShelfModel.Stage) => have q71 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt q4) _ q7 :); have q69 := (fun (q5 : ShelfModel.Sample → ℤ) (q6 : Rep q1 R.r q5) => have q10 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℤ Int.instMul 2 R.r) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q5 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℤ _)) q6) :); have q67 := (fun
        (q11 : Reidx q1) (q12 : ∀ (i : ShelfModel.Sample), Nat.cast (q2 (q11.run i)) = Nat.cast 2 * q5 (q11.run i)) => have q65 := (fun (q13 : Reidx q11.stage) (q14 : (i : ShelfModel.Sample) → Fin (q2 (q11.run (q13.run i))))
        (q15 : Rep q13.stage i q14) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ R.r _ (fun i => q5 (q11.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q6 q11) q13) :);
        have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℤ Int.instNegInt R.r) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q16 _ (fun i => -q5 (q11.run (q13.run i)))
        (@Transfer.Prog.models_empty q13.stage) q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q11.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx
        (Rep.reidx q3 q11) q13) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) q29 _ i _ q14 q22 q15 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q39 :);
        have q41 := (@Transfer.Prog.models_push q13.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q29 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4) (turn i) (fun i => ⟨PUnit.unit, q2 (q11.run (q13.run i))⟩)
        (fun i => Fin.rev (q14 i)) q22 q40 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q4 (turn i)) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval (turn i)) _ (fun i => (Fin.rev
        (q14 i)).val) (@Transfer.Prog.models_empty q13.stage) q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q17 _ (fun i => Nat.cast (Fin.rev (q14 i)).val) q20 (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q43) :);
        have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℤ Int.instAdd q16 q17) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (q16 + q17) _ (fun i => -q5 (q11.run (q13.run i)) + Nat.cast
        (Fin.rev (q14 i)).val) (@Transfer.Prog.models_empty q13.stage) q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 1 _ (fun i => 1) q46 (@Transfer.tr_std q13.stage ℤ 1) :);
        have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℤ Int.instAdd (q16 + q17) 1) _ q47 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q13.stage)
        (@Transfer.tr_std q13.stage ℤ 1) :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q4 i) _ q39 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q14 i).val)
        (@Transfer.Prog.models_empty q13.stage) q53 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt (hval i)) _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast
        (hval i)) _ (fun i => Nat.cast (q14 i).val) q20 q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q49 _ (fun i => -q5 (q11.run (q13.run i)) + Nat.cast (q14 i).val) (@Transfer.Prog.models_empty q13.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q52 _ q56) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 1 _ (fun i => 1) q57 (@Transfer.tr_std q13.stage ℤ 1) :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℤ Int.instAdd q49 1) _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q50 _ (fun i => -q5 (q11.run (q13.run i)) + Nat.cast (q14 i).val + 1) q51 q59 :);
        have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℤ Int.instSub 1 q50) _ q60 :); have q63 := (fun (q62 : ShelfModel.Sample) => q0 _ _ (q12 (q13.run q62)) (q14 q62) :); have q64 := (Transfer.finish _ _
        (Transfer.tr_eq _ _ _ _ _ _ q48 q61) q63 :); (Transfer.doneBase q13.stage _ q64 :) :); (Transfer.discharge _ _ (Edge R) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ q4 q2 q3 q11))) q65 :) :); (Transfer.dischargeProof _ _ _ c _ (Transfer.tr_eq _ _ (hnatCast q4) _ _ _ q8 q10) q67 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℤ) q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q71 :)
      exact Transfer.doneClose _ _ q73); clear i c; intro capture capture c i); norm_num [Fin.val_rev] at c ⊢; omega

theorem sum_back (f : ℤˢ → G.R) (l : Legal f) :
    Scale.sum (fun i => f (R.mark i)) = Scale.sum (fun i => f (1 - R.mark i)) := by
  symm
  refine Scale.sum_bij turn (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => Fin ρ.1.2) (fun ρ => Fin.rev ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ =>
    Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (count R)) J) a)) (Function.Involutive.bijective ?_) (by exact fun I => plot_fun fun J r x a => Plot.app (l J) (Plot.app (legal_mark R J) a))
    (fun i => by rw [mark_turn])
  intro i; (suffices q0 : ∀ (capture : ℕ) (i : Fin capture), Fin.rev (Fin.rev i) = i from (by
               set_option backward.isDefEq.respectTransparency false in
               let q7 := HFin (count R)
               have q22 := fun (q8 : ShelfModel.Stage) => have q20 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q8 (count R) q9) => have q18 := (fun (q11 : Reidx q8) (q12 : (i : ShelfModel.Sample) → Fin (q9 (q11.run i)))
                 (q13 : Rep q11.stage (turn i) q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (count R) _ (fun i => q9 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q10 q11) :);
                 have q15 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) q7 _ (turn i) _ q12 q14 q13 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :); have q17 := (@Transfer.Prog.fits q11.stage
                 ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => Fin ρ.1.2) (fun ρ => Fin.rev ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty
                 (count R)) (turn i)) q7 (fun i => ⟨⟨PUnit.unit, q9 (q11.run i)⟩, q12 i⟩) q15 q16 :); (Transfer.doneBase q11.stage _ q17 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q8 _ _ _ _
                 (@Transfer.Prog.models_push q8 (PUnit.{1}) _ _ _ _ _ q9 (@Transfer.Prog.models_empty q8) q10)) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type ℕ) q20 :)
               have q38 := fun (q24 : ShelfModel.Stage) => have q36 := (fun (q25 : ShelfModel.Sample → ℕ) (q26 : Rep q24 (count R) q25) => have q34 := (fun (q27 : Reidx q24) (q28 : (i : ShelfModel.Sample) → Fin (q25 (q27.run i)))
                 (q29 : Rep q27.stage i q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (count R) _ (fun i => q25 (q27.run i)) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q26 q27) :);
                 have q31 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) q7 _ i _ q28 q30 q29 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q30 :); have q33 := (@Transfer.Prog.fits q27.stage
                 ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => Fin ρ.1.2) (fun ρ => Fin.rev ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty
                 (count R)) i) q7 (fun i => ⟨⟨PUnit.unit, q25 (q27.run i)⟩, q28 i⟩) q31 q32 :); (Transfer.doneBase q27.stage _ q33 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q24 _ _ _ _
                 (@Transfer.Prog.models_push q24 (PUnit.{1}) _ _ _ _ _ q25 (@Transfer.Prog.models_empty q24) q26)) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 Type ℕ) q36 :)
               have q50 := fun (q1 : ShelfModel.Stage) => have q48 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (count R) q2) => have q46 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i)))
                 (q6 : Rep q4.stage i q5) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (count R) _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                 have q39 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) q7 _ i _ q5 q23 q6 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q39 :); have q41 := (@Transfer.Prog.models_push q4.stage
                 ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (count R)) (turn i) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => Fin.rev (q5 i)) q23 q40 :);
                 have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q22) _ q41 :); have q44 := (fun (q43 : ShelfModel.Sample) => q0 (q2 (q4.run q43)) (q5 q43) :); have q45 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (turn
                 (turn i)) _ _ _ q42 q6) q44 :); (Transfer.doneBase q4.stage _ q45 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
                 (@Transfer.Prog.models_empty q1) q3)) q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q48 :)
               exact Transfer.doneClose _ _ q50); clear i; intro capture i); simp

set_option maxHeartbeats 4000000 in
theorem head_span (x y : ℝˢ) (_a : -(R.r:ℝˢ) ≤ x) (b : x ≤ R.r)
    (c : -(R.r:ℝˢ) ≤ y) (d : y ≤ R.r) :
    max (R.head R.r x - R.head R.r y) 0 - max (R.head (-R.r) x - R.head (-R.r) y) 0 =
      max (x-y) 0 := by
  dsimp [head,clip]
  push_cast; (set_option backward.isDefEq.respectTransparency false in
              let q2 : (Hy ℝ) := hintCast R.r
              let q3 := -q2
              let q4 := max q3 q2
              let q5 := min q2 q4
              let q6 := min x q5
              let q7 := min y q5
              let q8 := q6 - q7
              let q9 := max q8 0
              let q10 := max q3 (-hintCast R.r)
              let q11 := min q2 q10
              let q12 := min y q11
              let q13 := min x q11 - q12
              let q14 := max q13 0
              let q15 := q9 - q14
              let q16 := x - y
              let q17 := max q16 0
              have q19 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
              let q20 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q19 }
              let q21 := Tropic.Step.two q20
              let q22 := Tropic.Step.zero q20
              let q23 := Tropic.Op.sub q20 q9 q22
              let q24 := Tropic.Op.sub q20 q17 q22
              let q25 := Tropic.Op.sub q20 x q6
              let q26 := Tropic.Op.sub q20 y q7
              let q27 := Tropic.Op.sub q20 q9 q8
              let q28 := Tropic.Op.sub q20 q17 q16
              let q29 := Tropic.Op.sub q20 q2 q5
              let q30 := Tropic.Op.sub q20 y q2
              let q31 := Tropic.Op.sub q20 q14 q22
              let q32 := Tropic.Op.sub q20 q15 q17
              let q33 := Tropic.Op.sub q20 q3 y
              let q34 := Tropic.Op.sub q20 x q2
              let q35 : (Tropic.Basis q20) := { base := 35, env := Tropic.fork q20 20 (Tropic.fork q20 9 (Tropic.fork q20 4 (Tropic.fork q20 1 (Tropic.fork q20 0 (fun h => q25) fun h => q6) (Tropic.fork q20 2 (fun h => x) (Tropic.fork q20 3
                                                  (fun h => q26) fun h => q7))) (Tropic.fork q20 6 (Tropic.fork q20 5 (fun h => y) fun h => q8) (Tropic.fork q20 7 (fun h => q27) (Tropic.fork q20 8 (fun h => q9) fun h => q23))))
                                                  (Tropic.fork q20 14 (Tropic.fork q20 11 (Tropic.fork q20 10 (fun h => q22) fun h => q16) (Tropic.fork q20 12 (fun h => q28) (Tropic.fork q20 13 (fun h => q17) fun h => q24)))
                                                  (Tropic.fork q20 17 (Tropic.fork q20 15 (fun h => q29) (Tropic.fork q20 16 (fun h => q5) fun h => q2)) (Tropic.fork q20 18 (fun h => Tropic.Op.sub q20 q5 q7) (Tropic.fork q20 19 (fun h =>
                                                  q30) fun h => Tropic.Op.sub q20 q4 q2))))) (Tropic.fork q20 30 (Tropic.fork q20 25 (Tropic.fork q20 22 (Tropic.fork q20 21 (fun h => q4) fun h => Tropic.Op.sub q20 q4 q5) (Tropic.fork q20 23
                (fun h => q31) (Tropic.fork q20 24 (fun h => q14) fun h => q15))) (Tropic.fork q20 27 (Tropic.fork q20 26 (fun h => q32) fun h => Tropic.Op.sub q20 q10 q3) (Tropic.fork q20 28 (fun h => q3) (Tropic.fork q20 29 (fun h => q10)
                fun h => Tropic.Op.sub q20 q10 q11)))) (Tropic.fork q20 35 (Tropic.fork q20 32 (Tropic.fork q20 31 (fun h => q11) fun h => Tropic.Op.sub q20 q11 (min x q11)) (Tropic.fork q20 33 (fun h => min x q11) (Tropic.fork q20 34
                (fun h => Tropic.Op.sub q20 y q12) fun h => q12))) (Tropic.fork q20 38 (Tropic.fork q20 36 (fun h => q13) (Tropic.fork q20 37 (fun h => Tropic.Op.sub q20 q14 q13) fun h => q33)) (Tropic.fork q20 39 (fun h =>
                Tropic.Op.sub q20 q11 q12) (Tropic.fork q20 40 (fun h => Tropic.Op.sub q20 q5 q6) fun h => q34))))) }
              have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q20 q35 0 q25 35 rfl rfl) _ _ (Tropic.spot_intro q20 q35 1 q6 35 rfl rfl) _ _ (Tropic.spot_intro q20 q35 2 x 35 rfl rfl) (Tropic.Op.subRow q20 x q6)
              have q37 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q20 q35 3 q26 35 rfl rfl) _ _ (Tropic.spot_intro q20 q35 4 q7 35 rfl rfl) _ _ (Tropic.spot_intro q20 q35 5 y 35 rfl rfl) (Tropic.Op.subRow q20 y q7)
              have q38 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q36) _ q37
              have q39 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q20 q35 7 q27 35 rfl rfl) _ _ (Tropic.spot_intro q20 q35 6 q8 35 rfl rfl) _ _ (Tropic.spot_intro q20 q35 8 q9 35 rfl rfl) (Tropic.Op.subRow q20 q9 q8)
              have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q20 q35 _ (@Tropic.Lin.radd q20 q35 q8 _ (@Tropic.spot_intro q20 q35 6 q8 35 rfl rfl) q7 _ (Tropic.spot_intro q20 q35 4 q7 35 rfl rfl) q6 _
                (Tropic.spot_intro q20 q35 1 q6 35 rfl rfl) (@Tropic.Op.subRow q20 q6 q7))) _ q39
              have q41 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q20 q35 11 q16 35 rfl rfl) _ _ (Tropic.spot_intro q20 q35 5 y 35 rfl rfl) _ _ (Tropic.spot_intro q20 q35 2 x 35 rfl rfl) (Tropic.Op.subRow q20 x y)
              have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q20 q35 _ (@Tropic.Lin.radd q20 q35 q23 _ (@Tropic.spot_intro q20 q35 9 q23 35 rfl rfl) q22 _ (@Tropic.spot_intro q20 q35 10 q22 35 rfl rfl) q9 _
                (Tropic.spot_intro q20 q35 8 q9 35 rfl rfl) (@Tropic.Op.subRow q20 q9 q22))) _ q41
              have q43 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q20 q35 14 q24 35 rfl rfl) _ _ (Tropic.spot_intro q20 q35 10 q22 35 rfl rfl) _ _ (Tropic.spot_intro q20 q35 13 q17 35 rfl rfl) (Tropic.Op.subRow q20 q17 q22)
              have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q20 q35 _ (@Tropic.Lin.radd q20 q35 q28 _ (@Tropic.spot_intro q20 q35 12 q28 35 rfl rfl) q16 _ (Tropic.spot_intro q20 q35 11 q16 35 rfl rfl) q17 _
                (@Tropic.spot_intro q20 q35 13 q17 35 rfl rfl) (@Tropic.Op.subRow q20 q17 q16))) _ q43
              have q45 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q38 _ q40) _ (Tropic.Lin.rzPlus _ _ _ q42 _ q44)
              have q46 := Tropic.Lin.ofGood _ _ true q23 false _ _ (Tropic.spot_intro q20 q35 0 q25 35 rfl rfl) (Tropic.Op.minX q20 x q5)
              have q48 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q20 q35 _ (@Tropic.Lin.radd q20 q35 _ _ (@Tropic.spot_intro q20 q35 20 _ 35 rfl rfl) q2 _ (@Tropic.spot_intro q20 q35 17 q2 35 rfl rfl) q4 _
                (@Tropic.spot_intro q20 q35 21 q4 35 rfl rfl) (@Tropic.Op.subRow q20 q4 q2))) _ (@Tropic.Lin.radd q20 q35 _ _ (@Tropic.spot_intro q20 q35 22 _ 35 rfl rfl) q5 _ (@Tropic.spot_intro q20 q35 16 q5 35 rfl rfl) q4 _
                (@Tropic.spot_intro q20 q35 21 q4 35 rfl rfl) (@Tropic.Op.subRow q20 q4 q5))
              have q49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q20 q35 _ q37) _ (@Tropic.Lin.rzPlus q20 q35 _ (@Tropic.Lin.radd q20 q35 _ _ (@Tropic.spot_intro q20 q35 18 _ 35 rfl rfl) q7 _
                (Tropic.spot_intro q20 q35 4 q7 35 rfl rfl) q5 _ (@Tropic.spot_intro q20 q35 16 q5 35 rfl rfl) (@Tropic.Op.subRow q20 q5 q7)) _ (@Tropic.Lin.radd q20 q35 q30 _ (@Tropic.spot_intro q20 q35 19 q30 35 rfl rfl) q2 _
                (@Tropic.spot_intro q20 q35 17 q2 35 rfl rfl) y _ (Tropic.spot_intro q20 q35 5 y 35 rfl rfl) (@Tropic.Op.subRow q20 y q2)))
              have q50 := Tropic.Lin.ofZero _ _ true q26 _ (Tropic.Lin.rzPlus _ _ _ q48 _ q49)
              have q51 := Tropic.Lin.ofGood _ _ true q26 false _ _ (@Tropic.spot_intro q20 q35 20 _ 35 rfl rfl) (Tropic.Op.maxY q20 q3 q2)
              have q52 := Tropic.Lin.plus _ _ _ _ _ q50 (Tropic.Pack.spot (Nat.pow 35 20)) q51
              have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q20 q35 _ (@Tropic.Lin.radd q20 q35 q29 _ (@Tropic.spot_intro q20 q35 15 q29 35 rfl rfl) q5 _ (@Tropic.spot_intro q20 q35 16 q5 35 rfl rfl) q2 _
                (@Tropic.spot_intro q20 q35 17 q2 35 rfl rfl) (@Tropic.Op.subRow q20 q2 q5)) _ (@Tropic.Lin.rzNeg q20 q35 _ q37)) _ (@Tropic.Lin.rzPlus q20 q35 _ (@Tropic.Lin.radd q20 q35 _ _
                (@Tropic.spot_intro q20 q35 18 _ 35 rfl rfl) q7 _ (Tropic.spot_intro q20 q35 4 q7 35 rfl rfl) q5 _ (@Tropic.spot_intro q20 q35 16 q5 35 rfl rfl) (@Tropic.Op.subRow q20 q5 q7)) _ (@Tropic.Lin.radd q20 q35 q30 _
                (@Tropic.spot_intro q20 q35 19 q30 35 rfl rfl) q2 _ (@Tropic.spot_intro q20 q35 17 q2 35 rfl rfl) y _ (Tropic.spot_intro q20 q35 5 y 35 rfl rfl) (@Tropic.Op.subRow q20 y q2)))
              have q57 := @Iff.mp _ (Tropic.Good q20 true true q30) (Tropic.Op.leSub q20 y q2) d
              have q58 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (Tropic.spot_intro q20 q35 19 q30 35 rfl rfl) q57
              have q59 := Tropic.spot_intro q20 q35 18 (Tropic.Op.sub q20 q5 q7) 35 rfl rfl
              have q72 := fun (q47 : ¬Tropic.Good q20 false false q26) => have q60 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q20 y q5 q47) :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 35 18))) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q59 q60) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))) q58 :); have q64 := (fun (q62 : Tropic.Good q20 true true q26) => have q63 := (Tropic.Step.sign_zero _ _
                (Tropic.Op.minX q20 y q5) q62 :); (q47 q63 :) :); have q66 := (fun (q53 : ¬Tropic.Cmp q20 q21 q26 q29) => have q55 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q20 q35 15 q29 35 rfl rfl) q53 :);
                have q56 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q26 _ q54) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))) q55 :); (Tropic.Lin.finish q20 q35 true q26 true (Tropic.Pack.spot (Nat.pow 35 3))
                (Tropic.spot_intro q20 q35 3 q26 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 16)))
                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 35 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 18)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16)))) (Tropic.Pack.plus
                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15)))) (Tropic.Pack.plus
                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))))) (Tropic.Lin.plus _ _ _ _ _ q56 _ q61) 0 (@Tropic.checked q20 q35 _ 35 rfl rfl) q64 :) :);
                have q67 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q66) q47 :); have q68 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q20 q2 q4 q67) :); have q69 := (Tropic.Lin.ofGood _ _ _ q26 _ _ _
                (@Tropic.spot_intro q20 q35 22 _ 35 rfl rfl) q68 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 22))) q69 _ q61 :);
                (Tropic.Lin.finish q20 q35 true q26 true (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.spot_intro q20 q35 3 q26 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 20)) (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 35 22)) (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 21))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3))
                   (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 18)) (Tropic.Pack.spot (Nat.pow 35 4)))
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5)))))))
                   (Tropic.Pack.spot (Nat.pow 35 20))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 22))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 35 19)))))) (Tropic.Lin.plus _ _ _ _ _ q52 _ q70) 0 (@Tropic.checked q20 q35 _ 35 rfl rfl) q64 :)
              have q73 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q72)
              have q74 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro q20 q35 3 q26 35 rfl rfl) q73
              have q75 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 0)) q46 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) q74
              have q76 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q23 _ q45) _ q75
              have q78 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q20 q35 _ q36 _ (@Tropic.Lin.rzNeg q20 q35 _ q37)) _ (@Tropic.Lin.rzPlus q20 q35 _ (@Tropic.Lin.radd q20 q35 q8 _ (Tropic.spot_intro q20 q35 6 q8 35 rfl rfl) q7 _
                (Tropic.spot_intro q20 q35 4 q7 35 rfl rfl) q6 _ (Tropic.spot_intro q20 q35 1 q6 35 rfl rfl) (@Tropic.Op.subRow q20 q6 q7)) _ (@Tropic.Lin.rzNeg q20 q35 _ q39))
              have q79 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q20 q35 _ (@Tropic.Lin.radd q20 q35 q23 _ (@Tropic.spot_intro q20 q35 9 q23 35 rfl rfl) q22 _ (Tropic.spot_intro q20 q35 10 q22 35 rfl rfl) q9 _
                (Tropic.spot_intro q20 q35 8 q9 35 rfl rfl) (@Tropic.Op.subRow q20 q9 q22)) _ (@Tropic.Lin.rzNeg q20 q35 _ q41)) _ (@Tropic.Lin.rzPlus q20 q35 _ (@Tropic.Lin.radd q20 q35 q28 _
                (@Tropic.spot_intro q20 q35 12 q28 35 rfl rfl) q16 _ (Tropic.spot_intro q20 q35 11 q16 35 rfl rfl) q17 _ (Tropic.spot_intro q20 q35 13 q17 35 rfl rfl) (@Tropic.Op.subRow q20 q17 q16)) _ (@Tropic.Lin.rzNeg q20 q35 _ q43))
              have q80 := Tropic.Lin.ofZero _ _ true q27 _ (Tropic.Lin.rzPlus _ _ _ q78 _ q79)
              have q82 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q36) _ (@Tropic.Lin.rzPlus q20 q35 _ (@Tropic.Lin.radd q20 q35 _ _ (@Tropic.spot_intro q20 q35 40 _ 35 rfl rfl) q6 _ (Tropic.spot_intro q20 q35 1 q6 35 rfl rfl) q5 _
                (@Tropic.spot_intro q20 q35 16 q5 35 rfl rfl) (@Tropic.Op.subRow q20 q5 q6)) _ (@Tropic.Lin.radd q20 q35 q34 _ (@Tropic.spot_intro q20 q35 41 q34 35 rfl rfl) q2 _ (@Tropic.spot_intro q20 q35 17 q2 35 rfl rfl) x _
                (Tropic.spot_intro q20 q35 2 x 35 rfl rfl) (@Tropic.Op.subRow q20 x q2)))
              have q83 := Tropic.Lin.ofZero _ _ true q25 _ (Tropic.Lin.rzPlus _ _ _ q48 _ q82)
              have q84 := Tropic.Lin.ofGood _ _ true q25 false _ _ (@Tropic.spot_intro q20 q35 20 _ 35 rfl rfl) (Tropic.Op.maxY q20 q3 q2)
              have q85 := Tropic.Lin.plus _ _ _ _ _ q83 (Tropic.Pack.spot (Nat.pow 35 20)) q84
              have q87 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q20 q35 _ (@Tropic.Lin.radd q20 q35 q29 _ (Tropic.spot_intro q20 q35 15 q29 35 rfl rfl) q5 _ (@Tropic.spot_intro q20 q35 16 q5 35 rfl rfl) q2 _
                (@Tropic.spot_intro q20 q35 17 q2 35 rfl rfl) (@Tropic.Op.subRow q20 q2 q5)) _ (Tropic.Lin.rzNeg _ _ _ q36)) _ (@Tropic.Lin.rzPlus q20 q35 _ (@Tropic.Lin.radd q20 q35 _ _ (@Tropic.spot_intro q20 q35 40 _ 35 rfl rfl) q6 _
                (Tropic.spot_intro q20 q35 1 q6 35 rfl rfl) q5 _ (@Tropic.spot_intro q20 q35 16 q5 35 rfl rfl) (@Tropic.Op.subRow q20 q5 q6)) _ (@Tropic.Lin.radd q20 q35 q34 _ (@Tropic.spot_intro q20 q35 41 q34 35 rfl rfl) q2 _
                (@Tropic.spot_intro q20 q35 17 q2 35 rfl rfl) x _ (Tropic.spot_intro q20 q35 2 x 35 rfl rfl) (@Tropic.Op.subRow q20 x q2)))
              have q90 := @Iff.mp _ (Tropic.Good q20 true true q34) (Tropic.Op.leSub q20 x q2) b
              have q91 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q20 q35 41 q34 35 rfl rfl) q90
              have q92 := Tropic.spot_intro q20 q35 40 (Tropic.Op.sub q20 q5 q6) 35 rfl rfl
              have q105 := fun (q81 : ¬Tropic.Good q20 false false q25) => have q93 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q20 x q5 q81) :); have q94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 35 40))) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q92 q93) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 41))) q91 :); have q97 := (fun (q95 : Tropic.Good q20 true true q25) => have q96 := (Tropic.Step.sign_zero _ _
                (Tropic.Op.minX q20 x q5) q95 :); (q81 q96 :) :); have q99 := (fun (q86 : ¬Tropic.Cmp q20 q21 q25 q29) => have q88 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q20 q35 15 q29 35 rfl rfl) q86 :);
                have q89 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q25 _ q87) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))) q88 :); (Tropic.Lin.finish q20 q35 true q25 true (Tropic.Pack.spot (Nat.pow 35 0))
                (Tropic.spot_intro q20 q35 0 q25 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 16)))
                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 35 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 40)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16)))) (Tropic.Pack.plus
                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 41)) (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15)))) (Tropic.Pack.plus
                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 41))))) (Tropic.Lin.plus _ _ _ _ _ q89 _ q94) 0 (@Tropic.checked q20 q35 _ 35 rfl rfl) q97 :) :);
                have q100 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q99) q81 :); have q101 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q20 q2 q4 q100) :); have q102 := (Tropic.Lin.ofGood _ _ _ q25 _ _ _
                (@Tropic.spot_intro q20 q35 22 _ 35 rfl rfl) q101 :); have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 22))) q102 _ q94 :);
                (Tropic.Lin.finish q20 q35 true q25 true (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.spot_intro q20 q35 0 q25 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 20)) (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 35 22)) (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 21))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0))
                   (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 40)) (Tropic.Pack.spot (Nat.pow 35 1)))
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 41)) (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))))))
                   (Tropic.Pack.spot (Nat.pow 35 20))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 22))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 40))) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 35 41)))))) (Tropic.Lin.plus _ _ _ _ _ q85 _ q103) 0 (@Tropic.checked q20 q35 _ 35 rfl rfl) q97 :)
              have q106 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q105)
              have q107 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q20 q35 0 q25 35 rfl rfl) q106
              have q108 := Tropic.Lin.ofGood _ _ true q27 false _ _ (Tropic.spot_intro q20 q35 3 q26 35 rfl rfl) (Tropic.Op.minX q20 y q5)
              have q109 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) q107 (Tropic.Pack.spot (Nat.pow 35 3)) q108
              have q114 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q20 q35 23 q31 35 rfl rfl) _ _ (Tropic.spot_intro q20 q35 10 q22 35 rfl rfl) _ _ (Tropic.spot_intro q20 q35 24 q14 35 rfl rfl) (Tropic.Op.subRow q20 q14 q22)
              have q115 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q20 q35 _ (@Tropic.Lin.radd q20 q35 q23 _ (Tropic.spot_intro q20 q35 9 q23 35 rfl rfl) q22 _ (Tropic.spot_intro q20 q35 10 q22 35 rfl rfl) q9 _
                (Tropic.spot_intro q20 q35 8 q9 35 rfl rfl) (@Tropic.Op.subRow q20 q9 q22))) _ q114
              have q116 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q20 q35 25 q15 35 rfl rfl) _ _ (Tropic.spot_intro q20 q35 24 q14 35 rfl rfl) _ _ (Tropic.spot_intro q20 q35 8 q9 35 rfl rfl) (Tropic.Op.subRow q20 q9 q14)
              have q117 := Tropic.Lin.rzPlus _ _ _ q116 _ (@Tropic.Lin.rzPlus q20 q35 _ q43 _ (@Tropic.Lin.radd q20 q35 q32 _ (Tropic.spot_intro q20 q35 26 q32 35 rfl rfl) q17 _ (Tropic.spot_intro q20 q35 13 q17 35 rfl rfl) q15 _
                (Tropic.spot_intro q20 q35 25 q15 35 rfl rfl) (@Tropic.Op.subRow q20 q15 q17)))
              have q118 := Tropic.Lin.ofZero _ _ false q32 _ (Tropic.Lin.rzPlus _ _ _ q115 _ q117)
              have q119 := Tropic.Lin.ofGood _ _ false q32 true _ _ (Tropic.spot_intro q20 q35 10 q22 35 rfl rfl) rfl
              have q120 := Tropic.Lin.plus _ _ _ _ _ q118 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))) q119
              have q130 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q20 q35 _ (@Tropic.Lin.radd q20 q35 _ _ (@Tropic.spot_intro q20 q35 32 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q20 q35 33 _ 35 rfl rfl) q11 _
                (@Tropic.spot_intro q20 q35 31 q11 35 rfl rfl) (@Tropic.Op.subRow q20 q11 _))) _ (@Tropic.Lin.radd q20 q35 _ _ (@Tropic.spot_intro q20 q35 39 _ 35 rfl rfl) q12 _ (@Tropic.spot_intro q20 q35 35 q12 35 rfl rfl) q11 _
                (@Tropic.spot_intro q20 q35 31 q11 35 rfl rfl) (@Tropic.Op.subRow q20 q11 q12))
              have q131 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q20 q35 _ (@Tropic.Lin.radd q20 q35 q13 _ (@Tropic.spot_intro q20 q35 36 q13 35 rfl rfl) q12 _ (@Tropic.spot_intro q20 q35 35 q12 35 rfl rfl) _ _
                (@Tropic.spot_intro q20 q35 33 _ 35 rfl rfl) (@Tropic.Op.subRow q20 _ q12))) _ (@Tropic.Lin.rzPlus q20 q35 _ (@Tropic.Lin.radd q20 q35 _ _ (@Tropic.spot_intro q20 q35 37 _ 35 rfl rfl) q13 _
                (@Tropic.spot_intro q20 q35 36 q13 35 rfl rfl) q14 _ (Tropic.spot_intro q20 q35 24 q14 35 rfl rfl) (@Tropic.Op.subRow q20 q14 q13)) _ (@Tropic.Lin.rzNeg q20 q35 _ q114))
              have q132 := Tropic.Lin.ofZero _ _ true q31 _ (Tropic.Lin.rzPlus _ _ _ q130 _ q131)
              have q133 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q22)
              have q134 := Tropic.Lin.ofGood _ _ _ q31 _ _ _ (Tropic.spot_intro q20 q35 10 q22 35 rfl rfl) q133
              have q135 := Tropic.Lin.plus _ _ _ _ _ q132 (Tropic.Pack.spot (Nat.pow 35 10)) q134
              have q137 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q20 q35 _ _ (@Tropic.spot_intro q20 q35 27 _ 35 rfl rfl) q3 _ (@Tropic.spot_intro q20 q35 28 q3 35 rfl rfl) q10 _ (@Tropic.spot_intro q20 q35 29 q10 35 rfl rfl)
                (@Tropic.Op.subRow q20 q10 q3)) _ (@Tropic.Lin.rzNeg q20 q35 _ (@Tropic.Lin.radd q20 q35 _ _ (@Tropic.spot_intro q20 q35 30 _ 35 rfl rfl) q11 _ (@Tropic.spot_intro q20 q35 31 q11 35 rfl rfl) q10 _
                (@Tropic.spot_intro q20 q35 29 q10 35 rfl rfl) (@Tropic.Op.subRow q20 q10 q11)))
              have q138 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q20 q35 _ (@Tropic.Lin.radd q20 q35 _ _ (@Tropic.spot_intro q20 q35 32 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q20 q35 33 _ 35 rfl rfl) q11 _
                (@Tropic.spot_intro q20 q35 31 q11 35 rfl rfl) (@Tropic.Op.subRow q20 q11 _))) _ (@Tropic.Lin.radd q20 q35 _ _ (@Tropic.spot_intro q20 q35 34 _ 35 rfl rfl) q12 _ (@Tropic.spot_intro q20 q35 35 q12 35 rfl rfl) y _
                (Tropic.spot_intro q20 q35 5 y 35 rfl rfl) (@Tropic.Op.subRow q20 y q12))
              have q139 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q20 q35 _ (@Tropic.Lin.radd q20 q35 q13 _ (@Tropic.spot_intro q20 q35 36 q13 35 rfl rfl) q12 _ (@Tropic.spot_intro q20 q35 35 q12 35 rfl rfl) _ _
                (@Tropic.spot_intro q20 q35 33 _ 35 rfl rfl) (@Tropic.Op.subRow q20 _ q12))) _ (@Tropic.Lin.radd q20 q35 _ _ (@Tropic.spot_intro q20 q35 37 _ 35 rfl rfl) q13 _ (@Tropic.spot_intro q20 q35 36 q13 35 rfl rfl) q14 _
                (Tropic.spot_intro q20 q35 24 q14 35 rfl rfl) (@Tropic.Op.subRow q20 q14 q13))
              have q140 := Tropic.Lin.rzPlus _ _ _ q139 _ (@Tropic.Lin.rzPlus q20 q35 _ (@Tropic.Lin.rzNeg q20 q35 _ q114) _ (@Tropic.Lin.radd q20 q35 q33 _ (@Tropic.spot_intro q20 q35 38 q33 35 rfl rfl) y _
                (Tropic.spot_intro q20 q35 5 y 35 rfl rfl) q3 _ (@Tropic.spot_intro q20 q35 28 q3 35 rfl rfl) (@Tropic.Op.subRow q20 q3 y)))
              have q141 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q137 _ q138) _ q140
              have q142 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q31 _ q141) (Tropic.Pack.spot (Nat.pow 35 10)) q134
              have q144 := fun (q143 : ¬Tropic.Good q20 false false (Tropic.Op.sub q20 q10 q3)) => q143 (Tropic.Op.maxComp q20 q3 q3 q143)
              have q145 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q144)
              have q146 := Tropic.Lin.ofGood _ _ _ q31 _ _ _ (@Tropic.spot_intro q20 q35 27 _ 35 rfl rfl) q145
              have q147 := Tropic.Lin.ofGood _ _ true q31 false _ _ (@Tropic.spot_intro q20 q35 30 _ 35 rfl rfl) (Tropic.Op.minY q20 q2 q10)
              have q148 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 27))) q146 (Tropic.Pack.spot (Nat.pow 35 30)) q147
              have q149 := Tropic.Lin.ofGood _ _ true q31 false _ _ (@Tropic.spot_intro q20 q35 32 _ 35 rfl rfl) (Tropic.Op.minY q20 x q11)
              have q156 := @Iff.mp _ (Tropic.Good q20 true true q33) (Tropic.Op.leSub q20 q3 y) c
              have q157 := Tropic.Lin.ofGood _ _ _ q31 _ _ _ (Tropic.spot_intro q20 q35 38 q33 35 rfl rfl) q156
              have q171 := fun (q129 : ¬Tropic.Good q20 false false q31) => have q153 := (fun (q152 : ¬Tropic.Good q20 false false (Tropic.Op.sub q20 q14 q13)) => q129 (Tropic.Op.maxComp q20 q13 q22 q152) :);
                have q154 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q153) :); have q155 := (Tropic.Lin.ofGood _ _ _ q31 _ _ _ (@Tropic.spot_intro q20 q35 37 _ 35 rfl rfl) q154 :);
                have q158 := (Tropic.Lin.plus q20 q35 true q31 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 37))) q155 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 38))) q157 :); have q162 := (fun
                (q160 : Tropic.Good q20 true true q31) => have q161 := (Tropic.Step.sign_zero _ q31 (Tropic.Op.maxY q20 q13 q22) q160 :); (q129 q161 :) :); have q164 := (fun (q136 : ¬Tropic.Cmp q20 q21 q31 (Tropic.Op.sub q20 y q12)) =>
                have q150 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q20 q35 34 _ 35 rfl rfl) q136 :); have q151 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 32)) q149 (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 35 34))) q150 :); have q159 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q142 _ q148) _ (Tropic.Lin.plus _ _ _ _ _ q151 _ q158) :); (Tropic.Lin.finish q20 q35 true q31 true (Tropic.Pack.spot
                (Nat.pow 35 23)) (Tropic.spot_intro q20 q35 23 q31 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                (Nat.pow 35 27)) (Tropic.Pack.spot (Nat.pow 35 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 29)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 30)) (Tropic.Pack.spot
                (Nat.pow 35 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 29)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 32)) (Tropic.Pack.spot (Nat.pow 35 33)))
                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 31))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 34)) (Tropic.Pack.spot (Nat.pow 35 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))))))
                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 36)) (Tropic.Pack.spot (Nat.pow 35 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 33)))))
                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 37)) (Tropic.Pack.spot (Nat.pow 35 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 24))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 24))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 38))
                (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 28))))))) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 27))) (Tropic.Pack.spot
                (Nat.pow 35 30)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 32)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 34)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 37)))
                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 38)))))) q159 0 (@Tropic.checked q20 q35 _ 35 rfl rfl) q162 :) :); have q165 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q164) q129 :);
                have q166 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q20 y q11 q165) :); have q167 := (Tropic.Lin.ofGood _ _ _ q31 _ _ _ (@Tropic.spot_intro q20 q35 39 _ 35 rfl rfl) q166 :); have q168 := (Tropic.Lin.plus _ _ _ _
                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 39))) q167 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 37))) q155 :); have q169 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 32)) q149 _ q168 :);
                (Tropic.Lin.finish q20 q35 true q31 true (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.spot_intro q20 q35 23 q31 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 32)) (Tropic.Pack.spot (Nat.pow 35 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 31))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 35 39)) (Tropic.Pack.spot (Nat.pow 35 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 31))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 36))
                   (Tropic.Pack.spot (Nat.pow 35 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 33))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 37)) (Tropic.Pack.spot (Nat.pow 35 36)))
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 24)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 35 24)))))))) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 32)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 39))) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 35 37)))))) (Tropic.Lin.plus _ _ _ _ _ q135 _ q169) 0 (@Tropic.checked q20 q35 _ 35 rfl rfl) q162 :)
              have q184 := Tropic.Lin.ofGood _ _ true q27 false _ _ (Tropic.spot_intro q20 q35 14 q24 35 rfl rfl) (Tropic.Op.maxY q20 q16 q22)
              have q195 := Tropic.Lin.ofGood _ _ true q23 false _ _ (Tropic.spot_intro q20 q35 12 q28 35 rfl rfl) (Tropic.Op.maxX q20 q16 q22)
              have q204 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q20 q35 _ q41) _ (@Tropic.Lin.rzPlus q20 q35 _ (@Tropic.Lin.radd q20 q35 q28 _ (Tropic.spot_intro q20 q35 12 q28 35 rfl rfl) q16 _
                (Tropic.spot_intro q20 q35 11 q16 35 rfl rfl) q17 _ (Tropic.spot_intro q20 q35 13 q17 35 rfl rfl) (@Tropic.Op.subRow q20 q17 q16)) _ (@Tropic.Lin.radd q20 q35 q32 _ (Tropic.spot_intro q20 q35 26 q32 35 rfl rfl) q17 _
                (Tropic.spot_intro q20 q35 13 q17 35 rfl rfl) q15 _ (Tropic.spot_intro q20 q35 25 q15 35 rfl rfl) (@Tropic.Op.subRow q20 q15 q17)))
              have q205 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q20 q35 _ q114 _ q116) _ q204
              have q206 := Tropic.Lin.ofZero _ _ false q32 _ (Tropic.Lin.rzPlus _ _ _ q78 _ q205)
              have q207 := Tropic.Lin.ofGood _ _ false q32 true _ _ (Tropic.spot_intro q20 q35 0 q25 35 rfl rfl) (Classical.byContradiction q105)
              have q208 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))) q119 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) q207
              have q209 := Tropic.Lin.ofGood _ _ _ q32 _ _ _ (Tropic.spot_intro q20 q35 3 q26 35 rfl rfl) (Classical.byContradiction q72)
              have q215 := Tropic.Lin.ofGood _ _ false q32 true _ _ (Tropic.spot_intro q20 q35 23 q31 35 rfl rfl) (Classical.byContradiction q171)
              have q236 := fun (q1 : ¬q15 = q17) => have q124 := (fun (q122 : Tropic.Good q20 false false q32) => q1 (@Iff.mpr _ _ (@Tropic.Op.eqSub q20 q15 q17) q122) :); have q173 := (fun (q128 : Tropic.Cmp q20 q21 q32 q31) =>
                Tropic.Step.cmp_link _ _ _ _ q128 q124 (Classical.byContradiction q171) :); have q174 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q20 q35 23 q31 35 rfl rfl) q173 :); have q192 := (fun
                (q77 : ¬Tropic.Good q20 false false q27) => have q110 := (Tropic.Step.of_zero _ q23 true (Tropic.Op.maxComp q20 q8 q22 q77) :); have q111 := (Tropic.Lin.ofGood _ _ _ q27 _ _ _
                (Tropic.spot_intro q20 q35 9 q23 35 rfl rfl) q110 :); have q126 := (fun (q121 : Tropic.Cmp q20 q21 q32 q23) => Tropic.Step.cmp_link _ _ _ _ q121 q124 (Tropic.Op.maxComp q20 q8 q22 q77) :);
                have q127 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q20 q35 9 q23 35 rfl rfl) q126 :); have q179 := (fun (q113 : ¬Tropic.Cmp q20 q21 q32 q24) => have q175 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                (Tropic.spot_intro q20 q35 14 q24 35 rfl rfl) q113 :); have q176 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 23))) q174 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))) q175 :);
                have q177 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 9)) q127 _ q176 :); (Tropic.Lin.finish q20 q35 false q32 false (Tropic.Pack.spot (Nat.pow 35 26)) (Tropic.spot_intro q20 q35 26 q32 35 rfl rfl)
                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 35 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 24))))) (Tropic.Pack.plus
                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 25)) (Tropic.Pack.spot (Nat.pow 35 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 26)) (Tropic.Pack.spot
                (Nat.pow 35 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 25))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.plus (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 35 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14)))))) (Tropic.Lin.plus _ _ _ _ _ q120 _ q177) 0 (@Tropic.checked q20 q35 _ 35 rfl rfl) q124 :) :); have q181 := (fun
                (q112 : ¬Tropic.Good q20 false false q28) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q179) q124 (Tropic.Op.maxComp q20 q16 q22 q112) :); have q182 := (Tropic.Step.of_zero _ _ true
                (Classical.byContradiction q181) :); have q183 := (Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q20 q35 12 q28 35 rfl rfl) q182 :); have q185 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 35 12))) q183 (Tropic.Pack.spot (Nat.pow 35 14)) q184 :); have q186 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))) q111 _ q185 :); have q187 := (Tropic.Lin.plus _ _ _ _ _
                (Tropic.Lin.plus _ _ _ _ _ q80 _ q109) _ q186 :); have q190 := (fun (q188 : Tropic.Good q20 true true q27) => have q189 := (Tropic.Step.sign_zero _ q27 (Tropic.Op.maxX q20 q8 q22) q188 :); (q77 q189 :) :);
                (Tropic.Lin.finish q20 q35 true q27 true (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.spot_intro q20 q35 7 q27 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6))
                (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 6)))
                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 35 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))))
                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))) (Tropic.Pack.swap (Tropic.Pack.plus
                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))
                (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.spot (Nat.pow 35 14))))) q187 0
                (@Tropic.checked q20 q35 _ 35 rfl rfl) q190 :) :); have q193 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q192) :); have q194 := (Tropic.Lin.ofGood _ _ _ q23 _ _ _
                (Tropic.spot_intro q20 q35 7 q27 35 rfl rfl) q193 :); have q212 := (fun (q210 : Tropic.Cmp q20 q21 q32 q27) => Tropic.Step.cmp_link _ _ _ _ q210 q124 (Classical.byContradiction q192) :);
                have q213 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q20 q35 7 q27 35 rfl rfl) q212 :); have q214 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 3)) q209 (Tropic.Pack.spot
                (Nat.pow 35 7)) q213 :); have q220 := (fun (q203 : ¬Tropic.Cmp q20 q21 q32 q28) => have q216 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q20 q35 12 q28 35 rfl rfl) q203 :);
                have q217 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 23))) q215 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))) q216 :); have q218 := (Tropic.Lin.plus _ _ _ _ _
                (Tropic.Lin.plus _ _ _ _ _ q206 _ q208) _ (Tropic.Lin.plus _ _ _ _ _ q214 _ q217) :); (Tropic.Lin.finish q20 q35 false q32 false (Tropic.Pack.spot (Nat.pow 35 26)) (Tropic.spot_intro q20 q35 26 q32 35 rfl rfl)
                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))))))
                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.swap (Tropic.Pack.plus
                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 24)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 25)) (Tropic.Pack.spot
                (Nat.pow 35 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 5)))
                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 35 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 26)) (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 25)))))))) (Tropic.Pack.plus (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.plus
                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12)))))) q218 0 (@Tropic.checked q20 q35 _ 35 rfl rfl) q124 :) :); have q221 := (Tropic.Step.cmp_link _ _ _ _
                (Classical.byContradiction q220) q124 :); have q223 := (fun (q202 : Tropic.Cmp q20 q21 q32 q24) => Tropic.Step.cmp_link _ _ _ _ q202 q124 (Tropic.Op.maxComp q20 q16 q22 q221) :);
                have q224 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q20 q35 14 q24 35 rfl rfl) q223 :); have q225 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 23))) q174 (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 35 14))) q224 :); have q228 := (fun (q200 : ¬Tropic.Cmp q20 q21 q32 q23) => have q201 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q20 q35 9 q23 35 rfl rfl) q200 :);
                have q226 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 9)) q201 _ q225 :); (Tropic.Lin.finish q20 q35 false q32 false (Tropic.Pack.spot (Nat.pow 35 26)) (Tropic.spot_intro q20 q35 26 q32 35 rfl rfl)
                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 35 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 24))))) (Tropic.Pack.plus
                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 25)) (Tropic.Pack.spot (Nat.pow 35 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 26)) (Tropic.Pack.spot
                (Nat.pow 35 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 25))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.plus (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 35 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14)))))) (Tropic.Lin.plus _ _ _ _ _ q120 _ q226) 0 (@Tropic.checked q20 q35 _ 35 rfl rfl) q124 :) :); have q231 := (fun
                (q199 : Tropic.Good q20 true true q23) => have q229 := (Tropic.Step.sign_zero _ q23 (Tropic.Op.maxY q20 q8 q22) q199 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q228) q124 q229 :) :); have q233 := (fun
                (q18 : ¬Tropic.Cmp q20 q21 q23 q24) => have q196 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q20 q35 14 q24 35 rfl rfl) q18 :); have q197 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 12)) q195
                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))) q196 :); have q198 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) q194 _ q197 :); (Tropic.Lin.finish q20 q35 true q23 true
                (Tropic.Pack.spot (Nat.pow 35 9)) (@Tropic.spot_intro q20 _ 9 q23 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot
                (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.spot (Nat.pow 35 4)))
                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))))
                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))))
                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14))
                (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) (Tropic.Pack.plus
                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14)))))) (Tropic.Lin.plus _ _ _ _ _ q76 _ q198) 0
                (@Tropic.checked q20 q35 _ 35 rfl rfl) q231 :) :); have q234 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q228) q124 :);
                (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q233) q234 (Tropic.Op.maxComp q20 q16 q22 q221) :)
              exact Classical.byContradiction q236)

set_option maxHeartbeats 4000000 in
theorem over (h : X.ZBox R.r) (k : Y.ZBox R.r) :
    X.over Y = Scale.sum (fun i => (X.cut (R.mark i)).leak (Y.cut (R.mark i))) := by
  have t := R.telescope (fun j => (X.bend (R.head j)).over (Y.bend (R.head j))) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Ray.legal_over J) (Plot.app (Plot.app (Ray.legal_bend J) (legal_auto X J)) (Plot.app
                                                                                      (legal_head R J) a))) (Plot.app (Plot.app (Ray.legal_bend J) (legal_auto Y J)) (Plot.app (legal_head R J) a)))
  refine Eq.trans ?_ (t.trans ?_)
  · (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Flag.over (X.val w) (Y.val w) = Flag.over (Flag.rescore (X.val w) (head R R.r).run (head R R.r).mono (head R R.r).mod (head R R.r).legal) (Flag.rescore (Y.val w) (head R R.r).run (head R R.r).mono
       (head R R.r).mod (head R R.r).legal) - Flag.over (Flag.rescore (X.val w) (head R (-R.r)).run (head R (-R.r)).mono (head R (-R.r)).mod (head R (-R.r)).legal) (Flag.rescore (Y.val w) (head R (-R.r)).run (head R (-R.r)).mono (head R
       (-R.r)).mod (head R (-R.r)).legal) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @id (∀ (w : NSA.Obj.El E.Ω), Flag.over (X.val w) (Y.val w) = Flag.over ((Ray.bend X (head R R.r)).val w) ((Ray.bend Y (head R R.r)).val w) - Flag.over ((Ray.bend X (head R (-R.r))).val w) ((Ray.bend Y (head R
          (-R.r))).val w)) q0
        exact Stat.same (@Ray.stat_over G κ C E X Y) (@Stat.sub G κ C E _ _ _ _ (@Ray.stat_over G κ C E _ _) (@Ray.stat_over G κ C E _ _)) q1)); intro w; 
                      (suffices q0 : ∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → (@And (@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor x)) x) (@And (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast
                         (-R.r)) x) (x ≤ hintCast R.r))) → (@And (@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor y)) y) (@And (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (-R.r)) y) (y ≤ hintCast R.r))) → max (x - y) 0 = max
                         ((head R R.r).run x - (head R R.r).run y) 0 - max ((head R (-R.r)).run x - (head R (-R.r)).run y) 0 from (by
                          set_option backward.isDefEq.respectTransparency false in
                          have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (Y.val w) (stageOf (X.val w) (Y.val w))
                          have q2 := @Stage.Eval.y G κ C (E.V w) (X.val w) (Y.val w) (stageOf (X.val w) (Y.val w))
                          have q3 := Stage.Eval.rescore q1 _ (@Curve.mono G (head R R.r)) (@Curve.mod G (head R R.r)) (@Curve.legal G (head R R.r))
                          have q4 := Stage.Eval.rescore q2 _ (@Curve.mono G (head R R.r)) (@Curve.mod G (head R R.r)) (@Curve.legal G (head R R.r))
                          have q5 := Stage.Eval.rescore q1 _ (@Curve.mono G (head R (-R.r))) (@Curve.mod G (head R (-R.r))) (@Curve.legal G (head R (-R.r)))
                          have q6 := Stage.Eval.rescore q2 _ (@Curve.mono G (head R (-R.r))) (@Curve.mod G (head R (-R.r))) (@Curve.legal G (head R (-R.r)))
                          have q7 := Stage.Val.sub (Stage.Eval.over q3 q4) (Stage.Eval.over q5 q6)
                          have q8 := Stage.usingHyp _ (Stage.eq (Stage.Eval.over q1 q2) q7) (@Stage.Two.hyp G κ C _ _ _ _ _ _ (@stage_ZOn G κ C _ _ _ _ _ _ q2 _ _)) (k w)
                          have q9 := Stage.usingHyp _ q8 (@Stage.Two.hyp G κ C _ _ _ _ _ _ (@stage_ZOn G κ C _ _ _ _ _ _ q1 _ _)) (h w)
                          exact Stage.finish _ q9 q0))
    push_cast; rintro x y _ _ ⟨_,a,b⟩ ⟨_,c,d⟩
    exact (R.head_span x y a b c d).symm
  · (suffices q0 : ∀ (i : NSA.Obj.El (Edge R)), Ray.over (Ray.bend X (head R (mark R i))) (Ray.bend Y (head R (mark R i))) - Ray.over (Ray.bend X (head R (mark R i - 1))) (Ray.bend Y (head R (mark R i - 1))) = Cut.leak (Ray.cut X (hintCast
       (mark R i))) (Ray.cut Y (hintCast (mark R i))) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q20 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Edge R)) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) X q1 :); have q5 := (Plot.app (@legal_head G p R q1) (Plot.app
          (@legal_mark G p R q1) q3) :); have q6 := (Plot.app (Plot.app (@Ray.legal_bend G κ C E q1) q4) q5 :); have q7 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) Y q1 :); have q8 := (Plot.app (Plot.app
          (@Ray.legal_bend G κ C E q1) q7) q5 :); have q9 := (Plot.app (Plot.app (@Ray.legal_over G κ C E q1) q6) q8 :); have q12 := (fun (q10 : NSA.Obj.El q1.obj) => @instSubHy._proof_1 ℤ Int.instSub (mark R (q2 q10)) 1 :);
          have q13 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q1 :); have q14 := (Transfer.Prog.plot_push _ (fun ρ => ℤ) q13 (Plot.app (@legal_mark G p R q1) q3) :); have q15 := (@legal_auto _ _ _
          (NSA.instAllLegalEl (fixed ℤ)) 1 q1 :); have q16 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q12 (Transfer.Prog.plot_push _ (fun ρ => ℤ) q14 q15) :); have q17 := (Plot.app (Plot.app (@Ray.legal_bend G κ C E q1) q4) (Plot.app
          (@legal_head G p R q1) q16) :); have q18 := (Plot.app (Plot.app (@Ray.legal_over G κ C E q1) q17) (@Plot.app q1 _ _ _ _ _ _ _ (Plot.app (@Ray.legal_bend G κ C E q1) q7) _ (Plot.app (@legal_head G p R q1) q16)) :);
          (Plot.app (Plot.app (@Scale.legal_sub G q1) q9) q18 :)
        have q21 := @legal_fun (NSA.Obj.El (Edge R)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Edge R)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Ray.over
          (Ray.bend X (head R (mark R i))) (Ray.bend Y (head R (mark R i))) - Ray.over (Ray.bend X (head R (mark R i - 1))) (Ray.bend Y (head R (mark R i - 1)))) q20
        have q22 := @instSmallEdge G p R
        have q23 := @Scale.small_hFinite _ _ q22
        have q24 := @testable_sub _ (HFinset.pred (HFinset.univ (Edge R))) (@Scale.Small.testable _ _ q22)
        have q25 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q24
        have q26 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q22)
        have q27 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Edge R)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (Edge R)))) (fun i => Ray.over (Ray.bend X (head R (mark R i))) (Ray.bend Y (head R
          (mark R i))) - Ray.over (Ray.bend X (head R (mark R i - 1))) (Ray.bend Y (head R (mark R i - 1)))) q21
        have q41 := fun (q28 : Probe) (q29 : NSA.Obj.El q28.obj → NSA.Obj.El (Edge R)) (q30 : Plot q29) => have q31 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) X q28 :); have q34 := (fun (q32 : NSA.Obj.El q28.obj) =>
          @hintCast._proof_1 ℝ Real.instIntCast (mark R (q29 q32)) :); have q35 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q28 :); have q36 := (Transfer.Prog.plot_push _ (fun ρ => ℤ) q35 (Plot.app
          (@legal_mark G p R q28) q30) :); have q37 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Ray.legal_cut G κ C E q28) q31) (fun i => hintCast (mark R (q29 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q34 q36) :);
          have q38 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) Y q28 :); have q39 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Ray.legal_cut G κ C E q28) q38) (fun i => hintCast (mark R (q29 i)))
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q34 q36) :); (Plot.app (Plot.app (@Cut.legal_leak G κ C E q28) q37) q39 :)
        have q42 := @legal_fun (NSA.Obj.El (Edge R)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Edge R)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Cut.leak
          (Ray.cut X (hintCast (mark R i))) (Ray.cut Y (hintCast (mark R i)))) q41
        have q43 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Edge R)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (Edge R)))) (fun i => Cut.leak (Ray.cut X (hintCast (mark R i))) (Ray.cut Y (hintCast
          (mark R i)))) q42
        have q44 := @instSupportCount (Edge R) (HFinset.univ (Edge R))
        have q45 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q25 q26 _ q44
        have q46 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ q27 q43 True.intro q0)); intro i; 
                        (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Flag.over (Flag.rescore (X.val w) (head R (mark R i)).run (head R (mark R i)).mono (head R (mark R i)).mod (head R (mark R i)).legal) (Flag.rescore (Y.val w) (head R
                           (mark R i)).run (head R (mark R i)).mono (head R (mark R i)).mod (head R (mark R i)).legal) - Flag.over (Flag.rescore (X.val w) (head R (mark R i - 1)).run (head R (mark R i - 1)).mono (head R (mark R i - 1)).mod
                           (head R (mark R i - 1)).legal) (Flag.rescore (Y.val w) (head R (mark R i - 1)).run (head R (mark R i - 1)).mono (head R (mark R i - 1)).mod (head R (mark R i - 1)).legal) = Sub.leak ((X.val w).cut (hintCast
                           (mark R i))) ((Y.val w).cut (hintCast (mark R i))) from (by
                            set_option backward.isDefEq.respectTransparency false in
                            have q1 := @Cut.stat_leak G κ C E (Ray.cut X (hintCast (mark R i))) (Ray.cut Y (hintCast (mark R i)))
                            have q2 := @id (∀ (w : NSA.Obj.El E.Ω), Flag.over ((Ray.bend X (head R (mark R i))).val w) ((Ray.bend Y (head R (mark R i))).val w) - Flag.over ((Ray.bend X (head R (mark R i - 1))).val w) ((Ray.bend Y (head R
                              (mark R i - 1))).val w) = Sub.leak ((Ray.cut X (hintCast (mark R i))).val w) ((Ray.cut Y (hintCast (mark R i))).val w)) q0
                            exact Stat.same (@Stat.sub G κ C E _ _ _ _ (@Ray.stat_over G κ C E _ _) (@Ray.stat_over G κ C E _ _)) q1 q2)); intro w; 
                                          (suffices q0 : ∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → (@And (@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor x)) x) (@And (@LE.le (NSA.Obj.El
                                             (fixed ℝ)) _ (hintCast (-R.r)) x) (x ≤ hintCast R.r))) → (@And (@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor y)) y) (@And (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (-R.r)) y)
                                             (y ≤ hintCast R.r))) → @Eq (NSA.Obj.El (fixed ℝ)) (max ((head R (mark R i)).run x - (head R (mark R i)).run y) 0 - max ((head R (mark R i - 1)).run x - (head R (mark R i - 1)).run y) 0) (@ite
                                             (NSA.Obj.El (fixed ℝ)) (@And (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (mark R i)) x) (@Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (mark R i)) y))) (@instDecidableAnd (@LE.le (NSA.Obj.El
                                             (fixed ℝ)) _ (hintCast (mark R i)) x) (@Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (mark R i)) y)) (@Classical.propDecidable (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (mark R i)) x))
                                             (@instDecidableNot (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (mark R i)) y) (@Classical.propDecidable (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (mark R i)) y)))) 1 0) from (by
                                              set_option backward.isDefEq.respectTransparency false in
                                              have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (Y.val w) (stageOf (X.val w) (Y.val w))
                                              have q2 := Stage.Eval.rescore q1 _ (@Curve.mono G (head R (mark R i))) (@Curve.mod G (head R (mark R i))) (@Curve.legal G (head R (mark R i)))
                                              have q3 := @Stage.Eval.y G κ C (E.V w) (X.val w) (Y.val w) (stageOf (X.val w) (Y.val w))
                                              have q4 := Stage.Eval.rescore q3 _ (@Curve.mono G (head R (mark R i))) (@Curve.mod G (head R (mark R i))) (@Curve.legal G (head R (mark R i)))
                                              have q5 := Stage.Eval.rescore q1 _ (@Curve.mono G (head R (mark R i - 1))) (@Curve.mod G (head R (mark R i - 1))) (@Curve.legal G (head R (mark R i - 1)))
                                              have q6 := Stage.Eval.rescore q3 _ (@Curve.mono G (head R (mark R i - 1))) (@Curve.mod G (head R (mark R i - 1))) (@Curve.legal G (head R (mark R i - 1)))
                                              have q7 := Stage.Val.sub (Stage.Eval.over q2 q4) (Stage.Eval.over q5 q6)
                                              have q8 := Stage.Mark.leak (Stage.Eval.cut q1 (hintCast (mark R i))) (Stage.Eval.cut q3 (hintCast (mark R i)))
                                              have q9 := Stage.usingHyp _ (Stage.eq q7 q8) (@Stage.Two.hyp G κ C _ _ _ _ _ _ (@stage_ZOn G κ C _ _ _ _ _ _ q3 _ _)) (k w)
                                              have q10 := Stage.usingHyp _ q9 (@Stage.Two.hyp G κ C _ _ _ _ _ _ (@stage_ZOn G κ C _ _ _ _ _ _ q1 _ _)) (h w)
                                              exact Stage.finish _ q10 q0))
    rintro x y _ _ ⟨a,_⟩ ⟨b,_⟩
    dsimp [head]
    obtain ⟨e,f⟩ := R.clip_step i
    rw [e,f,← a,← b]
    split_ifs <;> (first
                   | (set_option backward.isDefEq.respectTransparency false in
                      rename_i qi1
                      let q2 : (Hy ℝ) := hintCast (hfloor x)
                      let q3 : (Hy ℝ) := hintCast (mark R i)
                      let q4 := min q2 q3
                      let q5 : (Hy ℝ) := hintCast (hfloor y)
                      let q6 := min q5 q3
                      let q7 := q4 - q6
                      let q8 := max q7 0
                      let q9 := q3 - 1
                      let q10 := min q2 q9
                      let q11 := min q5 q9
                      let q12 := q10 - q11
                      let q13 := max q12 0
                      let q14 := q8 - q13
                      have q16 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q17 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q16 }
                      let q18 := Tropic.Step.two q17
                      let q19 := Tropic.Op.sub q17 q3 q5
                      let q20 := Tropic.Op.sub q17 q3 q6
                      let q21 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q6 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))
                      have q22 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let q23 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q5 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))
                      let q24 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) q23
                      have q25 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) q24
                      have q26 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q22 q25
                      have q27 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q5 q6) (Tropic.X.NF.atom q17 q5) (Tropic.X.NF.atom q17 q6) q26
                      have q28 := Tropic.X.D.good _ true q19 false _ _ q27 (Tropic.Op.minX q17 q5 q3)
                      let q29 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q3 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))
                      let q30 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) q29
                      have q31 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) q30
                      have q32 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q22 q31
                      have q33 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q3 q6) (Tropic.X.NF.atom q17 q3) (Tropic.X.NF.atom q17 q6) q32
                      have q34 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q35 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17))
                      have q36 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q34 q22 q35
                      let q38 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) q29
                      have q39 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q38 q24
                      have q40 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q26 q39
                      have q41 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q42 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q41 q31
                      have q43 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q3 q5) (Tropic.X.NF.atom q17 q3) (Tropic.X.NF.atom q17 q5) q42
                      have q44 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q45 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q46 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q44 q45 q35
                      have q49 := fun (q15 : ¬Tropic.Cmp q17 q18 q19 q20) => have q37 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q33 q15) q36 :); have q47 := (Tropic.X.D.doneNeg _ _ _ _ _
                        (Tropic.X.D.plus _ _ _ _ _ _ q28 q37 q40) q43 q46 :); have q48 := (@Iff.mpr _ (Tropic.Good q17 true true q19) (Tropic.Op.leSub q17 q3 q5) q47 :); (Iff.mp (@Iff.refl _) (@And.right _ _ qi1) q48 :)
                      have q52 := fun (q50 : Tropic.Good q17 false false q19) => have q51 := (@Iff.mpr _ (Tropic.Good q17 true true q19) (Tropic.Op.leSub q17 q3 q5) (Tropic.Step.of_zero _ _ true q50) :);
                        (Iff.mp (Iff.refl (¬q3 ≤ q5)) (And.right qi1) q51 :)
                      have q54 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) q30
                      let q55 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q4 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))
                      have q56 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q57 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q56 q54
                      have q58 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q3 q4) (Tropic.X.NF.atom q17 q3) (Tropic.X.NF.atom q17 q4) q57
                      have q60 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q56 q34 q35
                      let q62 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) q55
                      have q63 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) q62
                      have q64 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q22 q63
                      have q65 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q4 q6) (Tropic.X.NF.atom q17 q4) (Tropic.X.NF.atom q17 q6) q64
                      have q66 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      let q67 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q8 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))
                      let q68 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) q67
                      have q69 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) q68
                      have q70 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q56 q69
                      have q71 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) q68
                      have q72 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q70 q66 q71
                      have q73 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q8 q7) (Tropic.X.NF.atom q17 q8) q65 q72
                      let q74 := Tropic.Step.zero q17
                      have q75 := Tropic.X.D.good _ true q20 false _ _ q73 (Tropic.Op.maxX q17 q7 q74)
                      have q76 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q77 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q17) q38 q68
                      let q78 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q68 q38
                      have q79 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) q78
                      have q80 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q76 q77 q79
                      let q81 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) q21
                      have q82 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q78 q81
                      have q83 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q80 q82
                      let q85 := Tropic.Op.sub q17 q13 q12
                      let q86 := Tropic.Step.one q17
                      have q89 := fun (q87 : ¬Tropic.Good q17 false false (Tropic.Op.sub q17 q5 q6)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) q52 (Tropic.Op.minComp q17 q5 q3 q87)
                      let q90 := Tropic.Op.sub q17 q14 q86
                      have q91 := Tropic.X.D.good _ _ q90 _ _ _ q27 (Classical.byContradiction q89)
                      let q93 := Tropic.Op.sub q17 q8 q7
                      let q95 := Tropic.Op.sub q17 q8 q74
                      have q96 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) _ (Tropic.Op.subRow q17 q8 q74) (Tropic.X.NF.atom q17 q8) rfl q71
                      have q97 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      let q98 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) q67
                      have q100 := Tropic.X.D.good _ true q19 false _ _ q73 (Tropic.Op.maxX q17 q7 q74)
                      let q101 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) q55
                      have q102 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) q101
                      have q103 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q97 q102
                      have q104 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q101 q81
                      have q105 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q103 q104
                      let q107 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q62 q38
                      let q108 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) q21
                      let q109 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q24 q108
                      have q110 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q107 q109
                      have q111 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) q38
                      have q112 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q17) q62 q38 q101 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q38 q76 q111
                      have q113 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q17) q107 q109 q101 q81 q38 q24 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q38 q24) q112 q26 q39
                      let q121 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q101 q68
                      have q122 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q121 q24
                      have q123 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q26 q122
                      have q125 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q78 q24
                      have q126 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q17) q121 q24 q107 q78 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q78 q24) q80 q125
                      have q128 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q129 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q128 q54
                      let q130 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))
                      let q131 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))
                      let q132 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q131 q30
                      have q133 := Tropic.X.NF.sub q17 q3 q86 q9 q30 q130 q132 (Tropic.Op.subRow q17 q3 q86) (Tropic.X.NF.atom q17 q3) (Tropic.X.NF.one q17) q129
                      have q134 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) q132
                      let q135 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q10 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))
                      have q136 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q135 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q137 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q136 q134
                      have q138 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q9 q10) q133 (Tropic.X.NF.atom q17 q10) q137
                      let q140 := Tropic.Op.sub q17 q2 q10
                      have q142 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      have q144 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))
                      have q145 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q17) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q144 rfl
                      have q146 := Tropic.X.NF.scale q17 q86 2 q130 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))) 0 2 1 0 rfl (Tropic.Op.castRow q17 2)
                        (Tropic.X.NF.one q17) q145
                      have q149 := fun (q141 : ¬Tropic.Cmp q17 q18 2 q86) => have q143 := (Tropic.X.D.small _ false _ false q86 _ (Tropic.X.NF.one q17) q141 :); have q147 := (Tropic.X.D.donePos _ _ _ _
                        (Tropic.X.D.scale _ _ _ _ _ _ _ _ q143 q145) q146 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q17 2) (Tropic.Step.of_zero _ _ true q147) :)
                      have q152 := fun (q150 : Tropic.Good q17 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q17 2) (Tropic.Step.of_zero _ _ true q150)
                      have q155 := fun (q153 : ¬Tropic.Good q17 true false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q17 2) (Tropic.Step.sign_cover _ _ q153)
                      have q156 := Tropic.X.D.good _ _ q86 _ _ _ q146 (Classical.byContradiction q155)
                      have q157 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q17) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q144 rfl
                      have q158 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q156 q157) (Tropic.X.NF.one q17)
                      let q159 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))
                      let q160 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) q159
                      have q161 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) q160
                      have q162 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q56 q161
                      have q163 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q2 q4) (Tropic.X.NF.atom q17 q2) (Tropic.X.NF.atom q17 q4) q162
                      have q164 := Tropic.X.D.good _ true q86 false _ _ q163 (Tropic.Op.minX q17 q2 q3)
                      have q166 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q56 q111
                      have q167 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q38 q160
                      let q168 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q38 q160
                      have q169 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q17) q101 q160 q107 q38 q168 q166 q167
                      have q170 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q136 q161
                      have q171 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q2 q10) (Tropic.X.NF.atom q17 q2) (Tropic.X.NF.atom q17 q10) q170
                      have q172 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q159 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q173 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q136 q172 q35
                      have q175 := Tropic.X.D.good _ true q86 false _ _ q138 (Tropic.Op.minY q17 q2 q9)
                      have q176 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q135 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      let q177 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) q159
                      have q178 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) q177
                      have q179 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q176 q178
                      have q180 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q132 q177
                      have q181 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q179 q180
                      have q182 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) q131
                      have q183 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q44 q182
                      have q184 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q17) q38 q160 q132 q177 q131 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q131 q183 q172 q182
                      have q189 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q149) q152
                      let q193 := Tropic.Op.sub q17 q5 q11
                      let q195 := Tropic.Op.sub q17 q9 q11
                      have q198 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) q24
                      let q199 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q11 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))
                      have q200 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q199 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q201 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q200 q198
                      have q202 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q5 q11) (Tropic.X.NF.atom q17 q5) (Tropic.X.NF.atom q17 q11) q201
                      have q204 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q200 q45 q35
                      let q205 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) q135
                      have q206 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) q205
                      have q207 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q200 q206
                      have q208 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q10 q11) (Tropic.X.NF.atom q17 q10) (Tropic.X.NF.atom q17 q11) q207
                      have q209 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q199 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      let q210 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q13 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))
                      let q211 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) q210
                      have q212 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) q211
                      have q213 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q209 q212
                      have q214 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) q211
                      have q215 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q213 q136 q214
                      have q216 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q13 q12) (Tropic.X.NF.atom q17 q13) q208 q215
                      let q219 := Tropic.Op.sub q17 q13 q74
                      have q220 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) _ (Tropic.Op.subRow q17 q13 q74) (Tropic.X.NF.atom q17 q13) rfl q214
                      have q221 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q210 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      let q222 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) q210
                      have q224 := Tropic.X.D.good _ true q195 false _ _ q216 (Tropic.Op.maxX q17 q12 q74)
                      let q225 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) q199
                      have q226 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) q225
                      have q227 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q221 q226
                      let q228 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) q135
                      have q229 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q225 q228
                      have q230 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q227 q229
                      have q232 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q128 q34 q35
                      let q233 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q130 q38
                      have q234 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q17) q132 q228 q233 q205 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) (@Cash.Proof.z (Hy ℝ)
                        (Tropic.X.NF.setup q17)) q232 q136 q35
                      have q236 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q176 q226
                      have q237 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q233 q225
                      let q238 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q233 q225
                      have q239 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q17) q233 q205 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q225 q228) q225 q238 q236 q237
                      have q241 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q200 q134
                      have q242 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q9 q11) q133 (Tropic.X.NF.atom q17 q11) q241
                      have q243 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q244 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q243 q44 q35
                      let q245 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) q199
                      have q246 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q17) q233 q225 q132 q245 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) (@Cash.Proof.z (Hy ℝ)
                        (Tropic.X.NF.setup q17)) q244 q209 q35
                      have q252 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q209 q221 q35
                      have q253 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q225 q211) q228 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q245 q222) q205 (@Cash.Proof.z (Hy ℝ)
                        (Tropic.X.NF.setup q17)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q252 q136 q35
                      have q254 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) q222
                      have q255 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q17) q245 q222 q225 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q222 q209 q254
                      let q256 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) q23
                      have q257 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q17) q256 q205
                      let q258 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q205 q256
                      have q259 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q222 q258
                      have q260 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q255 q257 q259
                      have q262 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) q256
                      have q263 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q17) q205 q256 q228 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q256 q136 q262
                      have q264 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q222 q256
                      let q265 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q222 q256
                      have q266 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q17) q222 q258 q228 q256 q265 q263 q264
                      have q267 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q132 q265
                      have q268 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q266 q267
                      have q269 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) q222
                      have q270 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q17) q222 q256 q24 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q222 q45 q269
                      have q271 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q44 q71
                      have q272 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q131 q68
                      let q273 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q131 q68
                      have q274 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q17) q131 q30 q78 q68 q273 q271 q272
                      have q275 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q273 q222
                      have q276 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q274 q270 q275
                      have q278 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q210 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q279 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q17) q68 q222 q211 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q68 q278 q71
                      let q280 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q68 q222
                      have q281 := Tropic.X.NF.sub q17 q8 q13 q14 q68 q211 q280 (Tropic.Op.subRow q17 q8 q13) (Tropic.X.NF.atom q17 q8) (Tropic.X.NF.atom q17 q13) q279
                      have q282 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q128 q69
                      have q283 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q68 q222
                      have q284 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q17) q273 q222 q130 q68 q280 q282 q283
                      have q285 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q14 q86) q281 (Tropic.X.NF.one q17) q284
                      have q289 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q232 q200 q35
                      have q291 := Tropic.X.G.sub _ _ _ _ _ (XRTrop.hInt (mark R i)) (XRTrop.hInt (hfloor y)) (Tropic.Op.subRow q17 q3 q5)
                      have q294 := fun (q292 : Tropic.Good q17 true true q19) => Iff.mp (Iff.refl (¬q3 ≤ q5)) (And.right qi1) (@Iff.mpr _ _ (Tropic.Op.leSub q17 q3 q5) q292)
                      have q295 := Tropic.X.Gap.pos _ _ (Tropic.X.G.gap _ _ _ q291 rfl) q294
                      have q296 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q30 q256
                      have q297 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q17) q132 q256 q130 q30 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q30 q256) q129 q296
                      have q298 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q19 q86) q43 (Tropic.X.NF.one q17) q297
                      have q299 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q225 q256
                      let q300 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q225 q256
                      have q301 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) q300
                      have q302 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q244 q299 q301
                      have q304 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q209 q41 q35
                      let q305 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q245 q24
                      have q316 := Tropic.X.G.lo _ _ _ _ (XRTrop.hInt (hfloor x)) (XRTrop.hInt (mark R i))
                      have q317 := Tropic.X.G.lo _ _ _ _ (XRTrop.hInt (hfloor y)) (XRTrop.hInt (mark R i))
                      have q318 := Tropic.X.G.sub _ _ _ _ _ q316 q317 (Tropic.Op.subRow q17 q4 q6)
                      have q319 := Tropic.X.G.hi _ _ _ q74 q318 (Tropic.X.G.zero q17 XRTrop.discrete)
                      have q320 := Tropic.X.G.sub _ _ _ q86 q9 (XRTrop.hInt (mark R i)) (Tropic.X.G.one q17 XRTrop.discrete) (Tropic.Op.subRow q17 q3 q86)
                      have q321 := Tropic.X.G.lo _ _ _ _ (XRTrop.hInt (hfloor x)) q320
                      have q322 := Tropic.X.G.lo _ _ _ _ (XRTrop.hInt (hfloor y)) q320
                      have q323 := Tropic.X.G.sub _ _ _ _ _ q321 q322 (Tropic.Op.subRow q17 q10 q11)
                      have q324 := Tropic.X.G.hi _ _ _ q74 q323 (Tropic.X.G.zero q17 XRTrop.discrete)
                      have q325 := Tropic.X.G.sub q17 XRTrop.discrete q8 q13 q14 q319 q324 (Tropic.Op.subRow q17 q8 q13)
                      have q326 := Tropic.X.G.sub _ _ _ q86 _ q325 (Tropic.X.G.one q17 XRTrop.discrete) (Tropic.Op.subRow q17 q14 q86)
                      let q330 := Tropic.Op.sub q17 q90 q86
                      have q331 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q45 q22 q35
                      have q332 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q89)
                      have q333 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q86 _ _ _ q27 q332) q331
                      have q335 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q56 q97 q35
                      let q336 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q62 q98
                      have q337 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q17) q121 q81 q336 q108 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) (@Cash.Proof.z (Hy ℝ)
                        (Tropic.X.NF.setup q17)) q335 q66 q35
                      have q339 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) q256
                      have q340 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q17) q256 q81 q108 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q256 q66 q339
                      have q341 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q336 q256
                      have q342 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q17) q336 q108 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q256 q81) q256 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q336 q256) q340 q341
                      have q343 := Tropic.X.D.good _ true q86 false _ _ q58 (Tropic.Op.minY q17 q2 q3)
                      have q344 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q17) q30 q98
                      let q345 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q98 q30
                      have q346 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) q345
                      have q347 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q56 q344 q346
                      have q348 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q345 q256
                      have q349 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q347 q348
                      have q351 := Tropic.X.D.good _ true q86 false _ _ q202 (Tropic.Op.minX q17 q5 q9)
                      have q356 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q233 q24
                      have q357 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q17) q233 q225 q305 q24 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q233 q24) q201 q356
                      have q358 := Tropic.X.D.good _ true q86 false _ _ q220 (Tropic.Op.maxY q17 q12 q74)
                      have q359 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17)) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q360 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q359 q272
                      let q361 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 2, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))) q68
                      have q362 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q17) q361 q222 q130 q273 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q273 q222) q360 q275
                      have q363 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q90 q86) q285 (Tropic.X.NF.one q17) q362
                      have q364 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) q361
                      have q365 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q17) q361 q222 q211 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q361 q221 q364
                      have q367 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17)) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q368 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q131 q78
                      let q369 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q131 q78
                      have q370 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q17) q130 q38 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 2, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))) q68 q131 q78 q369 q367 q77 q368
                      have q371 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q369 q24
                      have q372 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q370 q371
                      have q374 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q67 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q375 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q17) q98 q30 q68 q38 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) (@Cash.Proof.z (Hy ℝ)
                        (Tropic.X.NF.setup q17)) q374 q34 q35
                      have q376 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q17) q131 q78 q345 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q131 q375 q182
                      have q377 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q17) q345 q256 q369 q24 q131 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q131 q376 q41 q182
                      have q389 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q97 q278 q35
                      let q390 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q98 q211
                      have q392 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) q98
                      have q393 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q17) q98 q211 q222 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q98 q278 q392
                      have q395 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q97 q111
                      have q396 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q38 q81
                      let q397 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q38 q81
                      have q398 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q17) q78 q81 q98 q38 q397 q395 q396
                      have q400 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q44 q66 q35
                      let q406 := Tropic.Op.sub q17 q3 q4
                      have q407 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q56 q172 q35
                      let q408 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q62 q177
                      have q410 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q159 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q411 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q410 q31
                      let q412 := Tropic.Op.sub q17 q3 q2
                      let q413 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q30 q177
                      have q414 := Tropic.X.NF.sub q17 q3 q2 q412 q30 q160 q413 (Tropic.Op.subRow q17 q3 q2) (Tropic.X.NF.atom q17 q3) (Tropic.X.NF.atom q17 q2) q411
                      have q415 := @Iff.mp _ (Tropic.Good q17 true true q412) (Tropic.Op.leSub q17 q3 q2) (@And.left _ _ qi1)
                      have q416 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q34 q410 q35
                      have q417 := Tropic.X.D.negate q17 true q406 q413 q168 (Tropic.X.D.good _ _ q406 _ _ _ q414 q415) q416
                      have q418 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q62 q38
                      have q419 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) q107
                      have q420 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q17) q62 q177 q38 q160 q107 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q107 q418 q410 q419
                      have q422 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q76 q44 q35
                      have q501 := fun (q1 : ¬q14 = 1) => have q404 := (fun (q53 : ¬Tropic.Good q17 false false (Tropic.Op.sub q17 q2 q4)) => have q59 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q17 q2 q3 q53) :);
                        have q61 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q20 _ _ _ q58 q59) q60 :); have q106 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q17 _ q19 _ _ _ q58 q59) q60 :); have q117 := (fun
                        (q94 : ¬Tropic.Cmp q17 q18 q19 q95) => have q99 := (Tropic.X.D.negate q17 true q19 q68 q98 (Tropic.X.D.small _ true _ true _ _ q96 q94) q97 :); have q114 := (Tropic.X.D.plus _ _ _ _ _ _
                        (Tropic.X.D.plus _ _ _ _ _ _ q106 q28 q110) (Tropic.X.D.plus _ _ _ _ _ _ q100 q99 q105) q113 :); have q115 := (@Iff.mpr _ (Tropic.Good q17 true true q19) (Tropic.Op.leSub q17 q3 q5)
                        (Tropic.X.D.doneNeg _ _ _ _ _ q114 q43 q46) :); (Iff.mp (Iff.refl (¬q3 ≤ q5)) (And.right qi1) q115 :) :); have q119 := (fun (q92 : ¬Tropic.Good q17 false false q93) => Tropic.Step.cmp_link _ _ _ _
                        (Classical.byContradiction q117) q52 (Tropic.Op.maxComp q17 q7 q74 q92) :); have q120 := (Tropic.X.D.good _ _ q90 _ _ _ q73 (Classical.byContradiction q119) :); have q124 := (Tropic.X.D.good _ false q90 true _ _ q58
                        (Tropic.Op.minComp q17 q2 q3 q53) :); have q127 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q124 q60) (Tropic.X.D.plus _ _ _ _ _ _ q91 q120 q123) q126 :); have q165 := (Tropic.X.D.negate _ _ _ _ _
                        (@Tropic.X.D.good q17 _ q86 _ _ _ q58 q59) q60 :); have q188 := (fun (q139 : ¬Tropic.Cmp q17 q18 q86 q140) => have q174 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q171 q139) q173 :);
                        have q185 := (Tropic.X.D.plus q17 true q86 q168 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q132 q177) q131 (Tropic.X.D.plus _ _ _ _ _ _ q164 q165 q169) (Tropic.X.D.plus _ _ _ _ _ _ q174 q175 q181) q184 :);
                        have q186 := (Tropic.X.D.doneNeg _ _ _ _ _ q185 (Tropic.X.NF.one q17) q128 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q149) q152 (Tropic.Step.sign_zero _ _ q158 q186) :) :);
                        have q190 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q188) q189 :); have q191 := (Tropic.X.D.good _ false q90 false _ _ q138 (Tropic.Op.minComp q17 q2 q9 q190) :);
                        have q231 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q17 q2 q9 q190) :); have q235 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q195 _ _ _ q138 q231) q234 :); have q287 := (fun
                        (q194 : ¬Tropic.Good q17 false false q195) => have q197 := (fun (q196 : ¬Tropic.Good q17 false false q193) => q194 (Tropic.Op.minComp q17 q5 q9 q196) :); have q203 := (Tropic.X.D.good _ false q90 true _ _ q202
                        (Classical.byContradiction q197) :); have q248 := (fun (q218 : ¬Tropic.Cmp q17 q18 q195 q219) => have q223 := (Tropic.X.D.negate q17 true q195 q211 q222 (Tropic.X.D.small _ true _ true _ _ q220 q218) q221 :);
                        have q240 := (Tropic.X.D.plus _ _ _ _ _ _ q235 (Tropic.X.D.plus _ _ _ _ _ _ q224 q223 q230) q239 :); have q247 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minY q17 q5 q9)
                        (Tropic.X.D.doneNeg _ _ _ _ _ q240 q242 q246) :); (q194 q247 :) :); have q250 := (fun (q217 : ¬Tropic.Good q17 false false q85) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q248) q194
                        (Tropic.Op.maxComp q17 q12 q74 q217) :); have q251 := (Tropic.X.D.good _ false q90 true _ _ q216 (Classical.byContradiction q250) :); have q261 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q203 q204)
                        (Tropic.X.D.negate _ _ _ _ _ q251 q253) q260 :); have q277 := (Tropic.X.D.plus _ _ _ _ _ _ q127 (Tropic.X.D.plus _ _ _ _ _ _ q191 q261 q268) q276 :); have q286 := (@Iff.mpr (q14 = 1) (Tropic.Good q17 false false q90)
                        (Tropic.Op.eqSub q17 q14 q86) (Tropic.X.D.donePos _ _ _ _ q277 q285) :); (q1 q286 :) :); have q288 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q287) :); have q290 := (Tropic.X.D.negate q17 true q193
                        (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q132 q245) q238 (Tropic.X.D.good _ _ q193 _ _ _ q242 q288) q289 :); have q303 := (Tropic.X.D.plus _ _ _ _ _ _ q290
                        (Tropic.X.D.good _ true q193 false _ _ q298 q295) q302 :); have q306 := (Tropic.X.D.doneNeg q17 true q193 q300 q305 q303 q202 q304 :); have q307 := (fun (q192 : ¬Tropic.Good q17 true true q193) => q192 q306 :);
                        have q308 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minX q17 q5 q9) (Classical.byContradiction q307) :); have q309 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ false q90 true _ _ q202 q308) q204 :);
                        have q313 := (fun (q84 : Tropic.Good q17 false false q85) => have q310 := (Tropic.X.D.plus _ _ _ _ _ _ q309 (@Tropic.X.D.negate q17 _ q90 _ _ (@Tropic.X.D.good q17 _ q90 _ q85 _ q216 q84) q253) q260 :);
                        have q311 := (Tropic.X.D.plus _ _ _ _ _ _ q127 (Tropic.X.D.plus _ _ _ _ _ _ q191 q310 q268) q276 :); have q312 := (@Iff.mpr (q14 = 1) (Tropic.Good q17 false false q90) (Tropic.Op.eqSub q17 q14 q86)
                        (Tropic.X.D.donePos _ _ _ _ q311 q285) :); (q1 q312 :) :); have q314 := (Tropic.Step.of_zero _ q219 true (Tropic.Op.maxComp q17 q12 q74 q313) :); have q315 := (Tropic.X.D.negate _ _ _ _ _
                        (Tropic.X.D.good _ _ q20 _ _ _ q220 q314) q221 :); have q334 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q119) :); have q338 := (Tropic.X.D.negate _ _ _ _ _
                        (Tropic.X.D.good _ _ q86 _ _ _ q73 q334) q337 :); have q350 := (Tropic.X.D.plus _ _ _ _ _ _ q343 (Tropic.X.D.plus _ _ _ _ _ _ q333 q338 q342) q349 :); have q354 := (fun (q352 : Tropic.Cmp q17 q18 q86 q195) =>
                        Tropic.Step.cmp_link _ _ _ _ q352 q189 (Classical.byContradiction q287) :); have q355 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q242 q354) q289 :); have q380 := (fun
                        (q329 : ¬Tropic.Promo q17 false q86 q330) => have q366 := (Tropic.X.D.plus q17 true q86 q211 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q361 q222) q361 q358 (Tropic.X.D.lack _ _ _ _ _ q363 q329) q365 :);
                        have q373 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q351 q355 q357) q366 q372 :); have q378 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q350 q373 q377)
                        (Tropic.X.NF.one q17) q128 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q149) q152 (Tropic.Step.sign_zero _ _ q158 q378) :) :); have q383 := (fun (q328 : ¬Tropic.Good q17 true true q90) =>
                        have q381 := (Tropic.X.Gap.pos _ _ (Tropic.X.G.gap _ _ _ q326 rfl) q328 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q380) q381 :) :); have q386 := (fun (q327 : Tropic.Good q17 true false q90) =>
                        have q384 := (Tropic.Step.sign_zero _ _ q327 (Classical.byContradiction q383) :); have q385 := (@Iff.mpr (q14 = 1) (Tropic.Good q17 false false q90) (Tropic.Op.eqSub q17 q14 q86) q384 :); (q1 q385 :) :);
                        have q387 := (Tropic.X.Gap.neg _ _ (Tropic.X.G.gap _ _ _ q326 rfl) q386 :); have q388 := (Tropic.X.D.good _ true q20 true _ _ (@Tropic.X.NF.add q17 q90 q86 _ _ q130 q280 rfl q285 (Tropic.X.NF.one q17) q284) q387 :);
                        have q391 := (Tropic.X.D.negate q17 true q20 q280 q390 q388 q389 :); have q394 := (Tropic.X.D.plus q17 true q20 q222 q390 q98 q315 q391 q393 :); have q399 := (Tropic.X.D.plus _ _ _ _ _ _
                        (Tropic.X.D.plus _ _ _ _ _ _ q61 q75 q83) q394 q398 :); have q401 := (Tropic.X.D.doneNeg q17 true q20 q397 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q30 q108) q399 q33 q400 :);
                        have q402 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minY q17 q5 q3) q401 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) q52 q402 :) :); have q405 := (Tropic.Step.of_zero _ _ true
                        (Classical.byContradiction q404) :); have q409 := (Tropic.X.D.negate q17 true q406 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q101 q160) q408 (Tropic.X.D.good _ _ q406 _ _ _ q163 q405) q407 :);
                        have q421 := (Tropic.X.D.plus q17 true q406 q408 q168 q107 q409 q417 q420 :); have q423 := (Tropic.X.D.doneNeg q17 true q406 q107 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q101 q30) q421 q58 q422 :);
                        have q424 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minY q17 q2 q3) q423 :); have q425 := (Tropic.X.D.good _ _ q20 _ _ _ q58 (Tropic.Step.of_zero _ _ true q424) :); have q426 := (Tropic.X.D.plus _ _ _ _ _ _
                        (Tropic.X.D.negate _ _ _ _ _ q425 q60) q75 q83 :); have q433 := (fun (q429 : ¬Tropic.Cmp q17 q18 q19 q95) => have q430 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.plus q17 _ q19 q107 q109 _
                        (@Tropic.X.D.negate q17 _ q19 _ q107 (@Tropic.X.D.good q17 _ q19 _ q406 _ q58 (Tropic.Step.of_zero _ _ true q424)) q60) q28 q110) (@Tropic.X.D.plus q17 _ q19 _ q98 _ q100 (@Tropic.X.D.negate q17 _ q19 q68 q98
                        (@Tropic.X.D.small q17 _ q19 _ q95 q68 q96 q429) q97) q105) q113 :); have q431 := (@Iff.mpr _ (Tropic.Good q17 true true q19) (Tropic.Op.leSub q17 q3 q5) (Tropic.X.D.doneNeg _ _ _ _ _ q430 q43 q46) :); (Iff.mp
                        (Iff.refl (¬q3 ≤ q5)) (And.right qi1) q431 :) :); have q435 := (fun (q428 : ¬Tropic.Good q17 false false q93) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q433) q52
                        (Tropic.Op.maxComp q17 q7 q74 q428) :); have q436 := (Tropic.X.D.good _ _ q90 _ _ _ q73 (Classical.byContradiction q435) :); have q437 := (Tropic.X.D.negate _ _ _ _ _
                        (Tropic.X.D.good _ false q90 true _ _ q58 q424) q60 :); have q438 := (Tropic.X.D.plus _ _ _ _ _ _ q437 (Tropic.X.D.plus _ _ _ _ _ _ q91 q436 q123) q126 :); have q443 := (fun (q439 : ¬Tropic.Cmp q17 q18 q86 q140) =>
                        have q440 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.plus q17 _ q86 _ q107 q168 q164 (@Tropic.X.D.negate q17 _ q86 _ q107 (@Tropic.X.D.good q17 _ q86 _ q406 _ q58 (Tropic.Step.of_zero _ _ true q424)) q60) q169)
                        (@Tropic.X.D.plus q17 _ q86 _ _ _ (@Tropic.X.D.negate q17 _ q86 _ _ (@Tropic.X.D.small q17 _ q86 _ q140 _ q171 q439) q173) q175 q181) q184 :); have q441 := (Tropic.X.D.doneNeg _ _ _ _ _ q440
                        (Tropic.X.NF.one q17) q128 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q149) q152 (Tropic.Step.sign_zero _ _ q158 q441) :) :); have q444 := (Tropic.Step.cmp_link _ _ _ _
                        (Classical.byContradiction q443) q189 :); have q445 := (Tropic.X.D.good _ false q90 false _ _ q138 (Tropic.Op.minComp q17 q2 q9 q444) :); have q462 := (fun (q447 : ¬Tropic.Good q17 false false q195) =>
                        have q449 := (fun (q448 : ¬Tropic.Good q17 false false q193) => q447 (Tropic.Op.minComp q17 q5 q9 q448) :); have q450 := (Tropic.X.D.good _ false q90 true _ _ q202 (Classical.byContradiction q449) :);
                        have q455 := (fun (q452 : ¬Tropic.Cmp q17 q18 q195 q219) => have q453 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.negate q17 _ q195 _ _ (@Tropic.X.D.good q17 _ q195 _ _ _ q138 (@Tropic.Step.of_zero q17 _ _
                        (Tropic.Op.minComp q17 q2 q9 q444))) q234) (@Tropic.X.D.plus q17 _ q195 _ q222 _ q224 (@Tropic.X.D.negate q17 _ q195 q211 q222 (@Tropic.X.D.small q17 _ q195 _ q219 q211 q220 q452) q221) q230) q239 :);
                        have q454 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minY q17 q5 q9) (Tropic.X.D.doneNeg _ _ _ _ _ q453 q242 q246) :); (q447 q454 :) :); have q457 := (fun (q451 : ¬Tropic.Good q17 false false q85) =>
                        Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q455) q447 (Tropic.Op.maxComp q17 q12 q74 q451) :); have q458 := (Tropic.X.D.good _ false q90 true _ _ q216 (Classical.byContradiction q457) :);
                        have q459 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q450 q204) (Tropic.X.D.negate _ _ _ _ _ q458 q253) q260 :); have q460 := (Tropic.X.D.plus _ _ _ _ _ _ q438
                        (Tropic.X.D.plus _ _ _ _ _ _ q445 q459 q268) q276 :); have q461 := (@Iff.mpr (q14 = 1) (Tropic.Good q17 false false q90) (Tropic.Op.eqSub q17 q14 q86) (Tropic.X.D.donePos _ _ _ _ q460 q285) :); (q1 q461 :) :);
                        have q463 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q462) :); have q464 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q193 _ _ _ q242 q463) q289 :);
                        have q465 := (Tropic.X.D.plus _ _ _ _ _ _ q464 (Tropic.X.D.good _ true q193 false _ _ q298 q295) q302 :); have q467 := (fun (q446 : ¬Tropic.Good q17 true true q193) => q446
                        (Tropic.X.D.doneNeg _ _ _ _ _ q465 q202 q304) :); have q468 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minX q17 q5 q9) (Classical.byContradiction q467) :); have q469 := (Tropic.X.D.negate _ _ _ _ _
                        (Tropic.X.D.good _ false q90 true _ _ q202 q468) q204 :); have q473 := (fun (q427 : Tropic.Good q17 false false q85) => have q470 := (Tropic.X.D.plus _ _ _ _ _ _ q469 (@Tropic.X.D.negate q17 _ q90 _ _
                        (@Tropic.X.D.good q17 _ q90 _ q85 _ q216 q427) q253) q260 :); have q471 := (Tropic.X.D.plus _ _ _ _ _ _ q438 (Tropic.X.D.plus _ _ _ _ _ _ q445 q470 q268) q276 :); have q472 := (@Iff.mpr (q14 = 1)
                        (Tropic.Good q17 false false q90) (Tropic.Op.eqSub q17 q14 q86) (Tropic.X.D.donePos _ _ _ _ q471 q285) :); (q1 q472 :) :); have q474 := (Tropic.Step.of_zero _ q219 true (Tropic.Op.maxComp q17 q12 q74 q473) :);
                        have q475 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q20 _ _ _ q220 q474) q221 :); have q479 := (Tropic.X.D.plus _ _ _ _ _ _ q333 (@Tropic.X.D.negate q17 _ q86 _ _ (@Tropic.X.D.good q17 _ q86 _ q93 _ q73
                        (@Tropic.Step.of_zero q17 q93 _ (Classical.byContradiction q435))) q337) q342 :); have q482 := (fun (q480 : Tropic.Cmp q17 q18 q86 q195) => Tropic.Step.cmp_link _ _ _ _ q480 q189 (Classical.byContradiction q462) :);
                        have q483 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q242 q482) q289 :); have q488 := (fun (q478 : ¬Tropic.Promo q17 false q86 q330) => have q484 := (Tropic.X.D.plus _ _ _ _ _ _
                        (Tropic.X.D.plus _ _ _ _ _ _ q351 q483 q357) (@Tropic.X.D.plus q17 _ q86 q211 _ q361 q358 (@Tropic.X.D.lack q17 q86 _ q330 _ q363 q478) q365) q372 :); have q485 := (Tropic.X.D.plus _ _ _ _ _ _
                        (Tropic.X.D.plus _ _ _ _ _ _ q343 q479 q349) q484 q377 :); have q486 := (Tropic.X.D.doneNeg _ _ _ _ _ q485 (Tropic.X.NF.one q17) q128 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q149) q152
                        (Tropic.Step.sign_zero _ _ q158 q486) :) :); have q491 := (fun (q477 : ¬Tropic.Good q17 true true q90) => have q489 := (Tropic.X.Gap.pos _ _ (Tropic.X.G.gap _ _ _ q326 rfl) q477 :); (Tropic.Step.promo_sign _ _ _ _
                        (Classical.byContradiction q488) q489 :) :); have q494 := (fun (q476 : Tropic.Good q17 true false q90) => have q492 := (Tropic.Step.sign_zero _ _ q476 (Classical.byContradiction q491) :); have q493 := (@Iff.mpr
                        (q14 = 1) (Tropic.Good q17 false false q90) (Tropic.Op.eqSub q17 q14 q86) q492 :); (q1 q493 :) :); have q495 := (Tropic.X.Gap.neg _ _ (Tropic.X.G.gap _ _ _ q326 rfl) q494 :);
                        have q496 := (Tropic.X.D.good _ true q20 true _ _ (@Tropic.X.NF.add q17 q90 q86 _ _ q130 q280 rfl q285 (Tropic.X.NF.one q17) q284) q495 :); have q497 := (Tropic.X.D.plus _ _ _ _ _ _ q475
                        (Tropic.X.D.negate _ _ _ _ _ q496 q389) q393 :); have q498 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q426 q497 q398) q33 q400 :); have q499 := (Tropic.Step.sign_zero _ _
                        (Tropic.Op.minY q17 q5 q3) q498 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) q52 q499 :)
                      exact Classical.byContradiction q501)
                   | (set_option backward.isDefEq.respectTransparency false in
                      rename_i qi1
                      let q2 : (Hy ℝ) := hintCast (hfloor x)
                      let q3 : (Hy ℝ) := hintCast (mark R i)
                      let q4 := min q2 q3
                      let q5 : (Hy ℝ) := hintCast (hfloor y)
                      let q6 := min q5 q3
                      let q7 := q4 - q6
                      let q8 := max q7 0
                      let q9 := q3 - 1
                      let q10 := min q2 q9
                      let q11 := min q5 q9
                      let q12 := q10 - q11
                      let q13 := max q12 0
                      let q14 := q8 - q13
                      have q16 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q17 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q16 }
                      let q18 := Tropic.Step.two q17
                      have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      let q20 := Tropic.Step.one q17
                      have q22 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))
                      have q23 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q17) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q22 rfl
                      let q24 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))
                      have q25 := Tropic.X.NF.scale q17 q20 2 q24 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))) 0 2 1 0 rfl (Tropic.Op.castRow q17 2) (Tropic.X.NF.one q17) q23
                      have q28 := fun (q15 : ¬Tropic.Cmp q17 q18 2 q20) => have q21 := (Tropic.X.D.small _ false _ false q20 _ (Tropic.X.NF.one q17) q15 :); have q26 := (Tropic.X.D.donePos _ _ _ _
                        (Tropic.X.D.scale _ _ _ _ _ _ _ _ q21 q23) q25 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q17 2) (Tropic.Step.of_zero _ _ true q26) :)
                      have q31 := fun (q29 : Tropic.Good q17 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q17 2) (Tropic.Step.of_zero _ _ true q29)
                      have q34 := fun (q32 : ¬Tropic.Good q17 true false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q17 2) (Tropic.Step.sign_cover _ _ q32)
                      have q35 := Tropic.X.D.good _ _ q20 _ _ _ q25 (Classical.byContradiction q34)
                      have q36 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q17) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
                      have q37 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q35 q36) (Tropic.X.NF.one q17)
                      let q38 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q6 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))
                      have q39 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let q40 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q5 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))
                      let q41 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) q40
                      have q42 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) q41
                      have q43 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q39 q42
                      have q44 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q5 q6) (Tropic.X.NF.atom q17 q5) (Tropic.X.NF.atom q17 q6) q43
                      have q45 := Tropic.X.D.good _ true q20 false _ _ q44 (Tropic.Op.minX q17 q5 q3)
                      let q47 := Tropic.Op.sub q17 q3 q6
                      let q49 := Tropic.Op.sub q17 q5 q6
                      have q53 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q54 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17))
                      have q55 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q53 q39 q54
                      let q58 := Tropic.Op.sub q17 q3 q5
                      let q61 := Tropic.Op.sub q17 q3 q2
                      let q62 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q4 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))
                      have q63 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q62 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let q64 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))
                      let q65 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) q64
                      have q66 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) q65
                      have q67 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q63 q66
                      have q68 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q2 q4) (Tropic.X.NF.atom q17 q2) (Tropic.X.NF.atom q17 q4) q67
                      have q69 := Tropic.X.D.good _ true q20 false _ _ q68 (Tropic.Op.minX q17 q2 q3)
                      let q72 := Tropic.Op.sub q17 q3 q4
                      let q74 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q3 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))
                      let q75 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) q74
                      have q76 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) q75
                      have q77 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q63 q76
                      have q78 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q3 q4) (Tropic.X.NF.atom q17 q3) (Tropic.X.NF.atom q17 q4) q77
                      have q79 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q80 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q63 q79 q54
                      let q82 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) q74
                      have q83 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) q82
                      have q84 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q63 q83
                      have q85 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q82 q65
                      have q86 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q84 q85
                      let q88 := Tropic.Op.sub q17 q2 q10
                      have q89 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q31
                      have q91 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q92 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q91 q76
                      let q93 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))
                      let q94 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q93 q75
                      have q95 := Tropic.X.NF.sub q17 q3 q20 q9 q75 q24 q94 (Tropic.Op.subRow q17 q3 q20) (Tropic.X.NF.atom q17 q3) (Tropic.X.NF.one q17) q92
                      have q96 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) q94
                      let q97 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q10 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))
                      have q98 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q97 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q99 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q98 q96
                      have q100 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q9 q10) q95 (Tropic.X.NF.atom q17 q10) q99
                      have q102 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q91 q79 q54
                      let q103 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) q97
                      let q104 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q24 q82
                      let q105 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) q97
                      have q106 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q17) q94 q103 q104 q105 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) (@Cash.Proof.z (Hy ℝ)
                        (Tropic.X.NF.setup q17)) q102 q98 q54
                      have q108 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q64 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q109 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) q75
                      let q110 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) q64
                      have q111 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q17) q75 q110 q65 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q75 q108 q109
                      have q112 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q3 q2) (Tropic.X.NF.atom q17 q3) (Tropic.X.NF.atom q17 q2) q111
                      have q113 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q75 q110
                      have q114 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q17) q94 q110 q24 q75 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q75 q110) q92 q113
                      have q115 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q61 q20) q112 (Tropic.X.NF.one q17) q114
                      have q116 := Tropic.X.G.sub _ _ _ _ _ (XRTrop.hInt (mark R i)) (XRTrop.hInt (hfloor x)) (Tropic.Op.subRow q17 q3 q2)
                      have q118 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q119 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q74 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q120 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q118 q119 q54
                      have q121 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q105 q110
                      let q122 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q105 q110
                      have q123 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) q122
                      have q124 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q120 q121 q123
                      have q126 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q97 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q127 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q17) q105 q110 q103 q65 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) (@Cash.Proof.z (Hy ℝ)
                        (Tropic.X.NF.setup q17)) q126 q108 q54
                      have q128 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q98 q66
                      let q129 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q103 q65
                      have q130 := Tropic.X.NF.sub q17 q2 q10 q88 q65 q105 q129 (Tropic.Op.subRow q17 q2 q10) (Tropic.X.NF.atom q17 q2) (Tropic.X.NF.atom q17 q10) q128
                      have q135 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q136 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q98 q135 q54
                      have q138 := Tropic.X.D.good _ true q20 false _ _ q100 (Tropic.Op.minY q17 q2 q9)
                      have q139 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) q110
                      have q140 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q17) q105 q110 q103 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q110 q126 q139
                      have q141 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q94 q110
                      let q142 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q94 q110
                      have q143 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q17) q94 q103 q122 q110 q142 q140 q141
                      have q144 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) q93
                      have q145 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q119 q144
                      have q146 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q17) q82 q65 q94 q110 q93 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q93 q145 q135 q144
                      have q151 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q39 q109
                      have q152 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q3 q6) (Tropic.X.NF.atom q17 q3) (Tropic.X.NF.atom q17 q6) q151
                      have q153 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q79 q39 q54
                      let q155 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) q62
                      have q156 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) q155
                      have q157 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q39 q156
                      have q158 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q4 q6) (Tropic.X.NF.atom q17 q4) (Tropic.X.NF.atom q17 q6) q157
                      have q159 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      let q160 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q8 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))
                      let q161 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) q160
                      have q162 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) q161
                      have q163 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q63 q162
                      have q164 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) q161
                      have q165 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q163 q159 q164
                      have q166 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q8 q7) (Tropic.X.NF.atom q17 q8) q158 q165
                      let q168 := Tropic.Op.sub q17 q8 q7
                      let q169 := Tropic.Step.zero q17
                      have q174 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q63 q135 q54
                      have q176 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q160 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q177 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) _ (Tropic.Op.subRow q17 q8 q169) (Tropic.X.NF.atom q17 q8) rfl q164
                      let q178 := Tropic.Op.sub q17 q8 q169
                      have q181 := Tropic.X.D.good _ true q168 false _ _ q44 (Tropic.Op.minX q17 q5 q3)
                      let q182 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) q38
                      let q183 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q41 q182
                      let q184 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) q160
                      have q185 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q17) q183 q184
                      have q186 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q155 q184
                      have q187 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q110 q183
                      let q188 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q155 q184
                      let q189 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q110 q183
                      have q190 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q188 q189
                      have q191 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q186 q187 q190
                      have q193 := Tropic.X.D.good _ true q168 false _ _ q130 (Tropic.Op.minX q17 q2 q9)
                      let q195 := Tropic.Op.sub q17 q5 q11
                      let q197 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q11 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))
                      have q198 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q197 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q199 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q198 q96
                      have q200 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q9 q11) q95 (Tropic.X.NF.atom q17 q11) q199
                      let q202 := Tropic.Op.sub q17 q13 q169
                      have q203 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q102 q198 q54
                      have q205 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) q105
                      let q206 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) q197
                      let q207 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) q197
                      have q208 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q17) q206 q105 q207 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q105 q198 q205
                      have q209 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q10 q11) (Tropic.X.NF.atom q17 q10) (Tropic.X.NF.atom q17 q11) q208
                      have q210 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q197 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      let q211 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q13 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))
                      let q212 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) q211
                      have q213 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) q212
                      have q214 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q210 q213
                      have q215 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) q212
                      have q216 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q214 q98 q215
                      have q217 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q13 q12) (Tropic.X.NF.atom q17 q13) q209 q216
                      let q219 := Tropic.Op.sub q17 q13 q12
                      have q220 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) _ (Tropic.Op.subRow q17 q13 q169) (Tropic.X.NF.atom q17 q13) rfl q215
                      have q222 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q211 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      let q223 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) q211
                      have q225 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q161 q223
                      let q226 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q161 q223
                      have q228 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q211 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q229 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q17) q161 q223 q212 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q161 q228 q164
                      have q230 := Tropic.X.NF.sub q17 q8 q13 q14 q161 q212 q226 (Tropic.Op.subRow q17 q8 q13) (Tropic.X.NF.atom q17 q8) (Tropic.X.NF.atom q17 q13) q229
                      have q234 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q210 q222 q54
                      let q235 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q207 q212
                      let q236 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q206 q223
                      have q237 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q17) q235 q103 q236 q105 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) (@Cash.Proof.z (Hy ℝ)
                        (Tropic.X.NF.setup q17)) q234 q98 q54
                      have q239 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) q223
                      have q240 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q17) q206 q223 q207 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q223 q210 q239
                      have q241 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q223 q105
                      let q242 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q223 q105
                      have q243 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q17) q236 q105 q207 q223 q242 q240 q241
                      have q244 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q104 q242
                      have q245 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q243 q244
                      have q246 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) q223
                      have q247 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q17) q223 q105 q103 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q223 q98 q246
                      have q248 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q17) q94 q103 q104 q242 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q223 q223 q102 q247 q239
                      have q249 := Tropic.X.D.good _ true q202 false _ _ q100 (Tropic.Op.minY q17 q2 q9)
                      have q256 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) q41
                      have q257 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q17) q206 q41 q207 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q41 q198 q256
                      let q258 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q206 q41
                      have q259 := Tropic.X.NF.sub q17 q5 q11 q195 q41 q207 q258 (Tropic.Op.subRow q17 q5 q11) (Tropic.X.NF.atom q17 q5) (Tropic.X.NF.atom q17 q11) q257
                      have q260 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q198 q53 q54
                      let q262 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) q40
                      have q263 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q65 q262
                      let q264 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q65 q262
                      have q265 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q103 q264
                      have q266 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q263 q265
                      let q267 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q103 q264
                      have q268 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q207 q267
                      have q269 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q266 q268
                      have q270 := Tropic.X.D.good _ true q168 false _ _ q220 (Tropic.Op.maxY q17 q12 q169)
                      have q272 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) q206
                      have q273 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q17) q206 q223 q212 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q206 q228 q272
                      have q274 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q206 q105
                      let q275 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q206 q105
                      have q276 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q17) q236 q105 q212 q206 q275 q273 q274
                      have q277 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) q264
                      have q278 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q17) q103 q264 q105 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q264 q98 q277
                      have q279 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q17) q207 q267 q206 q105 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q264 q264 q210 q278 q277
                      have q281 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) q182
                      have q282 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q17) q41 q182 q262 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q182 q53 q281
                      have q283 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q17) q110 q183 q65 q262 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q182 q182 q108 q282 q281
                      have q284 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q188 q182
                      have q285 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q17) q188 q189 q264 q182 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q188 q182) q283 q284
                      have q286 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q287 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q160 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let q288 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) q62
                      have q289 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q17) q155 q184 q288 q161 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) (@Cash.Proof.z (Hy ℝ)
                        (Tropic.X.NF.setup q17)) q286 q287 q54
                      have q290 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q289 q39 q54
                      have q295 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q63 q176 q54
                      let q296 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q288 q161
                      let q297 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) q38
                      have q298 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q17) q296 q297 q188 q182 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) (@Cash.Proof.z (Hy ℝ)
                        (Tropic.X.NF.setup q17)) q295 q159 q54
                      have q300 := Tropic.X.D.good _ true q72 false _ _ q177 (Tropic.Op.maxY q17 q7 q169)
                      have q301 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q287 q156
                      have q302 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q155 q182
                      have q303 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q17) q188 q182 q161 q155 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q155 q182) q301 q302
                      have q304 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q17) q82 q155
                      let q305 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q155 q82
                      have q306 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) q305
                      have q307 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q304 q159 q306
                      have q309 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q286 q119 q54
                      have q320 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) q262
                      have q321 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q17) q262 q297 q182 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q262 q159 q320
                      have q322 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q188 q262
                      let q323 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q262 q297
                      have q324 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q17) q188 q182 q323 q262 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q188 q262) q321 q322
                      have q325 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) q184
                      have q326 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q17) q155 q184 q288 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q184 q63 q325
                      have q327 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q184 q264
                      let q328 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q184 q264
                      have q329 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q17) q288 q65 q188 q262 q184 q264 q328 q326 q263 q327
                      have q333 := Tropic.X.D.good _ true q20 false _ _ q259 (Tropic.Op.minX q17 q5 q9)
                      have q334 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q110 q41
                      let q335 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q110 q41
                      have q336 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q105 q335
                      have q337 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q334 q336
                      let q338 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q105 q335
                      have q339 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q206 q338
                      have q340 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q337 q339
                      have q342 := Tropic.X.G.lo _ _ _ _ (XRTrop.hInt (hfloor x)) (XRTrop.hInt (mark R i))
                      have q343 := Tropic.X.G.lo _ _ _ _ (XRTrop.hInt (hfloor y)) (XRTrop.hInt (mark R i))
                      have q344 := Tropic.X.G.sub _ _ _ _ _ q342 q343 (Tropic.Op.subRow q17 q4 q6)
                      have q345 := Tropic.X.G.hi _ _ _ q169 q344 (Tropic.X.G.zero q17 XRTrop.discrete)
                      have q346 := Tropic.X.G.sub _ _ _ q20 q9 (XRTrop.hInt (mark R i)) (Tropic.X.G.one q17 XRTrop.discrete) (Tropic.Op.subRow q17 q3 q20)
                      have q347 := Tropic.X.G.lo _ _ _ _ (XRTrop.hInt (hfloor x)) q346
                      have q348 := Tropic.X.G.lo _ _ _ _ (XRTrop.hInt (hfloor y)) q346
                      have q349 := Tropic.X.G.sub _ _ _ _ _ q347 q348 (Tropic.Op.subRow q17 q10 q11)
                      have q350 := Tropic.X.G.hi _ _ _ q169 q349 (Tropic.X.G.zero q17 XRTrop.discrete)
                      have q351 := Tropic.X.G.sub q17 XRTrop.discrete q8 q13 q14 q345 q350 (Tropic.Op.subRow q17 q8 q13)
                      have q354 := Tropic.X.D.good _ true q14 false _ _ q44 (Tropic.Op.minX q17 q5 q3)
                      have q355 := Tropic.X.D.good _ true q14 false _ _ q166 (Tropic.Op.maxX q17 q7 q169)
                      have q356 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q296 q41
                      have q357 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q17) q296 q297 q183 q41 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q296 q41) q43 q356
                      have q358 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q286 q162
                      have q359 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q161 q335
                      let q360 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q161 q335
                      have q361 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q17) q155 q110 q296 q41 q161 q335 q360 q358 q334 q359
                      have q363 := Tropic.X.D.good _ true q14 false _ _ q130 (Tropic.Op.minX q17 q2 q9)
                      have q366 := Tropic.X.D.good _ true q195 false _ _ q68 (Tropic.Op.minX q17 q2 q3)
                      have q369 := Tropic.X.D.good _ true q195 false _ _ q177 (Tropic.Op.maxY q17 q7 q169)
                      have q371 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q207 q110
                      let q372 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q207 q110
                      have q373 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) q372
                      have q374 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q120 q371 q373
                      have q376 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q161 q372
                      have q378 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) q262
                      have q379 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q17) q65 q262 q110 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q262 q135 q378
                      have q380 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q207 q262
                      let q381 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q207 q262
                      have q382 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q17) q207 q110 q264 q262 q381 q379 q380
                      have q383 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) q381
                      have q384 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q287 q382 q383
                      have q386 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q387 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q210 q386 q54
                      have q396 := Tropic.X.D.good _ true q178 false _ _ q68 (Tropic.Op.minX q17 q2 q3)
                      have q401 := Tropic.X.D.good _ true q178 false _ _ q217 (Tropic.Op.maxX q17 q12 q169)
                      have q402 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) q207
                      have q403 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q17) q207 q212 q223 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q207 q222 q402
                      have q404 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q207 q103
                      let q405 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q207 q103
                      have q406 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q17) q235 q103 q223 q207 q405 q403 q404
                      have q407 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) q335
                      have q408 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q17) q105 q335 q103 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q335 q126 q407
                      have q409 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q17) q206 q338 q207 q103 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q335 q335 q198 q408 q407
                      have q411 := Tropic.X.D.good _ true q178 false _ _ q259 (Tropic.Op.minX q17 q5 q9)
                      have q413 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q135 q386 q54
                      have q414 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) q184
                      have q415 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q17) q184 q264 q335 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q184 q413 q414
                      have q425 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q17) q262 q105
                      let q426 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q105 q262
                      have q427 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q223 q426
                      have q428 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q240 q425 q427
                      have q429 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q98 q263 q277
                      have q430 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q223 q264
                      let q431 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q223 q264
                      have q432 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q17) q223 q426 q129 q264 q431 q429 q430
                      have q434 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q108 q53 q54
                      have q435 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q17) q223 q264 q335 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q223 q434 q246
                      have q436 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q17) q161 q335 q431 q223 q226 q435 q225
                      have q442 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q91 q162
                      let q443 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q93 q161
                      have q444 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q17) q443 q223 q24 q161 q226 q442 q225
                      have q445 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q14 q20) q230 (Tropic.X.NF.one q17) q444
                      have q446 := Tropic.X.D.good _ true q20 false _ _ q217 (Tropic.Op.maxX q17 q12 q169)
                      have q447 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q443 q405
                      have q448 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q17) q443 q223 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q235 q103) q405 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q443 q405) q406 q447
                      have q450 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q443 q335
                      let q451 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q443 q335
                      have q452 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q17) q443 q405 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q206 q338) q335 q451 q409 q450
                      have q454 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q287 q144
                      have q455 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q17) q184 q264 q443 q335 q93 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q93 q454 q413 q144
                      have q465 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q386 q109
                      let q466 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q75 q262
                      have q467 := Tropic.X.NF.sub q17 q3 q5 q58 q75 q41 q466 (Tropic.Op.subRow q17 q3 q5) (Tropic.X.NF.atom q17 q3) (Tropic.X.NF.atom q17 q5) q465
                      have q468 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q79 q386 q54
                      let q469 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q82 q41
                      have q471 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) q297
                      have q472 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q17) q262 q297 q41 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q297 q386 q471
                      have q473 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q82 q297
                      let q474 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q82 q297
                      have q475 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q17) q82 q41 q323 q297 q474 q472 q473
                      have q476 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q119 q159 q54
                      have q480 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q82 q41
                      have q481 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q17) q82 q297 q183 q41 q469 q43 q480
                      have q490 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q17) q82 q184
                      let q491 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q184 q82
                      have q492 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q155 q491
                      have q493 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q490 q492
                      have q494 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q155 q491)
                      have q495 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q493 q159 q494
                      have q496 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q79 q414
                      have q497 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q17) q288 q75 q155 q491 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) q184 q184 q63 q496 q325
                      have q498 := Tropic.X.D.good _ true q178 false _ _ q78 (Tropic.Op.minY q17 q2 q3)
                      have q517 := Tropic.X.D.good _ true q20 false _ _ q200 (Tropic.Op.minY q17 q5 q9)
                      have q518 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q210 q378
                      have q519 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q94 q262
                      let q520 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q94 q262
                      have q521 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q17) q94 q206 q381 q262 q520 q518 q519
                      have q522 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q145 q53 q144
                      have q526 := fun (q1 : ¬q14 = 0) => have q459 := (fun (q60 : ¬Tropic.Good q17 true true q61) => have q117 := (Tropic.X.Gap.pos _ _ (Tropic.X.G.gap _ _ _ q116 rfl) q60 :); have q132 := (fun
                        (q90 : ¬Tropic.Good q17 false false q88) => have q101 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q17 q2 q9 q90) :); have q107 := (Tropic.X.D.negate _ _ _ _ _
                        (Tropic.X.D.good _ _ q88 _ _ _ q100 q101) q106 :); have q125 := (Tropic.X.D.plus _ _ _ _ _ _ q107 (Tropic.X.D.good _ true q88 false _ _ q115 q117) q124 :); have q131 := (Tropic.Step.sign_zero _ _
                        (Tropic.Op.minX q17 q2 q9) (Tropic.X.D.doneNeg _ _ _ _ _ q125 q130 q127) :); (q90 q131 :) :); have q134 := (fun (q87 : Tropic.Cmp q17 q18 q20 q88) => Tropic.Step.cmp_link _ _ _ _ q87 q89
                        (Classical.byContradiction q132) :); have q137 := (Tropic.X.D.negate q17 true q20 q129 q122 (Tropic.X.D.small _ true _ true _ _ q130 q134) q136 :); have q150 := (fun (q73 : ¬Tropic.Cmp q17 q18 q20 q72) =>
                        have q81 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q78 q73) q80 :); have q147 := (Tropic.X.D.plus q17 true q20 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q82 q65) q142 q93
                        (Tropic.X.D.plus _ _ _ _ _ _ q69 q81 q86) (Tropic.X.D.plus _ _ _ _ _ _ q137 q138 q143) q146 :); have q148 := (Tropic.X.D.doneNeg _ _ _ _ _ q147 (Tropic.X.NF.one q17) q91 :); (Tropic.Step.cmp_link _ _ _ _
                        (Classical.byContradiction q28) q31 (Tropic.Step.sign_zero _ _ q37 q148) :) :); have q172 := (fun (q170 : ¬Tropic.Good q17 false false (Tropic.Op.sub q17 q2 q4)) => Tropic.Step.cmp_link _ _ _ _
                        (Classical.byContradiction q150) q89 (Tropic.Op.minComp q17 q2 q3 q170) :); have q173 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q172) :); have q175 := (Tropic.X.D.negate _ _ _ _ _
                        (Tropic.X.D.good _ _ q168 _ _ _ q68 q173) q174 :); have q293 := (fun (q167 : ¬Tropic.Good q17 false false q168) => have q179 := (Tropic.Step.of_zero _ q178 true (Tropic.Op.maxComp q17 q7 q169 q167) :);
                        have q180 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q168 _ _ _ q177 q179) q176 :); have q192 := (Tropic.X.D.plus _ _ _ _ _ _ q175 (Tropic.X.D.plus _ _ _ _ _ _ q181 q180 q185) q191 :);
                        have q196 := (Tropic.X.D.good _ false q14 false _ _ q177 (Tropic.Op.maxComp q17 q7 q169 q167) :); have q232 := (fun (q218 : ¬Tropic.Good q17 false false q219) =>
                        have q221 := (Tropic.X.D.good _ false q14 true _ _ q220 (Tropic.Op.maxComp q17 q12 q169 q218) :); have q224 := (Tropic.X.D.negate q17 false q14 q212 q223 q221 q222 :);
                        have q227 := (Tropic.X.D.plus q17 false q14 q161 q223 q226 q196 q224 q225 :); (q1 (Tropic.X.D.donePos q17 false q14 q226 q227 q230) :) :); have q233 := (Tropic.Step.of_zero _ _ true
                        (Classical.byContradiction q232) :); have q238 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q202 _ _ _ q217 q233) q237 :); have q254 := (fun (q194 : ¬Tropic.Good q17 false false q195) =>
                        have q201 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q17 q5 q9 q194) :); have q204 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q202 _ _ _ q200 q201) q203 :);
                        have q250 := (Tropic.X.D.plus _ _ _ _ _ _ q249 (Tropic.X.D.plus _ _ _ _ _ _ q204 q238 q245) q248 :); have q251 := (Tropic.Step.sign_zero _ q202 (Tropic.Op.maxY q17 q12 q169)
                        (Tropic.X.D.doneNeg _ _ _ _ _ q250 q220 q228) :); have q252 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ false q14 true _ _ q220 q251) q222 :);
                        have q253 := (Tropic.X.D.plus q17 false q14 q161 q223 q226 q196 q252 q225 :); (q1 (Tropic.X.D.donePos _ _ _ _ q253 q230) :) :); have q255 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q254) :);
                        have q261 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q168 _ _ _ q259 q255) q260 :); have q271 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q17 _ q168 _ q219 _ q217 q233) q237 :);
                        have q280 := (Tropic.X.D.plus q17 true q168 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q207 q267) q275 q264 (Tropic.X.D.plus _ _ _ _ _ _ q193 q261 q269) (Tropic.X.D.plus _ _ _ _ _ _ q271 q270 q276) q279 :);
                        have q291 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q192 q280 q285) q166 q290 :); have q292 := (Tropic.Step.sign_zero _ q168 (Tropic.Op.maxX q17 q7 q169) q291 :); (q167 q292 :) :);
                        have q294 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q293) :); have q299 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q72 _ _ _ q166 q294) q298 :); have q313 := (fun
                        (q71 : ¬Tropic.Cmp q17 q18 q72 q47) => have q154 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q152 q71) q153 :); have q308 := (Tropic.X.D.plus _ _ _ _ _ _ q154
                        (Tropic.X.D.plus _ _ _ _ _ _ q299 q300 q303) q307 :); have q310 := (Tropic.X.D.doneNeg q17 true q72 q305 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q288 q75) q308 q78 q309 :);
                        have q311 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minY q17 q2 q3) q310 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q150) q89 q311 :) :); have q314 := (Tropic.Step.cmp_link _ _ _ _
                        (Classical.byContradiction q150) q89 :); have q316 := (fun (q70 : ¬Tropic.Good q17 false false q49) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q313) q314 (Tropic.Op.minComp q17 q5 q3 q70) :);
                        have q317 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q316) :); have q318 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q20 _ _ _ q44 q317) q55 :); have q319 := (Tropic.X.D.negate _ _ _ _ _
                        (@Tropic.X.D.good q17 _ q20 _ q168 _ q166 q294) q298 :); have q330 := (Tropic.X.D.plus _ _ _ _ _ _ q69 (Tropic.X.D.plus _ _ _ _ _ _ q318 q319 q324) q329 :); have q331 := (Tropic.Step.of_zero _ _ true
                        (Classical.byContradiction q132) :); have q332 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q20 _ _ _ q130 q331) q136 :); have q353 := (Tropic.X.D.negate _ _ _ _ _
                        (@Tropic.X.D.good q17 _ q14 _ _ _ q68 q173) q174 :); have q362 := (Tropic.X.D.plus _ _ _ _ _ _ q353 (Tropic.X.D.plus _ _ _ _ _ _ q354 q355 q357) q361 :); have q367 := (Tropic.X.D.negate _ _ _ _ _
                        (Tropic.X.D.good _ _ q195 _ _ _ q44 q317) q55 :); have q368 := (Tropic.X.D.plus _ _ _ _ _ _ q367 (@Tropic.X.D.negate q17 _ q195 _ _ (@Tropic.X.D.good q17 _ q195 _ q168 _ q166 q294) q298) q324 :); have q390 := (fun
                        (q365 : ¬Tropic.Good q17 false false q195) => have q370 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q17 _ q195 _ _ _ q200 (@Tropic.Step.of_zero q17 _ _ (@Tropic.Op.minComp q17 q5 q9 q365))) q203 :);
                        have q375 := (Tropic.X.D.plus _ _ _ _ _ _ q370 (Tropic.X.D.good _ true q195 false _ _ q115 q117) q374 :); have q377 := (Tropic.X.D.plus q17 true q195 q161 q372 (@Cash.Proof.node (Hy ℝ)
                        (Tropic.X.NF.setup q17) q161 q372) q369 q375 q376 :); have q385 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q366 q368 q329) q377 q384 :);
                        have q388 := (Tropic.X.D.doneNeg q17 true q195 q381 q258 q385 q259 q387 :); have q389 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minX q17 q5 q9) q388 :); (q365 q389 :) :); have q392 := (fun
                        (q364 : Tropic.Cmp q17 q18 q14 q195) => Tropic.Step.cmp_link _ _ _ _ q364 q1 (Classical.byContradiction q390) :); have q393 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q259 q392) q260 :);
                        have q397 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q178 _ _ _ q44 q317) q55 :); have q398 := (Tropic.X.D.plus _ _ _ _ _ _ q397 (@Tropic.X.D.negate q17 _ q178 _ _
                        (@Tropic.X.D.good q17 _ q178 _ q168 _ q166 q294) q298) q324 :); have q410 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q178 _ _ _ q130 q331) q136 :); have q421 := (fun
                        (q395 : ¬Tropic.Good q17 false false q219) => have q399 := (Tropic.Step.of_zero _ q202 true (Tropic.Op.maxComp q17 q12 q169 q395) :); have q400 := (Tropic.X.D.negate _ _ _ _ _
                        (Tropic.X.D.good _ _ q178 _ _ _ q220 q399) q222 :); have q412 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q410 q411 q340) (Tropic.X.D.plus _ _ _ _ _ _ q401 q400 q406) q409 :);
                        have q416 := (Tropic.X.D.plus q17 true q178 q328 q335 q184 (Tropic.X.D.plus _ _ _ _ _ _ q396 q398 q329) q412 q415 :); have q417 := (Tropic.Step.sign_zero _ q178 (Tropic.Op.maxY q17 q7 q169)
                        (Tropic.X.D.doneNeg _ _ _ _ _ q416 q177 q287) :); have q418 := (Tropic.X.D.good _ false q14 true _ _ q220 (Tropic.Op.maxComp q17 q12 q169 q395) :);
                        have q419 := (Tropic.X.D.negate q17 false q14 q212 q223 q418 q222 :); have q420 := (Tropic.X.D.plus q17 false q14 q161 q223 q226 (Tropic.X.D.good _ false q14 false _ _ q177 q417) q419 q225 :); (q1
                        (Tropic.X.D.donePos _ _ _ _ q420 q230) :) :); have q423 := (fun (q394 : Tropic.Cmp q17 q18 q14 q219) => Tropic.Step.cmp_link _ _ _ _ q394 q1 (Classical.byContradiction q421) :);
                        have q424 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q217 q423) q237 :); have q433 := (Tropic.X.D.plus _ _ _ _ _ _ q363 (Tropic.X.D.plus _ _ _ _ _ _ q393 q424 q428) q432 :);
                        have q437 := (Tropic.X.D.plus q17 true q14 q360 q431 q226 q362 q433 q436 :); have q439 := (fun (q352 : Tropic.Good q17 true true q14) => have q438 := (Tropic.Step.sign_zero _ _
                        (Tropic.X.D.donePos _ _ _ _ q437 q230) q352 :); (q1 q438 :) :); have q440 := (Tropic.X.Gap.pos _ _ (Tropic.X.G.gap _ _ _ q351 rfl) q439 :); have q441 := (fun (q341 : Tropic.Promo q17 false q20
                        (Tropic.Op.sub q17 q14 q20)) => Tropic.Step.promo_sign _ _ _ _ q341 q440 :); have q449 := (Tropic.X.D.plus _ _ _ _ _ _ q446 (Tropic.X.D.lack _ _ _ _ _ q445 q441) q448 :); have q453 := (Tropic.X.D.plus _ _ _ _ _ _
                        (Tropic.X.D.plus _ _ _ _ _ _ q332 q333 q340) q449 q452 :); have q456 := (Tropic.X.D.plus q17 true q20 q328 q451 q93 q330 q453 q455 :); have q457 := (Tropic.X.D.doneNeg _ _ _ _ _ q456 (Tropic.X.NF.one q17) q91 :);
                        (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q31 (Tropic.Step.sign_zero _ _ q37 q457) :) :); have q460 := (@Iff.mpr _ (Tropic.Good q17 true true q61) (Tropic.Op.leSub q17 q3 q2)
                        (Classical.byContradiction q459) :); have q462 := (fun (q59 : ¬q3 ≤ q5) => Iff.mp (@Iff.refl _) qi1 (And.intro q460 (@Iff.mpr _ _ (@Iff.refl _) q59)) :); have q463 := (@Iff.mp _ (Tropic.Good q17 true true q58)
                        (Tropic.Op.leSub q17 q3 q5) (Classical.byContradiction q462) :); have q464 := (fun (q57 : Tropic.Promo q17 true q47 q58) => Tropic.Step.promo_sign _ _ _ _ q57 q463 :);
                        have q470 := (Tropic.X.D.negate q17 true q47 q466 q469 (Tropic.X.D.lack _ _ _ _ _ q467 q464) q468 :); have q478 := (fun (q46 : ¬Tropic.Good q17 true true q47) => have q51 := (fun
                        (q48 : ¬Tropic.Good q17 false false q49) => have q50 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q17 q5 q3 q48) :); (q46 q50 :) :); have q52 := (Tropic.Step.of_zero _ _ true
                        (Classical.byContradiction q51) :); have q56 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q47 _ _ _ q44 q52) q55 :); have q477 := (Tropic.X.D.doneNeg q17 true q47 q474 (@Cash.Proof.node (Hy ℝ)
                        (Tropic.X.NF.setup q17) q75 q182) (Tropic.X.D.plus _ _ _ _ _ _ q56 q470 q475) q152 q476 :); (q46 q477 :) :); have q479 := (Tropic.X.D.good _ _ q20 _ _ _ q152 (Classical.byContradiction q478) :);
                        have q482 := (Tropic.X.D.plus q17 true q20 q183 q474 q469 q45 (Tropic.X.D.negate _ _ _ _ _ q479 q153) q481 :); have q489 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q17 _ q178 _ q47 _ q152
                        (Classical.byContradiction q478)) q153 :); have q501 := (fun (q484 : ¬Tropic.Good q17 false false q178) => have q486 := (fun (q485 : ¬Tropic.Good q17 false false q168) => q484 (Tropic.Op.maxComp q17 q7 q169 q485) :);
                        have q487 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q486) :); have q488 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q178 _ _ _ q166 q487) q298 :);
                        have q499 := (Tropic.X.D.plus _ _ _ _ _ _ q498 (Tropic.X.D.plus _ _ _ _ _ _ q489 q488 q495) q497 :); have q500 := (Tropic.Step.sign_zero _ q178 (Tropic.Op.maxY q17 q7 q169)
                        (Tropic.X.D.doneNeg _ _ _ _ _ q499 q177 q287) :); (q484 q500 :) :); have q502 := (Tropic.X.D.good _ _ q14 _ _ _ q177 (Classical.byContradiction q501) :); have q507 := (fun
                        (q504 : ¬Tropic.Good q17 false false q219) => have q505 := (Tropic.X.D.good _ false q14 true _ _ q220 (Tropic.Op.maxComp q17 q12 q169 q504) :); have q506 := (Tropic.X.D.plus _ _ _ _ _ _ q502
                        (Tropic.X.D.negate _ _ _ _ _ q505 q222) q225 :); (q1 (Tropic.X.D.donePos _ _ _ _ q506 q230) :) :); have q508 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q507) :);
                        have q509 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q202 _ _ _ q217 q508) q237 :); have q514 := (fun (q483 : ¬Tropic.Good q17 false false q195) => have q503 := (Tropic.X.D.negate _ _ _ _ _
                        (@Tropic.X.D.good q17 _ q202 _ _ _ q200 (@Tropic.Step.of_zero q17 _ _ (@Tropic.Op.minComp q17 q5 q9 q483))) q203 :); have q510 := (Tropic.X.D.plus _ _ _ _ _ _ q249
                        (Tropic.X.D.plus _ _ _ _ _ _ q503 q509 q245) q248 :); have q511 := (Tropic.Step.sign_zero _ q202 (Tropic.Op.maxY q17 q12 q169) (Tropic.X.D.doneNeg _ _ _ _ _ q510 q220 q228) :);
                        have q512 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ false q14 true _ _ q220 q511) q222 :); have q513 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q502 q512 q225) q230 :); (q1 q513 :) :);
                        have q515 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q514) :); have q516 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q20 _ _ _ q259 q515) q260 :);
                        have q523 := (Tropic.X.D.plus q17 true q20 q469 q520 q93 q482 (Tropic.X.D.plus _ _ _ _ _ _ q516 q517 q521) q522 :); have q524 := (Tropic.X.D.doneNeg _ _ _ _ _ q523 (Tropic.X.NF.one q17) q91 :);
                        (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q31 (Tropic.Step.sign_zero _ _ q37 q524) :)
                      exact Classical.byContradiction q526))

theorem spin_pair (X Y : E.Ray) (i j : ℤˢ) :
    (X.bend (spin G i)).pair (Y.bend (spin G j)) =
      (X.cut i ⊓ Y.cut j).dim - ((X.cut i).dim + (Y.cut j).dim)/2 + 1/4 := by
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Flag.pair (Flag.rescore (X.val w) (spin G i).run (spin G i).mono (spin G i).mod (spin G i).legal) (Flag.rescore (Y.val w) (spin G j).run (spin G j).mono (spin G j).mod (spin G j).legal) = Sub.dim
     ((X.val w).cut (hintCast i) ⊓ (Y.val w).cut (hintCast j)) - (Sub.dim ((X.val w).cut (hintCast i)) + Sub.dim ((Y.val w).cut (hintCast j))) / 2 + dim (E.V w) / 4 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Ray.stat_pair G κ C E (Ray.bend X (spin G i)) (Ray.bend Y (spin G j))
      have q2 := @Cut.stat_dim G κ C E (Ray.cut X (hintCast i) ⊓ Ray.cut Y (hintCast j))
      have q3 := Stat.add (@Cut.stat_dim G κ C E (Ray.cut X (hintCast i))) (@Cut.stat_dim G κ C E (Ray.cut Y (hintCast j)))
      have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
      have q6 := Stat.add (Stat.sub q2 (Stat.div q3 2)) (Stat.div (@stat_one G κ C E) 4)
      have q7 := @id (∀ (w : NSA.Obj.El E.Ω), Flag.pair ((Ray.bend X (spin G i)).val w) ((Ray.bend Y (spin G j)).val w) = Sub.dim ((Ray.cut X (hintCast i) ⊓ Ray.cut Y (hintCast j)).val w) - (Sub.dim ((Ray.cut X
        (hintCast i)).val w) + Sub.dim ((Ray.cut Y (hintCast j)).val w)) / 2 + dim (E.V w) / 4) q0
      exact Stat.same q1 q6 q7)); intro w; (suffices q0 : ∀ (x y : NSA.Obj.El (fixed Real)), Scale.Mod G x → Scale.Mod G y → @Eq (NSA.Obj.El (fixed Real)) (@HMul.hMul (NSA.Obj.El (fixed Real)) (NSA.Obj.El (fixed Real)) (NSA.Obj.El (fixed Real)) (@instHMul (NSA.Obj.El (fixed Real)) (@instMulHy Real Real.instMul)) (@Curve.run G (spin G i) x) (@Curve.run G (spin G j) y)) (@HAdd.hAdd (NSA.Obj.El (fixed Real)) (NSA.Obj.El (fixed Real)) (NSA.Obj.El (fixed Real)) (@instHAdd (NSA.Obj.El (fixed Real)) (@instAddHy Real Real.instAdd)) (@HSub.hSub (NSA.Obj.El (fixed Real)) (NSA.Obj.El (fixed Real)) (NSA.Obj.El (fixed Real)) (@instHSub (NSA.Obj.El (fixed Real)) (@instSubHy Real Real.instSub)) (@ite (NSA.Obj.El (fixed Real)) (And (@LE.le (NSA.Obj.El (fixed Real)) (@instLEHy Real Real.instLE) (@hintCast Real Real.instIntCast i) x) (@LE.le (NSA.Obj.El (fixed Real)) (@instLEHy Real Real.instLE) (@hintCast Real Real.instIntCast j) y)) (Classical.propDecidable (And (@LE.le (NSA.Obj.El (fixed Real)) (@instLEHy Real Real.instLE) (@hintCast Real Real.instIntCast i) x) (@LE.le (NSA.Obj.El (fixed Real)) (@instLEHy Real Real.instLE) (@hintCast Real Real.instIntCast j) y))) (@OfNat.ofNat (NSA.Obj.El (fixed Real)) (nat_lit 1) (@One.toOfNat1 (NSA.Obj.El (fixed Real)) (@instOneHy Real Real.instOne))) (@OfNat.ofNat (NSA.Obj.El (fixed Real)) (nat_lit 0) (@Zero.toOfNat0 (NSA.Obj.El (fixed Real)) (@instZeroHy Real Real.instZero)))) (@HDiv.hDiv (NSA.Obj.El (fixed Real)) (NSA.Obj.El (fixed Real)) (NSA.Obj.El (fixed Real)) (@instHDiv (NSA.Obj.El (fixed Real)) (@instDivHy Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))) (@HAdd.hAdd (NSA.Obj.El (fixed Real)) (NSA.Obj.El (fixed Real)) (NSA.Obj.El (fixed Real)) (@instHAdd (NSA.Obj.El (fixed Real)) (@instAddHy Real Real.instAdd)) (@ite (NSA.Obj.El (fixed Real)) (@LE.le (NSA.Obj.El (fixed Real)) (@instLEHy Real Real.instLE) (@hintCast Real Real.instIntCast i) x) (Classical.propDecidable (@LE.le (NSA.Obj.El (fixed Real)) (@instLEHy Real Real.instLE) (@hintCast Real Real.instIntCast i) x)) (@OfNat.ofNat (NSA.Obj.El (fixed Real)) (nat_lit 1) (@One.toOfNat1 (NSA.Obj.El (fixed Real)) (@instOneHy Real Real.instOne))) (@OfNat.ofNat (NSA.Obj.El (fixed Real)) (nat_lit 0) (@Zero.toOfNat0 (NSA.Obj.El (fixed Real)) (@instZeroHy Real Real.instZero)))) (@ite (NSA.Obj.El (fixed Real)) (@LE.le (NSA.Obj.El (fixed Real)) (@instLEHy Real Real.instLE) (@hintCast Real Real.instIntCast j) y) (Classical.propDecidable (@LE.le (NSA.Obj.El (fixed Real)) (@instLEHy Real Real.instLE) (@hintCast Real Real.instIntCast j) y)) (@OfNat.ofNat (NSA.Obj.El (fixed Real)) (nat_lit 1) (@One.toOfNat1 (NSA.Obj.El (fixed Real)) (@instOneHy Real Real.instOne))) (@OfNat.ofNat (NSA.Obj.El (fixed Real)) (nat_lit 0) (@Zero.toOfNat0 (NSA.Obj.El (fixed Real)) (@instZeroHy Real Real.instZero))))) (@OfNat.ofNat (NSA.Obj.El (fixed Real)) (nat_lit 2) (@instOfNatAtLeastTwo (NSA.Obj.El (fixed Real)) (nat_lit 2) (@instNatCastHy Real Real.instNatCast) (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@HDiv.hDiv (NSA.Obj.El (fixed Real)) (NSA.Obj.El (fixed Real)) (NSA.Obj.El (fixed Real)) (@instHDiv (NSA.Obj.El (fixed Real)) (@instDivHy Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))) (@OfNat.ofNat (NSA.Obj.El (fixed Real)) (nat_lit 1) (@One.toOfNat1 (NSA.Obj.El (fixed Real)) (@instOneHy Real Real.instOne))) (@OfNat.ofNat (NSA.Obj.El (fixed Real)) (nat_lit 4) (@instOfNatAtLeastTwo (NSA.Obj.El (fixed Real)) (nat_lit 4) (@instNatCastHy Real Real.instNatCast) (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) from (by
                                               set_option backward.isDefEq.respectTransparency false in
                                               let q1 := stageOf (X.val w) (Y.val w)
                                               have q2 := @Stage.Eval.x G κ C (E.V w) (X.val w) (Y.val w) q1
                                               have q3 := @Stage.Eval.y G κ C (E.V w) (X.val w) (Y.val w) q1
                                               have q4 := Stage.Mark.inf (Stage.Eval.cut q2 (hintCast i)) (Stage.Eval.cut q3 (hintCast j))
                                               have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                               have q6 := @Stage.Val.div _ _ _ _ _ _ _ _ 2 _ (@Stage.Val.add G κ C _ _ _ q1 _ _ _ _ (@Stage.Mark.dim G κ C _ _ _ q1 _ _ (Stage.Eval.cut q2 (hintCast i))) (@Stage.Mark.dim G κ C _ _ _ q1 _ _
                                                 (Stage.Eval.cut q3 (hintCast j))))
                                               have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                               have q8 := @Stage.Val.div _ _ _ _ _ _ _ _ 4 _ (@Stage.dim G κ C (E.V w) (X.val w) (Y.val w) q1)
                                               have q9 := Stage.Val.add (Stage.Val.sub (Stage.Mark.dim q4) q6) q8
                                               have q10 := Stage.Eval.rescore q2 _ (@Curve.mono G (spin G i)) (@Curve.mod G (spin G i)) (@Curve.legal G (spin G i))
                                               have q11 := Stage.Eval.rescore q3 _ (@Curve.mono G (spin G j)) (@Curve.mod G (spin G j)) (@Curve.legal G (spin G j))
                                               have q12 := @id (∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → @Eq (NSA.Obj.El (fixed ℝ)) ((spin G i).run x * (spin G j).run y) (@HAdd.hAdd
                                                 (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@ite (NSA.Obj.El (fixed ℝ))
                                                 (hintCast i ≤ x ∧ hintCast j ≤ y) (Classical.propDecidable (hintCast i ≤ x ∧ hintCast j ≤ y)) 1 0) (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
                                                 ((if hintCast i ≤ x then 1 else 0) + if hintCast j ≤ y then 1 else 0) (@Scale.R.val G 2))) (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ 1
                                                 (@Scale.R.val G 4)))) q0
                                               exact Stage.finish _ (Stage.eq (Stage.Eval.pair q10 q11) q9) q12))
  intro x y _ _
  rw [spin_run,spin_run]
  split_ifs with h k l <;> try norm_num
  all_goals grind

theorem spin_flip (h : X.Integral) (i) :
    X.bend (spin G i).flip = X.bend (spin G (1-i)) := by
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Flag.rescore (X.val w) (Curve.flip (spin G i)).run (Curve.flip (spin G i)).mono (Curve.flip (spin G i)).mod (Curve.flip (spin G i)).legal = Flag.rescore (X.val w) (spin G (1 - i)).run (spin G
     (1 - i)).mono (spin G (1 - i)).mod (spin G (1 - i)).legal from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @id (∀ (w : NSA.Obj.El E.Ω), (Ray.bend X (Curve.flip (spin G i))).val w = (Ray.bend X (spin G (1 - i))).val w) q0
      exact Ray.pilot_eq _ _ q1)); intro w; (suffices q0 : ∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → (@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor x)) x) → (Curve.flip (spin G i)).run x = (spin G (1 - i)).run x from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (X.val w) (stageOf (X.val w) (X.val w))
                                                have q2 := Stage.Eval.rescore q1 _ (@Curve.mono G (Curve.flip (spin G i))) (@Curve.mod G (Curve.flip (spin G i))) (@Curve.legal G (Curve.flip (spin G i)))
                                                have q3 := Stage.Eval.rescore q1 _ (@Curve.mono G (spin G (1 - i))) (@Curve.mod G (spin G (1 - i))) (@Curve.legal G (spin G (1 - i)))
                                                have q4 := Stage.usingHyp _ (Stage.Two.goal (Stage.Eval.eq_iff q2 q3)) (Stage.Two.hyp (stage_integral q1)) (h w)
                                                exact Stage.finish _ q4 q0))
  intro x _ _ _ hx
  rw [Curve.flip_run,spin_run,spin_run,← hx]
  split_ifs <;> (first
                 | (set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1 qi2
                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q3 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                    let q4 := -q3
                    have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                    let q8 := Tropic.Op.sub q7 q4 q3
                    let q9 := Tropic.Step.one q7
                    have q11 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q12 := Tropic.Op.scaleMul _ _ _ q3 _ _ (Tropic.Op.divRow q7 q9 2) (Tropic.Op.oneRow q7)
                    have q13 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
                    have q14 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                    have q15 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q14 rfl
                    let q16 := Tropic.Op.inv q7 2
                    let q17 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                    let q18 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 1⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                    have q19 := Tropic.X.NF.scale q7 q9 q16 q17 q18 1 1 0 1 rfl q13 (Tropic.X.NF.one q7) q15
                    have q20 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q14 rfl
                    have q21 := Tropic.X.NF.scale q7 q16 q3 q18 q18 0 1 0 0 rfl q12 q19 q20
                    have q22 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                    let q23 := Tropic.Step.zero q7
                    have q24 := Tropic.X.NF.sub _ q23 _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) _ _ (Tropic.Op.negRow q7 q3) rfl q21 q22
                    have q25 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                    have q26 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q4 q3) q24 q21 q25
                    have q34 := fun (q32 : ¬Tropic.Good q7 true false q3) => Tropic.Op.scalePos q7 q3 1 0 (Tropic.Op.chain _ q3 _ 1 1 _ _ q12 q13) (Tropic.Step.sign_cover _ _ q32)
                    have q35 := Tropic.X.D.good _ _ q9 _ _ q18 q21 (Classical.byContradiction q34)
                    have q36 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q14 rfl
                    have q37 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q35 q36) (Tropic.X.NF.one q7)
                    let q38 : (Hy ℝ) := hintCast i
                    let q39 : (Hy ℝ) := hintCast (hfloor x)
                    have q40 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q39 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q41 := Tropic.X.NF.sub _ q23 _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) _ _ (Tropic.Op.negRow q7 q39) rfl (Tropic.X.NF.atom q7 q39) q40
                    have q42 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q39 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    let q43 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q38 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                    have q44 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q43)
                    have q45 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q42 q44
                    have q46 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q38 (-q39)) (Tropic.X.NF.atom q7 q38) q41 q45
                    have q47 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q38 (-q39))) (Tropic.Op.leSub q7 q38 (-q39)) qi1
                    have q48 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q49 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7))
                    have q50 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q48 q42 q49
                    have q51 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q9 _ _ _ q46 q47) q50
                    let q52 : (Hy ℝ) := hintCast (1 - i)
                    let q53 : (Hy ℝ) := hintCast 1
                    have q54 := Tropic.Op.aliasEq q7 q52 (q53 - q38) (Cash.NSARules.int_sub 1 i)
                    have q55 := Tropic.Op.aliasEq q7 q53 q9 Cash.NSARules.int_one
                    have q56 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                    have q57 := Tropic.X.NF.scale q7 q9 q53 q17 q17 0 1 0 0 rfl q55 (Tropic.X.NF.one q7) q56
                    have q58 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q59 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q17
                    have q60 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q58 q59
                    have q61 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q53 q38) q57 (Tropic.X.NF.atom q7 q38) q60
                    have q62 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q43
                    have q63 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q62 rfl
                    have q64 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q17 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q43)
                    have q65 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q56 q63 q64
                    let q66 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q17 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q43)
                    have q67 := Tropic.X.NF.scale q7 (q53 - q38) q52 q66 q66 0 1 0 0 (@Eq.refl Bool true) q54 q61 q65
                    have q68 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q66
                    have q69 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q40 q68
                    have q70 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q52 q39) q67 (Tropic.X.NF.atom q7 q39) q69
                    have q71 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q52 q39)) (Tropic.Op.leSub q7 q52 q39) qi2
                    have q72 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q11 q58 q49
                    have q73 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q72 q40 q49
                    have q74 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q9 _ _ _ q70 q71) q73
                    have q75 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
                    have q76 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q58 q75
                    have q77 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q76 q40 q75
                    have q78 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q79 := Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q51 q74 q77) (Tropic.X.NF.one q7) q78
                    have q81 := fun (q1 : ¬q4 = q3) => have q29 := (fun (q5 : ¬Tropic.Cmp q7 (Tropic.Step.two q7) q8 q9) => have q10 := (Tropic.X.D.small _ false _ true q9 _ (Tropic.X.NF.one q7) q5 :);
                      have q27 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q10 q11) q26 :); have q28 := (@Iff.mpr _ (Tropic.Good q7 false false q8) (Tropic.Op.eqSub q7 q4 q3) q27 :); (q1 q28 :) :); have q31 := (fun
                      (q30 : Tropic.Good q7 false false q8) => q1 (@Iff.mpr _ _ (Tropic.Op.eqSub q7 q4 q3) q30) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q31 (Tropic.Step.sign_zero _ _ q37 q79) :)
                    exact Classical.byContradiction q81)
                 | (set_option backward.isDefEq.respectTransparency false in
                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q3 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                    let q4 := -q3
                    have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                    let q8 := Tropic.Op.sub q7 q4 q4
                    let q9 := Tropic.Step.zero q7
                    let q11 := Tropic.Step.one q7
                    have q12 := Tropic.Op.scaleMul _ _ _ q3 _ _ (Tropic.Op.divRow q7 q11 2) (Tropic.Op.oneRow q7)
                    have q13 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
                    have q14 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                    have q15 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q14 rfl
                    let q16 := Tropic.Op.inv q7 2
                    have q17 := Tropic.X.NF.scale q7 q11 q16 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 1⟩)
                      (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) 1 1 0 1 rfl q13 (Tropic.X.NF.one q7) q15
                    have q18 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q14 rfl
                    have q19 := Tropic.X.NF.scale q7 q16 q3 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 1⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 1⟩)
                      (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) 0 1 0 0 rfl q12 q17 q18
                    have q20 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                    have q21 := Tropic.X.NF.sub _ q9 _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) _ _ (Tropic.Op.negRow q7 q3) rfl q19 q20
                    have q22 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 1⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
                    have q23 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q4 q4) q21 q21 q22
                    have q29 := fun (q1 : ¬q4 = q4) => have q25 := (fun (q5 : ¬Tropic.Cmp q7 (Tropic.Step.two q7) q8 q9) => have q10 := (Tropic.X.D.small _ false _ false _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Eq.refl
                      (Hy ℝ) q9) q5 :); have q24 := (@Iff.mpr _ (Tropic.Good q7 false false q8) (Tropic.Op.eqSub q7 q4 q4) (Tropic.X.D.donePos _ _ _ _ q10 q23) :); (q1 q24 :) :); have q27 := (fun (q26 : Tropic.Good q7 false false q8) => q1
                      (@Iff.mpr _ _ (Tropic.Op.eqSub q7 q4 q4) q26) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q25) q27 rfl :)
                    exact Classical.byContradiction q29)
                 | (set_option backward.isDefEq.respectTransparency false in
                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q3 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                    let q4 := - -q3
                    have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                    let q8 := Tropic.Op.sub q7 q4 q3
                    let q9 := Tropic.Step.zero q7
                    let q11 := Tropic.Step.one q7
                    have q12 := Tropic.Op.scaleMul _ _ _ q3 _ _ (Tropic.Op.divRow q7 q11 2) (Tropic.Op.oneRow q7)
                    have q13 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
                    have q14 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                    have q15 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q14 rfl
                    let q16 := Tropic.Op.inv q7 2
                    let q17 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 1⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                    have q18 := Tropic.X.NF.scale q7 q11 q16 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) q17 1 1 0 1 rfl q13 (Tropic.X.NF.one q7) q15
                    have q19 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q14 rfl
                    have q20 := Tropic.X.NF.scale q7 q16 q3 q17 q17 0 1 0 0 rfl q12 q18 q19
                    have q21 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                    have q22 := Tropic.X.NF.sub _ q9 _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) _ _ (Tropic.Op.negRow q7 q3) rfl q20 q21
                    have q23 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                    have q24 := Tropic.X.NF.sub _ q9 _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) _ _ (Tropic.Op.negRow q7 (-q3)) rfl q22 q23
                    have q25 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q17
                    have q26 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q4 q3) q24 q20 q25
                    have q32 := fun (q1 : ¬q4 = q3) => have q28 := (fun (q5 : ¬Tropic.Cmp q7 (Tropic.Step.two q7) q8 q9) => have q10 := (Tropic.X.D.small _ false _ false _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Eq.refl
                      (Hy ℝ) q9) q5 :); have q27 := (@Iff.mpr _ (Tropic.Good q7 false false q8) (Tropic.Op.eqSub q7 q4 q3) (Tropic.X.D.donePos _ _ _ _ q10 q26) :); (q1 q27 :) :); have q30 := (fun (q29 : Tropic.Good q7 false false q8) => q1
                      (@Iff.mpr _ _ (Tropic.Op.eqSub q7 q4 q3) q29) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q30 rfl :)
                    exact Classical.byContradiction q32)
                 | (set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1 qi2
                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                    let q5 : (Hy ℝ) := hintCast i
                    let q6 : (Hy ℝ) := hintCast (hfloor x)
                    let q7 : (Hy ℝ) := hintCast (1 - i)
                    let q8 : (Hy ℝ) := hintCast 1
                    have q9 := Tropic.Op.aliasEq q4 q7 (q8 - q5) (Cash.NSARules.int_sub 1 i)
                    let q10 := Tropic.Step.one q4
                    have q11 := Tropic.Op.aliasEq q4 q8 q10 Cash.NSARules.int_one
                    have q12 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                    have q13 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
                    let q14 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                    have q15 := Tropic.X.NF.scale q4 q10 q8 q14 q14 0 1 0 0 rfl q11 (Tropic.X.NF.one q4) q13
                    let q16 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                    have q17 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q18 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) q14
                    have q19 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q17 q18
                    have q20 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q8 q5) q15 (Tropic.X.NF.atom q4 q5) q19
                    have q21 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) q16
                    have q22 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q21 rfl
                    let q23 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q16
                    have q24 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) q14 q23
                    have q25 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ q13 q22 q24
                    let q26 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) q14 q23
                    have q27 := Tropic.X.NF.scale q4 (q8 - q5) q7 q26 q26 0 1 0 0 (@Eq.refl Bool true) q9 q20 q25
                    let q28 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q6 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                    have q29 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q30 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) q26
                    have q31 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q29 q30
                    have q32 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q7 q6) q27 (Tropic.X.NF.atom q4 q6) q31
                    let q33 := Tropic.Op.sub q4 q7 q6
                    have q34 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q4) q23 q14
                    have q35 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) q26 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q28)
                    have q36 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q34 q35
                    have q37 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q33 q10) q32 (Tropic.X.NF.one q4) q36
                    have q38 := Tropic.X.G.multiple _ _ q10 _ _ (Tropic.X.G.one q4 XRTrop.discrete) q11
                    have q39 := Tropic.X.G.sub _ _ _ _ _ q38 (XRTrop.hInt i) (Tropic.Op.subRow q4 q8 q5)
                    have q40 := Tropic.X.G.sub _ _ _ _ _ (Tropic.X.G.multiple _ _ _ _ _ q39 q9) (XRTrop.hInt (hfloor x)) (Tropic.Op.subRow q4 q7 q6)
                    have q43 := fun (q41 : Tropic.Good q4 true true q33) => Iff.mp (@Iff.refl _) qi2 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q7 q6) q41)
                    have q44 := Tropic.X.Gap.pos _ _ (Tropic.X.G.gap _ _ _ q40 rfl) q43
                    let q45 := Tropic.Op.sub q4 q5 (-q6)
                    have q46 := Tropic.X.NF.sub _ (Tropic.Step.zero q4) _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) _ _ (Tropic.Op.negRow q4 q6) rfl (Tropic.X.NF.atom q4 q6) q29
                    have q47 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q48 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q16)
                    have q49 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q47 q48
                    have q50 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q5 (-q6)) (Tropic.X.NF.atom q4 q5) q46 q49
                    have q51 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4))
                    have q52 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q17 q29 q51
                    have q53 := Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.good _ true q45 false _ _ q37 q44) q50 q52
                    have q54 := @Iff.mpr _ (Tropic.Good q4 true true q45) (Tropic.Op.leSub q4 q5 (-q6)) q53
                    have q55 := fun (q1 : @Not (@Eq (NSA.Obj.El (fixed ℝ)) (- -(1 / 2)) (-(1 / 2)))) => Iff.mp (@Iff.refl _) qi1 q54
                    exact Classical.byContradiction q55))

end Reel
end OAI.NumberTheory.RankCircuits.XTR.Lab
