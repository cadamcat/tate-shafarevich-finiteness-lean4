-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Rebase.Slope

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

namespace Span
variable {z : Plates true} [Rooted z] (b : Span z)
variable {s t p k} (h : z.Pairing s t p k)
include h

set_option maxHeartbeats 4000000 in
/-- Sharp lower bound for between-cut lens length by radial refinement. -/
theorem angle_bound : b.amount * z.G.res (s.t * t.nu * p.log) ≤ b.angle s t p := by
  have sl := h.low
  have tl := h.high
  have hp := h.has
  let d := p.num ^ k
  have pos : 0 < d := by
    have i := p.num_pos
    unfold d; (suffices q0 : ∀ {x14 : Nat.Primes}, (@LT.lt ℝ _ 0 (Nat.cast x14.val)) → ∀ {x16 : ℕ}, @LT.lt ℝ _ 0 (Nat.cast x14.val ^ x16) from (by
                  set_option backward.isDefEq.respectTransparency false in
                  have q5 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat p)
                  have q16 := @instPowHy._proof_1 ℝ ℕ NPow.toPow (HPrime.num p) k
                  have q30 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q28 := (fun
                    (q2 : ShelfModel.Sample → Nat.Primes) (q3 : Rep q1 p q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                    have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 p) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q2 i).val)
                    (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (HPrime.num p) _ (fun i => Nat.cast (q2 i).val) q4 (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q8) :);
                    have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q9 :); have q27 := (fun (q11 : Reidx q1) (q12 : ∀ (x26 : ShelfModel.Sample), @LT.lt ℝ _ 0 (Nat.cast (q2 (q11.run x26)).val)) =>
                    have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q11.stage) (@Transfer.tr_std q11.stage ℝ 0) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                    (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q2 (q11.run i)).val) (@Transfer.Prog.models_empty q11.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (HPrime.nat._proof_1 p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _
                    (@Transfer.Prog.models_empty q11.stage) (@Rep.reidx q1 _ _ p q2 q3 q11))) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (HPrime.num p) _ (fun i => Nat.cast (q2 (q11.run i)).val)
                    (@Transfer.Prog.models_empty q11.stage) (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q17) :); have q25 := (fun (q13 : ShelfModel.Sample → ℕ) (q14 : Rep q11.stage k q13) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                    (fixed ℕ) _ k _ q13 q18 q14 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (HPrime.num p ^ k :) _ ((fun i => Nat.cast (q2 (q11.run i)).val ^ q13 i : (ShelfModel.Sample → ℝ)) :) q15
                    (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q19) :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q20 :); have q23 := (fun (q22 : ShelfModel.Sample) => @q0 _ (q12 q22) (q13 q22) :);
                    (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q21 q23) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage Type ℕ) q25 :) :); (Transfer.dischargeProof _ _ _ i _ q10 q27 :) :);
                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q28 :)
                  exact Transfer.doneClose _ _ q30); clear p k h angle_bound hp d i; intro p i k); positivity
  let f (m : Slot) := s.trim (m.a / d) (m.b / d)
  have a : t.a / d = s.a := (div_eq_iff pos.ne').mpr (h.left.trans (mul_comm ..))
  have c : t.b / d = s.b := (div_eq_iff pos.ne').mpr (h.right.trans (mul_comm ..))
  have ft : f t = s := by unfold f; rw [a,c,(Slot.Carve.refl s).trim_eq_self]
  have wt (m) : (f m).t = s.t := s.trim_t ..
  have ends {m : Slot} (i : m.Carve t) : (f m).a = m.a / d ∧ (f m).b = m.b / d := by
    have l := div_lt_div_of_pos_right m.lt pos
    exact Slot.Cell.trim
      ⟨a ▸ div_le_div_of_nonneg_right i.1 pos.le,l.le,c ▸ div_le_div_of_nonneg_right i.2.1 pos.le⟩ l
  have pair {m} (i : Slot.Carve m t) : z.Pairing (f m) m p k := by
    refine ⟨sl.mono (s.trim_le ..),tl.mono i.le,hp,h.pos,?_,?_⟩
    · rw [(ends i).1]; exact (mul_div_cancel₀ _ pos.ne').symm
    · rw [(ends i).2]; exact (mul_div_cancel₀ _ pos.ne').symm
  rw [show s.t*t.nu*p.log=s.t*p.log*t.nu by ring,Scale.res_mul (by (set_option backward.isDefEq.respectTransparency false in
                                                                    let q2 := z.toParams
                                                                    let q3 := q2.toSettings
                                                                    let q4 := q3.G
                                                                    have q5 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                    have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                    let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                    let q8 := Tropic.Step.one q7
                                                                    have q9 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v (Params.d q2)) q3.bar q8) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))
                                                                    have q10 := Tropic.Step.cmp_link q7 (Scale.v q3.r) q3.bar q8 (And.left q5) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                                    let q11 := Params.slotCap q2
                                                                    let q12 := Params.floorWide q2
                                                                    let q13 := Scale.v q3.u
                                                                    have q14 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7
                                                                      (Scale.v q4) q11) q12) (Scale.v (Params.d q2))) (Scale.v q3.r)) (Scale.v q3.h)) q13)
                                                                    have q15 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
                                                                    have q16 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15)
                                                                    have q17 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q16)
                                                                    have q18 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h =>
                                                                                                          Slot.t s * HPrime.log p) (Tropic.fork q7 2 (fun h => Slot.t s) fun h => HPrime.log p)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h =>
                                                                                                          Tropic.Step.cost q7 q11) fun h => q11) (Tropic.fork q7 6 (fun h => q12) fun h => Tropic.Step.cost q7 q12))) (Tropic.fork q7 11
                                                                      (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2))) (Tropic.fork q7 10 (fun h => q3.bar) fun h =>
                                                                      Scale.v q3.h)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q7 14 (fun h => Tropic.Step.cost q7
                                                                      (Scale.v q4)) fun h => Tropic.Op.sub q7 (Slot.t s) q11))) }) 4 (Tropic.Step.cost q7 q11) 13 rfl rfl
                                                                    have q19 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h =>
                                                                                                          Slot.t s * HPrime.log p) (Tropic.fork q7 2 (fun h => Slot.t s) fun h => HPrime.log p)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h =>
                                                                                                          Tropic.Step.cost q7 q11) fun h => q11) (Tropic.fork q7 6 (fun h => q12) fun h => Tropic.Step.cost q7 q12))) (Tropic.fork q7 11
                                                                      (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2))) (Tropic.fork q7 10 (fun h => q3.bar) fun h =>
                                                                      Scale.v q3.h)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q7 14 (fun h => Tropic.Step.cost q7
                                                                      (Scale.v q4)) fun h => Tropic.Op.sub q7 (Slot.t s) q11))) }) 2 (Slot.t s) 13 rfl rfl
                                                                    have q20 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h =>
                                                                                                          Slot.t s * HPrime.log p) (Tropic.fork q7 2 (fun h => Slot.t s) fun h => HPrime.log p)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h =>
                                                                                                          Tropic.Step.cost q7 q11) fun h => q11) (Tropic.fork q7 6 (fun h => q12) fun h => Tropic.Step.cost q7 q12))) (Tropic.fork q7 11
                                                                      (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2))) (Tropic.fork q7 10 (fun h => q3.bar) fun h =>
                                                                      Scale.v q3.h)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q7 14 (fun h => Tropic.Step.cost q7
                                                                      (Scale.v q4)) fun h => Tropic.Op.sub q7 (Slot.t s) q11))) }) 3 (HPrime.log p) 13 rfl rfl
                                                                    have q21 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h =>
                                                                                                          Slot.t s * HPrime.log p) (Tropic.fork q7 2 (fun h => Slot.t s) fun h => HPrime.log p)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h =>
                                                                                                          Tropic.Step.cost q7 q11) fun h => q11) (Tropic.fork q7 6 (fun h => q12) fun h => Tropic.Step.cost q7 q12))) (Tropic.fork q7 11
                                                                      (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2))) (Tropic.fork q7 10 (fun h => q3.bar) fun h =>
                                                                      Scale.v q3.h)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q7 14 (fun h => Tropic.Step.cost q7
                                                                      (Scale.v q4)) fun h => Tropic.Op.sub q7 (Slot.t s) q11))) }) 1 (Slot.t s * HPrime.log p) 13 rfl rfl
                                                                    have q22 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Slot.t s * HPrime.log p)
                                                                    have q27 := @Iff.mp _ (¬Tropic.Cmp q7 q13 q11 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                    let q28 := Tropic.Step.two q7
                                                                    have q29 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h =>
                                                                                                          Slot.t s * HPrime.log p) (Tropic.fork q7 2 (fun h => Slot.t s) fun h => HPrime.log p)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h =>
                                                                                                          Tropic.Step.cost q7 q11) fun h => q11) (Tropic.fork q7 6 (fun h => q12) fun h => Tropic.Step.cost q7 q12))) (Tropic.fork q7 11
                                                                      (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2))) (Tropic.fork q7 10 (fun h => q3.bar) fun h =>
                                                                      Scale.v q3.h)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q7 14 (fun h => Tropic.Step.cost q7
                                                                      (Scale.v q4)) fun h => Tropic.Op.sub q7 (Slot.t s) q11))) }) 5 q11 13 rfl rfl
                                                                    have q30 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7
                                                                      (Scale.v q4) q11) q12) (Scale.v (Params.d q2))) (Scale.v q3.r)) (Scale.v q3.h)) q13)
                                                                    have q31 := Tropic.Mag.weak _ _ _ q28 _ _ q29 _ _ q18 (Tropic.Step.cost_lb q7 q11) (Tropic.Step.cmp_z _ _ _ _ q27) q30
                                                                    have q38 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h =>
                                                                                                          Slot.t s * HPrime.log p) (Tropic.fork q7 2 (fun h => Slot.t s) fun h => HPrime.log p)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h =>
                                                                                                          Tropic.Step.cost q7 q11) fun h => q11) (Tropic.fork q7 6 (fun h => q12) fun h => Tropic.Step.cost q7 q12))) (Tropic.fork q7 11
                                                                      (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2))) (Tropic.fork q7 10 (fun h => q3.bar) fun h =>
                                                                      Scale.v q3.h)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q7 14 (fun h => Tropic.Step.cost q7
                                                                      (Scale.v q4)) fun h => Tropic.Op.sub q7 (Slot.t s) q11))) }) 15 (Tropic.Op.sub q7 (Slot.t s) q11) 13 rfl rfl
                                                                    have q39 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (Slot.t s) q11)) (Tropic.Op.leSub q7 (Slot.t s) q11) (@And.right _ _ (@And.right _ _ sl))
                                                                    have q43 := fun (q37 : ¬Tropic.Promo q7 true (Slot.t s) q11) => have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))
                                                                      (@Tropic.Lin.ofNotPromo q7 _ _ _ q11 _ q29 q37) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))) (Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q38 q39) :);
                                                                      have q41 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 _ _ _ _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 15 _ 13 rfl rfl) q11 _ q29 _ _ q19
                                                                      (@Tropic.Op.subRow q7 _ q11))) _ q40 :); (Tropic.Lin.finish q7 ({ base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8)
                                                                                                                                          fun h => Slot.t s * HPrime.log p) (Tropic.fork q7 2 (fun h => Slot.t s) fun h => HPrime.log p))
                                                                                                                                          (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q11) fun h => q11) (Tropic.fork q7 6
                                                                                                                                          (fun h => q12) fun h => Tropic.Step.cost q7 q12))) (Tropic.fork q7 11 (Tropic.fork q7 9
                                                                                                                  (Tropic.fork q7 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2))) (Tropic.fork q7 10
                                                                                                                  (fun h => q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.h))
                                                                                                                  fun h => Scale.v q4) (Tropic.fork q7 14 (fun h => Tropic.Step.cost q7 (Scale.v q4)) fun h => Tropic.Op.sub q7
                                                                                                                  (Slot.t s) q11))) }) true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 13 2)) q19 (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 15)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                  (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                  (Nat.pow 13 15))))) q41 0 (@Tropic.checked q7 _ _ 13 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 _ _) (@Slot.t_pos s)) :)
                                                                    have q44 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q43)
                                                                    have q46 := Tropic.Op.ltNot q7 (Tropic.Step.zero q7) (Slot.t s)
                                                                    have q48 := fun (q45 : Tropic.Good q7 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) q46 (Slot.t_pos s) (Tropic.Step.of_zero q7
                                                                      (Slot.t s) true q45)
                                                                    have q49 := Tropic.Mag.weak _ _ _ q28 _ _ q19 _ _ q29 q44 q48 q30
                                                                    have q51 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h =>
                                                                                                          Slot.t s * HPrime.log p) (Tropic.fork q7 2 (fun h => Slot.t s) fun h => HPrime.log p)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h =>
                                                                                                          Tropic.Step.cost q7 q11) fun h => q11) (Tropic.fork q7 6 (fun h => q12) fun h => Tropic.Step.cost q7 q12))) (Tropic.fork q7 11
                                                                      (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2))) (Tropic.fork q7 10 (fun h => q3.bar) fun h =>
                                                                      Scale.v q3.h)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q7 14 (fun h => Tropic.Step.cost q7
                                                                      (Scale.v q4)) fun h => Tropic.Op.sub q7 (Slot.t s) q11))) }) 0 q8 13 rfl rfl
                                                                    have q52 := Tropic.checked q7 ({ base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => Slot.t s * HPrime.log p)
                                                                                                       (Tropic.fork q7 2 (fun h => Slot.t s) fun h => HPrime.log p)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q11)
                                                                                                       fun h => q11) (Tropic.fork q7 6 (fun h => q12) fun h => Tropic.Step.cost q7 q12))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8
                                                                      (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2))) (Tropic.fork q7 10 (fun h => q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q7 13
                                                                      (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q7 14 (fun h => Tropic.Step.cost q7 (Scale.v q4)) fun h =>
                                                                      Tropic.Op.sub q7 (Slot.t s) q11))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap
                                                                      (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4))
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                      (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))))) 13 rfl rfl
                                                                    have q54 := @Iff.mp _ (¬Tropic.Cmp q7 q11 q12 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                    have q55 := @Iff.mp _ (¬Tropic.Cmp q7 q13 q12 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                    have q56 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h =>
                                                                                                          Slot.t s * HPrime.log p) (Tropic.fork q7 2 (fun h => Slot.t s) fun h => HPrime.log p)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h =>
                                                                                                          Tropic.Step.cost q7 q11) fun h => q11) (Tropic.fork q7 6 (fun h => q12) fun h => Tropic.Step.cost q7 q12))) (Tropic.fork q7 11
                                                                      (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2))) (Tropic.fork q7 10 (fun h => q3.bar) fun h =>
                                                                      Scale.v q3.h)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q7 14 (fun h => Tropic.Step.cost q7
                                                                      (Scale.v q4)) fun h => Tropic.Op.sub q7 (Slot.t s) q11))) }) 6 q12 13 rfl rfl
                                                                    have q57 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h =>
                                                                                                          Slot.t s * HPrime.log p) (Tropic.fork q7 2 (fun h => Slot.t s) fun h => HPrime.log p)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h =>
                                                                                                          Tropic.Step.cost q7 q11) fun h => q11) (Tropic.fork q7 6 (fun h => q12) fun h => Tropic.Step.cost q7 q12))) (Tropic.fork q7 11
                                                                      (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2))) (Tropic.fork q7 10 (fun h => q3.bar) fun h =>
                                                                      Scale.v q3.h)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q7 14 (fun h => Tropic.Step.cost q7
                                                                      (Scale.v q4)) fun h => Tropic.Op.sub q7 (Slot.t s) q11))) }) 7 (Tropic.Step.cost q7 q12) 13 rfl rfl
                                                                    have q58 := Tropic.Mag.weak _ _ _ q28 _ _ q56 _ _ q57 (Tropic.Step.cost_lb q7 q12) (Tropic.Step.cmp_z _ _ _ _ q55) q30
                                                                    have q59 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ q12 _ (@Tropic.spot_intro q7 _ 7 _ 13 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q12 q16)) _ q58
                                                                    have q60 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q51)) _ q59
                                                                    have q61 := Tropic.Mag.forceOut _ _ _ _ _ _ q51 _ _ (@Tropic.spot_intro q7 _ 6 q12 13 rfl rfl) q54 q10 _ q60 (@Tropic.checked q7 _ _ 13 rfl rfl)
                                                                    have q62 := @Iff.mp _ (¬Tropic.Cmp q7 q12 (Scale.v (Params.d q2)) q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                    have q63 := @Iff.mp _ (¬Tropic.Cmp q7 q13 (Scale.v (Params.d q2)) q8) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
                                                                    have q64 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h =>
                                                                                                          Slot.t s * HPrime.log p) (Tropic.fork q7 2 (fun h => Slot.t s) fun h => HPrime.log p)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h =>
                                                                                                          Tropic.Step.cost q7 q11) fun h => q11) (Tropic.fork q7 6 (fun h => q12) fun h => Tropic.Step.cost q7 q12))) (Tropic.fork q7 11
                                                                      (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2))) (Tropic.fork q7 10 (fun h => q3.bar) fun h =>
                                                                      Scale.v q3.h)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q7 14 (fun h => Tropic.Step.cost q7
                                                                      (Scale.v q4)) fun h => Tropic.Op.sub q7 (Slot.t s) q11))) }) 8 (Scale.v (Params.d q2)) 13 rfl rfl
                                                                    have q65 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h =>
                                                                                                          Slot.t s * HPrime.log p) (Tropic.fork q7 2 (fun h => Slot.t s) fun h => HPrime.log p)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h =>
                                                                                                          Tropic.Step.cost q7 q11) fun h => q11) (Tropic.fork q7 6 (fun h => q12) fun h => Tropic.Step.cost q7 q12))) (Tropic.fork q7 11
                                                                      (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2))) (Tropic.fork q7 10 (fun h => q3.bar) fun h =>
                                                                      Scale.v q3.h)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q7 14 (fun h => Tropic.Step.cost q7
                                                                      (Scale.v q4)) fun h => Tropic.Op.sub q7 (Slot.t s) q11))) }) 9 (Tropic.Step.cost q7 (Scale.v (Params.d q2))) 13 rfl rfl
                                                                    have q66 := Tropic.Mag.weak _ _ _ q28 _ _ q64 _ _ q65 (Tropic.Step.cost_lb q7 (Scale.v (Params.d q2))) (Tropic.Step.cmp_z _ _ _ _ q63) q30
                                                                    have q67 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ _ _ (@Tropic.spot_intro q7 _ 9 _ 13 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ _
                                                                      (Tropic.Mag.leftMark _ _ _ _ q15))) _ q66
                                                                    have q68 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q51)) _ q67
                                                                    have q69 := Tropic.Mag.forceOut _ _ _ _ _ _ q51 _ _ (@Tropic.spot_intro q7 _ 8 _ 13 rfl rfl) q62 q10 _ q68 (@Tropic.checked q7 _ _ 13 rfl rfl)
                                                                    have q72 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.r) (Scale.v q3.h) q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q5))
                                                                    have q73 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h =>
                                                                                                          Slot.t s * HPrime.log p) (Tropic.fork q7 2 (fun h => Slot.t s) fun h => HPrime.log p)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h =>
                                                                                                          Tropic.Step.cost q7 q11) fun h => q11) (Tropic.fork q7 6 (fun h => q12) fun h => Tropic.Step.cost q7 q12))) (Tropic.fork q7 11
                                                                      (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2))) (Tropic.fork q7 10 (fun h => q3.bar) fun h =>
                                                                      Scale.v q3.h)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q7 14 (fun h => Tropic.Step.cost q7
                                                                      (Scale.v q4)) fun h => Tropic.Op.sub q7 (Slot.t s) q11))) }) 11 (Scale.v q3.h) 13 rfl rfl
                                                                    have q74 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h =>
                                                                                                          Slot.t s * HPrime.log p) (Tropic.fork q7 2 (fun h => Slot.t s) fun h => HPrime.log p)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h =>
                                                                                                          Tropic.Step.cost q7 q11) fun h => q11) (Tropic.fork q7 6 (fun h => q12) fun h => Tropic.Step.cost q7 q12))) (Tropic.fork q7 11
                                                                      (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2))) (Tropic.fork q7 10 (fun h => q3.bar) fun h =>
                                                                      Scale.v q3.h)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q7 14 (fun h => Tropic.Step.cost q7
                                                                      (Scale.v q4)) fun h => Tropic.Op.sub q7 (Slot.t s) q11))) }) 12 (Tropic.Step.cost q7 (Scale.v q3.h)) 13 rfl rfl
                                                                    have q75 := Tropic.Mag.weak _ _ _ q28 _ _ q73 _ _ q74 (Tropic.Step.cost_lb q7 (Scale.v q3.h)) (Tropic.Step.cmp_z _ _ _ _ q72) q30
                                                                    have q76 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ _ _ (@Tropic.spot_intro q7 _ 12 _ 13 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ _
                                                                      (Tropic.Mag.leftMark _ _ _ _ q14))) _ q75
                                                                    have q77 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q51)) _ q76
                                                                    have q78 := Tropic.Mag.forceOut _ _ _ _ _ _ q51 _ _ (@Tropic.spot_intro q7 _ 11 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q5))) q10 _ q77
                                                                      (@Tropic.checked q7 _ _ 13 rfl rfl)
                                                                    have q79 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.h) (Scale.v q4) q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q5))
                                                                    have q80 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h =>
                                                                                                          Slot.t s * HPrime.log p) (Tropic.fork q7 2 (fun h => Slot.t s) fun h => HPrime.log p)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h =>
                                                                                                          Tropic.Step.cost q7 q11) fun h => q11) (Tropic.fork q7 6 (fun h => q12) fun h => Tropic.Step.cost q7 q12))) (Tropic.fork q7 11
                                                                      (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2))) (Tropic.fork q7 10 (fun h => q3.bar) fun h =>
                                                                      Scale.v q3.h)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q7 14 (fun h => Tropic.Step.cost q7
                                                                      (Scale.v q4)) fun h => Tropic.Op.sub q7 (Slot.t s) q11))) }) 13 (Scale.v q4) 13 rfl rfl
                                                                    have q81 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h =>
                                                                                                          Slot.t s * HPrime.log p) (Tropic.fork q7 2 (fun h => Slot.t s) fun h => HPrime.log p)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h =>
                                                                                                          Tropic.Step.cost q7 q11) fun h => q11) (Tropic.fork q7 6 (fun h => q12) fun h => Tropic.Step.cost q7 q12))) (Tropic.fork q7 11
                                                                      (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2))) (Tropic.fork q7 10 (fun h => q3.bar) fun h =>
                                                                      Scale.v q3.h)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q7 14 (fun h => Tropic.Step.cost q7
                                                                      (Scale.v q4)) fun h => Tropic.Op.sub q7 (Slot.t s) q11))) }) 14 (Tropic.Step.cost q7 (Scale.v q4)) 13 rfl rfl
                                                                    have q82 := Tropic.Mag.weak _ _ _ q28 _ _ q80 _ _ q81 (Tropic.Step.cost_lb q7 (Scale.v q4)) (Tropic.Step.cmp_z _ _ _ _ q79) q30
                                                                    have q83 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ _ _ (@Tropic.spot_intro q7 _ 14 _ 13 rfl rfl) (@Tropic.Mag.leftMark q7 _ _ q11
                                                                      (Tropic.Mag.leftMark _ _ _ _ q16))) _ q82
                                                                    have q84 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q51)) _ q83
                                                                    have q85 := Tropic.Mag.forceOut _ _ _ _ _ _ q51 _ _ (@Tropic.spot_intro q7 _ 13 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q5))) q10 _ q84
                                                                      (@Tropic.checked q7 _ _ 13 rfl rfl)
                                                                    have q87 := Tropic.Mag.forceOut _ _ _ _ _ _ q51 _ _ q29 q27 q10 _ (@Tropic.Mag.plus q7 _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q51)) _
                                                                      (@Tropic.Mag.plus q7 _ _ _ (Tropic.Mag.marked _ _ _ _ _ q18 q17) _ q31)) (@Tropic.checked q7 _ _ 13 rfl rfl)
                                                                    have q89 := fun (q1 : ¬Scale.Mod q4 (Slot.t s * HPrime.log p)) => have q23 := (Tropic.Step.cmp_z q7 (Scale.v q4) (Slot.t s * HPrime.log p) q8 q1 :);
                                                                      have q24 := (Tropic.Mag.ofMul _ _ _ _ q19 _ _ q20 _ _ q21 q22 q23 :); have q25 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7
                                                                      (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q4) q11) q12) (Scale.v (Params.d q2))) (Scale.v q3.r)) (Scale.v q3.h)) q13) _ q24 :);
                                                                      have q26 := (Tropic.Mag.plus _ _ _ _ q25 _ (Tropic.Mag.marked _ _ _ _ _ q18 q17) :); have q35 := (fun (q32 : Tropic.Good q7 false false (HPrime.log p)) =>
                                                                      have q33 := (Tropic.Step.prod_right q7 (Slot.t s) (HPrime.log p) (Slot.t s * HPrime.log p) rfl q32 :); (Tropic.Step.cmp_z q7 (Scale.v q4)
                                                                      (Slot.t s * HPrime.log p) q8 q1 q33 :) :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _ q20 _ _ (@Tropic.spot_intro q7 _ 0 q8 13 rfl rfl) (@Tropic.Op.impApp _ _
                                                                      (@Settings.on_p q3 p) hp) q35 (@Tropic.Mag.rightMark q7 _ _ q13 q14) :); have q50 := (Tropic.Mag.plus _ _ _ _ q31 _ (Tropic.Mag.plus _ _ _ _ q36 _ q49) :);
                                                                      have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ q51 _ _ q21 q1 q10 _ (Tropic.Mag.plus _ _ _ _ q26 _ q50) q52 :); have q70 := (Tropic.Mag.joinOut _ _ _ _
                                                                      (Tropic.Mag.joinOut _ _ _ _ q53 q61) q69 :); have q71 := (Tropic.Mag.joinOut _ _ _ _ q70 (@Tropic.Mag.forceOut q7 _ _ _ q8 _ q51 _ _
                                                                      (@Tropic.spot_intro q7 _ 10 _ 13 rfl rfl) q9 q10 _ (@Tropic.Mag.weak q7 _ _ _ _ _ (@Tropic.spot_intro q7 _ 10 _ 13 rfl rfl) q8 _ q51 (And.left q5)
                                                                      (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.rightMark q7 _ _ _ q15)) (@Tropic.checked q7 _ _ 13 rfl rfl)) :); have q86 := (Tropic.Mag.joinOut _ _ _ _
                                                                      (Tropic.Mag.joinOut _ _ _ _ q71 q78) q85 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q86 q87) :)
                                                                    exact Classical.byContradiction q89)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                               let q2 := z.toParams
                                                                                                               let q3 := q2.toSettings
                                                                                                               let q4 := q3.G
                                                                                                               have q5 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                                                               have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                               let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                                                               let q8 := Scale.v (Params.d q2)
                                                                                                               let q9 := Tropic.Step.one q7
                                                                                                               have q10 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q3.bar q9) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))
                                                                                                               let q11 := Scale.v q3.r
                                                                                                               have q12 := Tropic.Step.cmp_link q7 q11 q3.bar q9 (And.left q5) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                                                                               let q14 := Tropic.Step.zero q7
                                                                                                               have q16 := fun (q13 : Tropic.Good q7 false false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q7 true true (Slot.t t))
                                                                                                                 (Tropic.Op.ltNot q7 q14 (Slot.t t)) (Slot.t_pos t) (Tropic.Step.of_zero q7 (Slot.t t) true q13)
                                                                                                               let q18 := HB.ell (Slot.I t)
                                                                                                               have q20 := fun (q17 : Tropic.Good q7 false false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q7 true true q18)
                                                                                                                 (Tropic.Op.ltNot q7 q14 q18) (HB.ell_pos (Slot.I t)) (Tropic.Step.of_zero q7 q18 true q17)
                                                                                                               let q21 := Slot.t t * Slot.ell t
                                                                                                               have q22 := Tropic.Step.prod_nz q7 (Slot.t t) q18 q21 rfl q16 q20
                                                                                                               let q23 := (Slot.a t)⁻¹
                                                                                                               let q24 := Slot.mu t / Slot.a t
                                                                                                               let q25 := Params.slotCap q2
                                                                                                               let q26 := Tropic.Op.sub q7 (Slot.nu t) q24
                                                                                                               let q27 := Params.floorWide q2
                                                                                                               have q28 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                               let q29 := Slot.b t / d
                                                                                                               let q30 : (Tropic.Basis q7) := { base := 27, env := Tropic.fork q7 16 (Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1
                                                                                                                                                  (Tropic.fork q7 0 (fun h => q9) fun h => Slot.nu t) (Tropic.fork q7 2 (fun h => Slot.t t)
                                                                                                                                                  fun h => q18)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q21) fun h => q23)
                                                                                                                                                  (Tropic.fork q7 6 (fun h => q24) fun h => Tropic.Step.cost q7 q25))) (Tropic.fork q7 11
                                                                                                                                                  (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => q25) fun h => HPrime.log p) (Tropic.fork q7 10
                                                                                                                                                  (fun h => q26) fun h => q27)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h =>
                                                                                                                                                  Tropic.Step.cost q7 q27) fun h => q8) (Tropic.fork q7 14 (fun h => Tropic.Step.cost q7 q8)
                                                                                                                                                  (Tropic.fork q7 15 (fun h => q3.bar) fun h => Scale.v q3.h))))) (Tropic.fork q7 25
                                                                                                                 (Tropic.fork q7 20 (Tropic.fork q7 18 (Tropic.fork q7 17 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q4)
                                                                                                                 (Tropic.fork q7 19 (fun h => Tropic.Step.cost q7 (Scale.v q4)) fun h => Tropic.Op.sub q7 q9 q18)) (Tropic.fork q7 22
                                                                                                                 (Tropic.fork q7 21 (fun h => Tropic.Op.inv q7 2) fun h => 1 / 2) (Tropic.fork q7 23 (fun h => Tropic.Op.sub q7 (1 / 2)
                                                                                                                 (HPrime.log p)) (Tropic.fork q7 24 (fun h => Tropic.Op.sub q7 q23 q25) fun h => Tropic.Op.sub q7 (Slot.t t) q25))))
                                                                                                                 (Tropic.fork q7 29 (Tropic.fork q7 27 (Tropic.fork q7 26 (fun h => Tropic.Op.sub q7 (Slot.mu t / Slot.b t) (Slot.nu t))
                                                                                                                 fun h => Slot.mu t / Slot.b t) (Tropic.fork q7 28 (fun h => Tropic.Op.sub q7 q29 (HB.b (Slot.I s))) fun h => HB.b (Slot.I s)))
                                                                                                                 (Tropic.fork q7 31 (Tropic.fork q7 30 (fun h => q29) fun h => Tropic.Op.sub q7 (HB.b (Slot.I s)) (HB.a (Slot.I s)))
                                                                                                                 (Tropic.fork q7 32 (fun h => HB.a (Slot.I s)) (Tropic.fork q7 33 (fun h => 2 * Slot.a s) fun h => Tropic.Op.sub q7 (HB.b
                                                                                                                 (Slot.I s)) (2 * Slot.a s)))))) }
                                                                                                               have q31 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q30 2 (Slot.t t) 27 rfl rfl) _ _
                                                                                                                 (Tropic.spot_intro q7 q30 3 q18 27 rfl rfl) _ _ (Tropic.spot_intro q7 q30 4 q21 27 rfl rfl) (@Eq.refl (NSA.Obj.El
                                                                                                                 (fixed ℝ)) q21) q22
                                                                                                               let q32 := Scale.v q3.u
                                                                                                               let q33 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7
                                                                                                                 (Scale.v q4) q25) q27) q8) q11) (Scale.v q3.h)) q32
                                                                                                               have q36 := fun (q34 : Tropic.Good q7 false false q23) => @Iff.mp (0 < HB.a (Slot.I t)) (¬Tropic.Good q7 true true (HB.a
                                                                                                                 (Slot.I t))) (Tropic.Op.ltNot q7 q14 (HB.a (Slot.I t))) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                                                                                                                 (@Tropic.Step.inv_good q7 _ q23 rfl _ _) (@Tropic.Step.of_zero q7 q23 _ q34))
                                                                                                               have q37 := Tropic.Step.prod_nz q7 q21 q23 q24 (Tropic.Op.divRow q7 q21 (HB.a (Slot.I t))) q22 q36
                                                                                                               have q38 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q30 4 q21 27 rfl rfl) _ _
                                                                                                                 (Tropic.spot_intro q7 q30 5 q23 27 rfl rfl) _ _ (Tropic.spot_intro q7 q30 6 q24 27 rfl rfl) (Tropic.Op.divRow q7 q21 (HB.a
                                                                                                                 (Slot.I t))) q37
                                                                                                               have q39 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q31) _ (Tropic.Mag.ofUnit _ _ q33 _ q38)
                                                                                                               have q40 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 q33 _ _ (@Tropic.Mag.leftMark q7 q33 _ q32
                                                                                                                 (@Tropic.Mag.rootMark q7 q33)))
                                                                                                               have q41 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q40)
                                                                                                               have q42 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q30 7 _ 27 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q41)
                                                                                                               have q43 := @Iff.mp _ (¬Tropic.Cmp q7 q32 q25 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                                                               let q44 := Tropic.Step.two q7
                                                                                                               have q45 := Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q7 q30 8 q25 27 rfl rfl) _ _
                                                                                                                 (@Tropic.spot_intro q7 q30 7 _ 27 rfl rfl) (Tropic.Step.cost_lb q7 q25) (Tropic.Step.cmp_z _ _ _ _ q43)
                                                                                                                 (Tropic.Mag.twoMark q7 q33)
                                                                                                               have q46 := Tropic.spot_intro q7 q30 9 (HPrime.log p) 27 rfl rfl
                                                                                                               have q48 := Tropic.spot_intro q7 q30 21 (Tropic.Op.inv q7 2) 27 rfl rfl
                                                                                                               have q49 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
                                                                                                               have q50 := Tropic.Lin.rscale _ _ _ _ q48 _ _ (Tropic.spot_intro q7 q30 0 q9 27 rfl rfl) _ _ q49
                                                                                                               have q51 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q30 _ (@Tropic.Lin.radd q7 q30 _ _
                                                                                                                 (@Tropic.spot_intro q7 q30 20 _ 27 rfl rfl) q18 _ (Tropic.spot_intro q7 q30 3 q18 27 rfl rfl) q9 _
                                                                                                                 (Tropic.spot_intro q7 q30 0 q9 27 rfl rfl) (@Tropic.Op.subRow q7 q9 q18))) _ q50
                                                                                                               have q52 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q7 q9 2) (Tropic.Op.oneRow q7)
                                                                                                               have q53 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q30 22 (1 / 2) 27 rfl rfl) _ _ q48 _ _ q52
                                                                                                               have q54 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q53 2) _ (@Tropic.Lin.rzTimes q7 q30 _ (@Tropic.Lin.radd q7 q30 _ _
                                                                                                                 (@Tropic.spot_intro q7 q30 23 _ 27 rfl rfl) _ _ q46 _ _ (Tropic.spot_intro q7 q30 22 (1 / 2) 27 rfl rfl)
                                                                                                                 (@Tropic.Op.subRow q7 _ _)) 2)
                                                                                                               have q55 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzPlus _ _ _ q51 _ q54)
                                                                                                               have q59 := fun (q57 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q9 q18)) => @Iff.mp (q18 < 1) _ (Tropic.Op.ltNot q7 q18 q9)
                                                                                                                 (Slot.ell_lt t) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q9 q18) (@Tropic.Step.sign_cover q7 _ q57))
                                                                                                               have q60 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q7 q30 20 _ 27 rfl rfl) (Classical.byContradiction q59)
                                                                                                               have q61 := Tropic.spot_intro q7 q30 23 (Tropic.Op.sub q7 (1 / 2) (HPrime.log p)) 27 rfl rfl
                                                                                                               have q62 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q7 (1 / 2)
                                                                                                                 (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                                                                                               have q63 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 23)))
                                                                                                                 (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q61 q62) 2
                                                                                                               have q64 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 20)) q60 _ q63
                                                                                                               have q67 := fun (q47 : ¬Tropic.Promo q7 true q18 (HPrime.log p)) => have q56 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                                                                                                 (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q46 q47) 2 :); have q65 := (Tropic.Lin.plus _ _ _ _ _
                                                                                                                 (Tropic.Lin.plus _ _ _ _ _ q55 _ q56) _ q64 :);
                                                                                                                 (Tropic.Lin.finish q7 q30 true q18 true (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro q7 q30 3 q18 27 rfl rfl)
                                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 20)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                    (Nat.pow 27 0))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 21)) 2) (Tropic.Pack.swap
                                                                                                                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 0)) 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                                                                                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                                    (Nat.pow 27 21)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 23))
                                                                                                                    (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 22)))) 2))) (Tropic.Pack.times
                                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 20))
                                                                                                                    (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 23))) 2))) q65 0 (@Tropic.checked q7 q30 _ 27 rfl rfl)
                                                                                                                    (@Iff.mp _ _ (Tropic.Op.ltNot q7 q14 q18) (HB.ell_pos (Slot.I t))) :)
                                                                                                               have q68 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q67)
                                                                                                               have q69 := Tropic.Mag.weak _ _ _ _ _ _ q46 _ _ (Tropic.spot_intro q7 q30 0 q9 27 rfl rfl) (@Tropic.Op.impApp _ _
                                                                                                                 (@Settings.on_p q3 p) hp) (Tropic.Step.cmp_link _ q44 _ _ q68 q20) (@Tropic.Mag.rightMark q7 q33 _ q32
                                                                                                                 (@Tropic.Mag.rootMark q7 q33))
                                                                                                               have q70 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q45 2) _ q69
                                                                                                               have q71 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q42 2) _ q70
                                                                                                               have q72 := Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q7 q30 3 q18 27 rfl rfl) _ _ q46 q68 q20 (Tropic.Mag.twoMark q7 q33)
                                                                                                               have q73 := Tropic.spot_intro q7 q30 1 (Slot.nu t) 27 rfl rfl
                                                                                                               have q75 := Tropic.Lin.ofZero _ _ false (Slot.nu t) _ (@Tropic.Lin.rzNeg q7 q30 _ (@Tropic.Lin.radd q7 q30 q26 _
                                                                                                                 (Tropic.spot_intro q7 q30 10 q26 27 rfl rfl) q24 _ (Tropic.spot_intro q7 q30 6 q24 27 rfl rfl) _ _ q73
                                                                                                                 (@Tropic.Op.subRow q7 _ q24)))
                                                                                                               have q80 := Tropic.spot_intro q7 q30 24 (Tropic.Op.sub q7 q23 q25) 27 rfl rfl
                                                                                                               have q81 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q23 q25)) (Tropic.Op.leSub q7 q23 q25) (@And.left _ _
                                                                                                                 (@And.right _ _ tl))
                                                                                                               have q86 := fun (q84 : Tropic.Good q7 true true q23) => @Iff.mp (0 < HB.a (Slot.I t)) (¬Tropic.Good q7 true true (HB.a
                                                                                                                 (Slot.I t))) (Tropic.Op.ltNot q7 q14 (HB.a (Slot.I t))) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                                                                                                                 (@Tropic.Step.inv_good q7 _ q23 rfl _ _) q84)
                                                                                                               have q88 := fun (q78 : ¬Tropic.Promo q7 true q23 q25) => have q79 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                                                 (Tropic.spot_intro q7 q30 8 q25 27 rfl rfl) q78 :); have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                 (Nat.pow 27 8))) q79 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 24))) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q80 q81) :);
                                                                                                                 have q83 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q30 _ q23 _ (@Tropic.Lin.radd q7 q30 _ _
                                                                                                                 (@Tropic.spot_intro q7 q30 24 _ 27 rfl rfl) q25 _ (Tropic.spot_intro q7 q30 8 q25 27 rfl rfl) q23 _
                                                                                                                 (Tropic.spot_intro q7 q30 5 q23 27 rfl rfl) (@Tropic.Op.subRow q7 q23 q25))) _ q82 :);
                                                                                                                 (Tropic.Lin.finish q7 q30 true q23 true (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.spot_intro q7 q30 5 q23 27 rfl rfl)
                                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 24)) (Tropic.Pack.spot (Nat.pow 27 8)))
                                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))
                                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 24))))) q83 0 (@Tropic.checked q7 q30 _ 27 rfl rfl) q86 :)
                                                                                                               have q89 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q88)
                                                                                                               have q90 := Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q7 q30 5 q23 27 rfl rfl) _ _
                                                                                                                 (Tropic.spot_intro q7 q30 8 q25 27 rfl rfl) q89 q36 (Tropic.Mag.twoMark q7 q33)
                                                                                                               have q93 := Tropic.spot_intro q7 q30 25 (Tropic.Op.sub q7 (Slot.t t) q25) 27 rfl rfl
                                                                                                               have q94 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (Slot.t t) q25)) (Tropic.Op.leSub q7 (Slot.t t) q25)
                                                                                                                 (@And.right _ _ (@And.right _ _ tl))
                                                                                                               have q98 := fun (q91 : ¬Tropic.Cmp q7 q44 (Slot.t t) q25) => have q92 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                                 (Tropic.spot_intro q7 q30 8 q25 27 rfl rfl) q91 :); have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                 (Nat.pow 27 8))) q92 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 25))) (Tropic.Lin.ofGood _ _ _
                                                                                                                 (Slot.t t) _ _ _ q93 q94) :); have q96 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q30 _ _ _
                                                                                                                 (@Tropic.Lin.radd q7 q30 _ _ (@Tropic.spot_intro q7 q30 25 _ 27 rfl rfl) q25 _ (Tropic.spot_intro q7 q30 8 q25 27 rfl rfl) _ _
                                                                                                                 (Tropic.spot_intro q7 q30 2 (Slot.t t) 27 rfl rfl) (@Tropic.Op.subRow q7 _ q25))) _ q95 :);
                                                                                                                 (Tropic.Lin.finish q7 q30 true (Slot.t t) true (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q7 q30 2
                                                                                                                    (Slot.t t) 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 25))
                                                                                                                    (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                    (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 25))))) q96 0
                                                                                                                    (@Tropic.checked q7 q30 _ 27 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q14 (Slot.t t)) (Slot.t_pos t)) :)
                                                                                                               have q99 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 2 (Slot.t t) 27 rfl rfl) _ _
                                                                                                                 (Tropic.spot_intro q7 q30 8 q25 27 rfl rfl) (Classical.byContradiction q98) q16 (Tropic.Mag.twoMark q7 q33)
                                                                                                               have q104 := @Iff.mp _ (¬Tropic.Cmp q7 q25 q27 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                                                               have q105 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q30 0 q9 27 rfl rfl)
                                                                                                               have q106 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q30 12 _ 27 rfl rfl) (@Tropic.Mag.rightMark q7 q33 _ q27
                                                                                                                 (Tropic.Mag.leftMark _ _ _ _ q40))
                                                                                                               have q107 := @Iff.mp _ (¬Tropic.Cmp q7 q32 q27 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                                                               have q108 := Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q7 q30 11 q27 27 rfl rfl) _ _
                                                                                                                 (@Tropic.spot_intro q7 q30 12 _ 27 rfl rfl) (Tropic.Step.cost_lb q7 q27) (Tropic.Step.cmp_z _ _ _ _ q107)
                                                                                                                 (Tropic.Mag.twoMark q7 q33)
                                                                                                               have q109 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q105) _ (Tropic.Mag.plus _ _ _ _ q106 _ q108)
                                                                                                               have q110 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 0 q9 27 rfl rfl) _ _
                                                                                                                 (Tropic.spot_intro q7 q30 11 q27 27 rfl rfl) q104 q12 _ q109 (@Tropic.checked q7 q30 _ 27 rfl rfl)
                                                                                                               have q111 := @Iff.mp _ (¬Tropic.Cmp q7 q27 q8 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                                                               have q112 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q30 14 _ 27 rfl rfl) (@Tropic.Mag.rightMark q7 q33 _ q8 q40)
                                                                                                               have q113 := @Iff.mp _ (¬Tropic.Cmp q7 q32 q8 q9) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
                                                                                                               have q114 := Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q7 q30 13 q8 27 rfl rfl) _ _
                                                                                                                 (@Tropic.spot_intro q7 q30 14 _ 27 rfl rfl) (Tropic.Step.cost_lb q7 q8) (Tropic.Step.cmp_z _ _ _ _ q113)
                                                                                                                 (Tropic.Mag.twoMark q7 q33)
                                                                                                               have q115 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q105) _ (Tropic.Mag.plus _ _ _ _ q112 _ q114)
                                                                                                               have q116 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 0 q9 27 rfl rfl) _ _
                                                                                                                 (Tropic.spot_intro q7 q30 13 q8 27 rfl rfl) q111 q12 _ q115 (@Tropic.checked q7 q30 _ 27 rfl rfl)
                                                                                                               have q118 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 q33 _ _ (@Tropic.Mag.leftMark q7 q33 _ q32
                                                                                                                 (@Tropic.Mag.rootMark q7 q33)))
                                                                                                               have q119 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 q30 15 _ 27 rfl rfl) _ _
                                                                                                                 (Tropic.spot_intro q7 q30 0 q9 27 rfl rfl) (And.left q5) (Tropic.Step.cmp_z _ _ _ _ q10) q118
                                                                                                               have q120 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 0 q9 27 rfl rfl) _ _
                                                                                                                 (@Tropic.spot_intro q7 q30 15 _ 27 rfl rfl) q10 q12 _ q119 (@Tropic.checked q7 q30 _ 27 rfl rfl)
                                                                                                               have q121 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q30 17 _ 27 rfl rfl) (@Tropic.Mag.rightMark q7 q33 _ _
                                                                                                                 (@Tropic.Mag.leftMark q7 q33 _ q32 (@Tropic.Mag.rootMark q7 q33)))
                                                                                                               have q122 := @Iff.mp _ (¬Tropic.Cmp q7 q11 (Scale.v q3.h) q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q5))
                                                                                                               have q123 := Tropic.Mag.weak _ _ _ q44 _ _ (@Tropic.spot_intro q7 q30 16 _ 27 rfl rfl) _ _
                                                                                                                 (@Tropic.spot_intro q7 q30 17 _ 27 rfl rfl) (@Tropic.Step.cost_lb q7 _) (Tropic.Step.cmp_z _ _ _ _ q122)
                                                                                                                 (Tropic.Mag.twoMark q7 q33)
                                                                                                               have q124 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q105) _ (Tropic.Mag.plus _ _ _ _ q121 _ q123)
                                                                                                               have q125 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 0 q9 27 rfl rfl) _ _
                                                                                                                 (@Tropic.spot_intro q7 q30 16 _ 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q5))) q12 _ q124
                                                                                                                 (@Tropic.checked q7 q30 _ 27 rfl rfl)
                                                                                                               have q127 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.h) (Scale.v q4) q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q5))
                                                                                                               have q128 := Tropic.Mag.weak _ _ _ q44 _ _ (@Tropic.spot_intro q7 q30 18 _ 27 rfl rfl) _ _
                                                                                                                 (@Tropic.spot_intro q7 q30 19 _ 27 rfl rfl) (@Tropic.Step.cost_lb q7 _) (Tropic.Step.cmp_z _ _ _ _ q127)
                                                                                                                 (Tropic.Mag.twoMark q7 q33)
                                                                                                               have q129 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q30 q33 _ _ (@Tropic.spot_intro q7 q30 19 _ 27 rfl rfl)
                                                                                                                 (@Tropic.Mag.leftMark q7 q33 _ q25 q41)) _ q128
                                                                                                               have q130 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q105) _ q129
                                                                                                               have q131 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 0 q9 27 rfl rfl) _ _
                                                                                                                 (@Tropic.spot_intro q7 q30 18 _ 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q5))) q12 _ q130
                                                                                                                 (@Tropic.checked q7 q30 _ 27 rfl rfl)
                                                                                                               have q141 := Tropic.Lin.ofZero _ _ true q26 _ (@Tropic.Lin.rzPlus q7 q30 _ (@Tropic.Lin.radd q7 q30 _ _
                                                                                                                 (@Tropic.spot_intro q7 q30 26 _ 27 rfl rfl) _ _ q73 _ _ (@Tropic.spot_intro q7 q30 27 _ 27 rfl rfl)
                                                                                                                 (@Tropic.Op.subRow q7 _ _)) _ (@Tropic.Lin.radd q7 q30 q26 _ (Tropic.spot_intro q7 q30 10 q26 27 rfl rfl) q24 _
                                                                                                                 (Tropic.spot_intro q7 q30 6 q24 27 rfl rfl) _ _ q73 (@Tropic.Op.subRow q7 _ q24)))
                                                                                                               have q142 := Tropic.spot_intro q7 q30 27 (Slot.mu t / Slot.b t) 27 rfl rfl
                                                                                                               have q146 := fun (q144 : ¬Tropic.Good q7 true false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q7 true true (Slot.t t))
                                                                                                                 (Tropic.Op.ltNot q7 q14 (Slot.t t)) (Slot.t_pos t) (Tropic.Step.sign_cover _ _ q144)
                                                                                                               have q149 := fun (q147 : ¬Tropic.Good q7 true false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q7 true true q18)
                                                                                                                 (Tropic.Op.ltNot q7 q14 q18) (HB.ell_pos (Slot.I t)) (Tropic.Step.sign_cover _ _ q147)
                                                                                                               have q150 := Tropic.Step.prod_sign q7 (Slot.t t) q18 q21 rfl false false (Classical.byContradiction q146)
                                                                                                                 (Classical.byContradiction q149)
                                                                                                               let q152 := Tropic.Op.inv q7 (HB.b (Slot.I t))
                                                                                                               have q155 := Tropic.Step.inv_good q7 (HB.b (Slot.I t)) q152 rfl false false
                                                                                                               let q160 := Tropic.Op.inv q7 d
                                                                                                               have q162 := fun (q159 : Tropic.Good q7 false false q160) => @Iff.mp (0 < d) (¬Tropic.Good q7 true true d)
                                                                                                                 (Tropic.Op.ltNot q7 q14 d) pos (@Iff.mp _ _ (@Tropic.Step.inv_good q7 d q160 rfl _ _) (@Tropic.Step.of_zero q7 q160 _ q159))
                                                                                                               have q164 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q7 q30 _ (@Tropic.Lin.radd q7 q30 _ _
                                                                                                                 (@Tropic.spot_intro q7 q30 31 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q30 32 _ 27 rfl rfl) _ _
                                                                                                                 (@Tropic.spot_intro q7 q30 29 _ 27 rfl rfl) (@Tropic.Op.subRow q7 _ _))) 2
                                                                                                               have q165 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q30 _ (@Tropic.Lin.radd q7 q30 _ _
                                                                                                                 (@Tropic.spot_intro q7 q30 28 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q30 29 _ 27 rfl rfl) q29 _
                                                                                                                 (Tropic.spot_intro q7 q30 30 q29 27 rfl rfl) (@Tropic.Op.subRow q7 q29 _))) _ q164
                                                                                                               have q166 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q30 _ (@Tropic.Lin.rscale q7 q30 _ _
                                                                                                                 (@Tropic.spot_intro q7 q30 33 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q30 32 _ 27 rfl rfl) 1 2
                                                                                                                 (@Tropic.Op.scaleMul q7 _ _ _ 1 2 rfl (Tropic.Op.castRow q7 2)))) _ (@Tropic.Lin.radd q7 q30 _ _
                                                                                                                 (@Tropic.spot_intro q7 q30 34 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q30 33 _ 27 rfl rfl) _ _
                                                                                                                 (@Tropic.spot_intro q7 q30 29 _ 27 rfl rfl) (@Tropic.Op.subRow q7 _ _))
                                                                                                               have q167 := Tropic.Lin.ofZero _ _ true q29 _ (Tropic.Lin.rzPlus _ _ _ q165 _ q166)
                                                                                                               have q168 := Tropic.spot_intro q7 q30 28 (Tropic.Op.sub q7 q29 (HB.b (Slot.I s))) 27 rfl rfl
                                                                                                               have q169 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q29 _) c)
                                                                                                               have q170 := Tropic.Lin.plus _ _ _ _ _ q167 (Tropic.Pack.spot (Nat.pow 27 28)) (Tropic.Lin.ofGood _ _ _ q29 _ _ _ q168 q169)
                                                                                                               have q172 := Tropic.Op.ltNot q7 (HB.a (Slot.I s)) (HB.b (Slot.I s))
                                                                                                               have q174 := fun (q171 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 (HB.b (Slot.I s)) (HB.a (Slot.I s)))) => Iff.mp q172 (HB.lt
                                                                                                                 (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 _ _) (@Tropic.Step.sign_cover q7 _ q171))
                                                                                                               have q175 := Tropic.Lin.ofGood _ _ _ q29 _ _ _ (@Tropic.spot_intro q7 q30 31 _ 27 rfl rfl) (Classical.byContradiction q174)
                                                                                                               have q176 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 31)) q175 2
                                                                                                               have q177 := Tropic.spot_intro q7 q30 34 (Tropic.Op.sub q7 (HB.b (Slot.I s)) (2 * Slot.a s)) 27 rfl rfl
                                                                                                               have q178 := Tropic.Op.leSub q7 (HB.b (Slot.I s)) (2 * Slot.a s)
                                                                                                               have q179 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (HB.b (Slot.I s)) (2 * Slot.a s))) q178 (Params.b_le s)
                                                                                                               have q180 := Tropic.Lin.plus _ _ _ _ _ q176 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 34)))
                                                                                                                 (Tropic.Lin.ofGood _ _ _ q29 _ _ _ q177 q179)
                                                                                                               have q182 := fun (q163 : ¬Tropic.Good q7 true false q29) => Tropic.Lin.finish q7 q30 true q29 false (Tropic.Pack.spot
                                                                                                                 (Nat.pow 27 30)) (Tropic.spot_intro q7 q30 30 q29 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 28)) (Tropic.Pack.spot
                                                                                                                 (Nat.pow 27 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 30))))) (Tropic.Pack.times (Tropic.Pack.swap
                                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 31)) (Tropic.Pack.spot (Nat.pow 27 32))) (Tropic.Pack.swap
                                                                                                                 (Tropic.Pack.spot (Nat.pow 27 29))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                                 (Tropic.Pack.spot (Nat.pow 27 33)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 32)) 2))))
                                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 34)) (Tropic.Pack.spot (Nat.pow 27 33))) (Tropic.Pack.swap
                                                                                                                 (Tropic.Pack.spot (Nat.pow 27 29)))))) (Tropic.Pack.spot (Nat.pow 27 28))) (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                                 (Tropic.Pack.spot (Nat.pow 27 31)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 34)))))
                                                                                                                 (Tropic.Lin.plus _ _ _ _ _ q170 _ q180) 0 (@Tropic.checked q7 q30 _ 27 rfl rfl) q163
                                                                                                               have q185 := fun (q183 : ¬Tropic.Good q7 true false q160) => @Iff.mp (0 < d) (¬Tropic.Good q7 true true d)
                                                                                                                 (Tropic.Op.ltNot q7 q14 d) pos (@Iff.mp _ _ (@Tropic.Step.inv_good q7 d q160 rfl _ _) (@Tropic.Step.sign_cover q7 q160 q183))
                                                                                                               have q193 := Tropic.spot_intro q7 q30 26 (Tropic.Op.sub q7 (Slot.mu t / Slot.b t) (Slot.nu t)) 27 rfl rfl
                                                                                                               have q194 := Tropic.Op.leSub q7 (Slot.mu t / Slot.b t) (Slot.nu t)
                                                                                                               have q195 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (Slot.mu t / Slot.b t) (Slot.nu t))) q194 (And.left
                                                                                                                 (Slot.nu_bounds t))
                                                                                                               have q208 := Tropic.checked q7 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap
                                                                                                                 (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                 (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))
                                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap
                                                                                                                 (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                 (Nat.pow 27 7))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap
                                                                                                                 (Tropic.Pack.spot (Nat.pow 27 8)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                 (Nat.pow 27 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap
                                                                                                                 (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                 (Nat.pow 27 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                 (Nat.pow 27 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                 (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                 (Nat.pow 27 10))))))))) 27 rfl rfl
                                                                                                               have q213 := fun (q1 : ¬Scale.Mod q4 (Slot.nu t)) => have q133 := (fun (q76 : Tropic.Cmp q7 q44 (Slot.nu t) q24) =>
                                                                                                                 have q77 := (Tropic.Mag.weak _ _ _ _ _ _ q73 _ _ (Tropic.spot_intro q7 q30 6 q24 27 rfl rfl) q76
                                                                                                                 (@Tropic.Step.cmp_z q7 _ _ q9 q1) (Tropic.Mag.twoMark q7 q33) :); have q100 := (Tropic.Mag.plus _ _ _ _ q77 _
                                                                                                                 (Tropic.Mag.plus _ _ _ _ q90 _ q99) :); have q101 := (Tropic.Mag.plus _ _ _ _
                                                                                                                 (@Tropic.Mag.plus q7 q30 q33 _ q69 _ q72) _ q100 :); have q102 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q30 q33 _ q39 _
                                                                                                                 (@Tropic.Mag.plus q7 q30 q33 _ (Tropic.Mag.times _ _ _ _ q42 2) _ (Tropic.Mag.times _ _ _ _ q45 2))) _ q101 :);
                                                                                                                 have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 0 q9 27 rfl rfl) _ _ q73 q1 q12 _ q102
                                                                                                                 (@Tropic.checked q7 q30 _ 27 rfl rfl) :); have q117 := (Tropic.Mag.joinOut _ _ _ _
                                                                                                                 (Tropic.Mag.joinOut _ _ _ _ q103 q110) q116 :); have q126 := (Tropic.Mag.joinOut _ _ _ _
                                                                                                                 (Tropic.Mag.joinOut _ _ _ _ q117 q120) q125 :); have q132 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q126 q131)
                                                                                                                 (@Tropic.Mag.forceOut q7 q30 q33 q32 q9 _ (Tropic.spot_intro q7 q30 0 q9 27 rfl rfl) q25 _
                                                                                                                 (Tropic.spot_intro q7 q30 8 q25 27 rfl rfl) q43 q12 _ (@Tropic.Mag.plus q7 q30 q33 _ (Tropic.Mag.ofUnit _ _ q33 _ q105) _
                                                                                                                 (@Tropic.Mag.plus q7 q30 q33 _ q42 _ q45)) (@Tropic.checked q7 q30 _ 27 rfl rfl)) :); (Tropic.Mag.finish _ _ q132 :) :);
                                                                                                                 have q134 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q30 6 q24 27 rfl rfl) q133 :); have q138 := (fun
                                                                                                                 (q74 : ¬Tropic.Cmp q7 q44 (Slot.nu t) q26) => have q135 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                                                                 (Tropic.spot_intro q7 q30 10 q26 27 rfl rfl) q74 :); have q136 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                                                                 (Nat.pow 27 6)) q134 (Tropic.Pack.spot (Nat.pow 27 10)) q135 :); (Tropic.Lin.finish q7 q30 false (Slot.nu t) false
                                                                                                                 (Tropic.Pack.spot (Nat.pow 27 1)) q73 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                 (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))))) (Tropic.Pack.plus
                                                                                                                 (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot (Nat.pow 27 10)))) (Tropic.Lin.plus _ _ _ _ _ q75 _ q136) 0
                                                                                                                 (@Tropic.checked q7 q30 _ 27 rfl rfl) (@Tropic.Step.cmp_z q7 _ _ q9 q1) :) :);
                                                                                                                 have q139 := (Tropic.Mag.weak _ _ _ _ _ _ q73 _ _ (Tropic.spot_intro q7 q30 10 q26 27 rfl rfl) (Classical.byContradiction q138)
                                                                                                                 (@Tropic.Step.cmp_z q7 _ _ q9 q1) (Tropic.Mag.twoMark q7 q33) :); have q154 := (Tropic.Step.cmp_link _ _ _ _
                                                                                                                 (Classical.byContradiction q138) (@Tropic.Step.cmp_z q7 _ _ q9 q1) :); have q191 := (fun (q143 : Tropic.Promo q7 false q26
                                                                                                                 (Slot.mu t / Slot.b t)) => have q158 := (fun (q153 : Tropic.Good q7 false false (HB.b (Slot.I t))) =>
                                                                                                                 have q156 := (Tropic.Step.prod_right _ q21 _ (Slot.mu t / Slot.b t) (Tropic.Op.divRow q7 q21 (HB.b (Slot.I t)))
                                                                                                                 (Iff.mpr q155 q153) :); (Tropic.Step.cmp_link _ q44 _ _ (Tropic.Step.promo_cmp _ _ _ _ q143) q154 q156 :) :); have q189 := (fun
                                                                                                                 (q151 : ¬Tropic.Good q7 true false q152) => have q186 := (Tropic.Step.prod_sign q7 (HB.b (Slot.I t)) q160 q29
                                                                                                                 (Tropic.Op.divRow q7 (HB.b (Slot.I t)) d) true false (@Iff.mp _ _ (@Tropic.Step.inv_good q7 _ q152 rfl _ _)
                                                                                                                 (@Tropic.Step.sign_cover q7 q152 q151)) (Classical.byContradiction q185) :); have q187 := (Tropic.Step.sign_zero _ _
                                                                                                                 (Classical.byContradiction q182) q186 :); (Tropic.Step.prod_nz q7 (HB.b (Slot.I t)) q160 q29 (Tropic.Op.divRow q7 (HB.b
                                                                                                                 (Slot.I t)) d) q158 q162 q187 :) :); have q190 := (Tropic.Step.prod_sign q7 q21 q152 (Slot.mu t / Slot.b t)
                                                                                                                 (Tropic.Op.divRow q7 q21 (HB.b (Slot.I t))) false false q150 (Classical.byContradiction q189) :);
                                                                                                                 (Tropic.Step.promo_sign _ _ _ _ q143 q190 :) :); have q192 := (Tropic.Lin.plus _ _ _ _ _ q141 (Tropic.Pack.spot
                                                                                                                 (Nat.pow 27 27)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q142 q191) :); have q201 := (fun (q198 : Tropic.Good q7 true false q26) =>
                                                                                                                 have q199 := (Tropic.Step.sign_zero _ _ q198 (@Iff.mp _ _ (@Tropic.Op.leSub q7 _ q24) (@And.right _ _ (Slot.nu_bounds t))) :);
                                                                                                                 (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q138) (@Tropic.Step.cmp_z q7 _ _ q9 q1) q199 :) :); have q203 := (fun
                                                                                                                 (q140 : ¬Tropic.Cmp q7 q44 q26 q24) => have q196 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                                 (Tropic.spot_intro q7 q30 6 q24 27 rfl rfl) q140 :); have q197 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                 (Nat.pow 27 26))) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q193 q195) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) q196 :);
                                                                                                                 (Tropic.Lin.finish q7 q30 true q26 false (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.spot_intro q7 q30 10 q26 27 rfl rfl)
                                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 26))
                                                                                                                 (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 27)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                 (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))))
                                                                                                                 (Tropic.Pack.spot (Nat.pow 27 27))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 26))) (Tropic.Pack.swap
                                                                                                                 (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Lin.plus _ _ _ _ _ q192 _ q197) 0
                                                                                                                 (@Tropic.checked q7 q30 _ 27 rfl rfl) q201 :) :); have q204 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                                 (Tropic.spot_intro q7 q30 10 q26 27 rfl rfl) _ _ (Tropic.spot_intro q7 q30 6 q24 27 rfl rfl)
                                                                                                                 (Classical.byContradiction q203) q154 (Tropic.Mag.twoMark q7 q33) :); have q205 := (Tropic.Mag.plus _ _ _ _ q90 _
                                                                                                                 (Tropic.Mag.plus _ _ _ _ q99 _ q204) :); have q206 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q72 _ q139) _ q205 :);
                                                                                                                 have q207 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q39 _ q71) _ q206 :);
                                                                                                                 have q209 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 0 q9 27 rfl rfl) _ _ q73 q1 q12 _ q207 q208 :);
                                                                                                                 have q210 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q209 q110) q116 :);
                                                                                                                 have q211 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q210 q120) q125 :);
                                                                                                                 have q212 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q211 q131) (@Tropic.Mag.forceOut q7 q30 q33 q32 q9 _
                                                                                                                 (Tropic.spot_intro q7 q30 0 q9 27 rfl rfl) q25 _ (Tropic.spot_intro q7 q30 8 q25 27 rfl rfl) q43 q12 _
                                                                                                                 (@Tropic.Mag.plus q7 q30 q33 _ (Tropic.Mag.ofUnit _ _ q33 _ q105) _ (@Tropic.Mag.plus q7 q30 q33 _ q42 _ q45))
                                                                                                                 (@Tropic.checked q7 q30 _ 27 rfl rfl)) :); (Tropic.Mag.finish _ _ q212 :)
                                                                                                               exact Classical.byContradiction q213)),← mul_assoc]
  conv_rhs => rw [← ft]
  refine Slot.tighten (hf := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_angle b J) (Transfer.Prog.plot_read ((_ : (_ : (_ : PUnit.{1}) × Stamp) × ℝ) × ℝ) (fun ρ => Stamp) (fun ρ =>
                                  if h : ρ.1.1.2.a ≤ ρ.1.2 ∧ ρ.1.2 < ρ.2 ∧ ρ.2 ≤ ρ.1.1.2.b then { a := ρ.1.2, b := ρ.2, pos := Slot.trim._proof_1 ρ h, lt := Slot.trim._proof_2 ρ h, t := ρ.1.1.2.t, t_pos := Slot.trim._proof_3 ρ, b_le := Slot.trim._proof_4 ρ h } else ρ.1.1.2)
                                  (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Stamp) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Stamp)
                                  (fixed Stamp) Transfer.Prog.empty s) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 / ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
                                  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => ρ.2.a)
                                  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand)
                                  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) ‹Plot x›))))) (legal_auto d J)))) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ =>
                                  ρ.1.2 / ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band)
                                  (fun ρ => ℝ) (fun ρ => ρ.2.b) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand)
                                  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) ‹Plot x›))))) (legal_auto d J)))))) ‹Plot x›) (legal_auto p J)) (by 
                          (set_option backward.isDefEq.respectTransparency false in
                           let q2 := z.toParams
                           let q3 := q2.toSettings
                           let q4 := q3.G
                           have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                           let q7 := Params.floorWide q2
                           let q8 := Tropic.Step.one q6
                           have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (Scale.v (Params.d q2)) q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                           have q10 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                           have q11 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (Params.d q2)) q3.bar q8) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))
                           have q12 := Tropic.Step.cmp_link q6 (Scale.v q3.r) q3.bar q8 (And.left q10) (Tropic.Step.cmp_z _ _ _ _ q11)
                           let q13 := Scale.v q4
                           let q14 := Params.slotCap q2
                           have q15 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q7 (Scale.v (Params.d q2))) (Scale.v q3.r)) (Scale.v q3.h)) q13) q14)
                           have q16 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15)
                           have q17 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q16)
                           let q18 := (Slot.a t)⁻¹
                           let q19 := HB.a (Slot.I t)
                           let q20 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => Scale.v (Params.d q2)) (Tropic.fork q6 2 (fun h =>
                                                              Tropic.Step.cost q6 (Scale.v (Params.d q2))) (Tropic.fork q6 3 (fun h => q3.bar) fun h => Scale.v q3.h))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6
                                                              (Scale.v q3.h)) fun h => q13) (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 q13) (Tropic.fork q6 8 (fun h => Slot.t t) fun h => Tropic.Step.cost q6 q14)))) (Tropic.fork q6 14
                             (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q14) fun h => q7) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 13 (fun h => Tropic.Op.sub q6 q18 q14) fun h => q18))) (Tropic.fork q6 16
                             (Tropic.fork q6 15 (fun h => Tropic.Op.sub q6 (HB.b (Slot.I t)) q14) fun h => HB.b (Slot.I t)) (Tropic.fork q6 17 (fun h => Tropic.Op.sub q6 (HB.b (Slot.I t)) q19) (Tropic.fork q6 18 (fun h => q19) fun h =>
                             Tropic.Op.sub q6 (Slot.t t) q14)))) }
                           have q21 := Tropic.spot_intro q6 q20 2 (Tropic.Step.cost q6 (Scale.v (Params.d q2))) 11 rfl rfl
                           have q22 := Tropic.Mag.marked _ _ _ _ _ q21 (Tropic.Mag.rightMark _ _ _ _ q17)
                           let q23 := Scale.v q3.u
                           have q24 := @Iff.mp _ (¬Tropic.Cmp q6 q23 (Scale.v (Params.d q2)) q8) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
                           let q25 := Tropic.Step.two q6
                           have q26 := Tropic.spot_intro q6 q20 1 (Scale.v (Params.d q2)) 11 rfl rfl
                           have q27 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q7 (Scale.v (Params.d q2))) (Scale.v q3.r)) (Scale.v q3.h)) q13) q14)
                           have q28 := Tropic.Mag.weak _ _ _ q25 _ _ q26 _ _ q21 (Tropic.Step.cost_lb q6 (Scale.v (Params.d q2))) (Tropic.Step.cmp_z _ _ _ _ q24) q27
                           have q29 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q8 11 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q22 _ q28)
                           have q30 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q9 q12 _ q29 (@Tropic.checked q6 q20 _ 11 rfl rfl)
                           have q31 := Tropic.Mag.joinOut _ _ _ _ q30 (@Tropic.Mag.forceOut q6 q20 _ _ q8 _ (@Tropic.spot_intro q6 q20 0 q8 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 3 _ 11 rfl rfl) q11 q12 _
                             (@Tropic.Mag.weak q6 q20 _ _ _ _ (@Tropic.spot_intro q6 q20 3 _ 11 rfl rfl) q8 _ (@Tropic.spot_intro q6 q20 0 q8 11 rfl rfl) (And.left q10) (Tropic.Step.cmp_z _ _ _ _ q11) (@Tropic.Mag.rightMark q6 _ _ _
                             (Tropic.Mag.leftMark _ _ _ _ q16))) (@Tropic.checked q6 q20 _ 11 rfl rfl))
                           have q32 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q3.r) (Scale.v q3.h) q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q10))
                           have q33 := Tropic.Mag.weak _ _ _ q25 _ _ (@Tropic.spot_intro q6 q20 4 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 5 _ 11 rfl rfl) (@Tropic.Step.cost_lb q6 _) (Tropic.Step.cmp_z _ _ _ _ q32) q27
                           have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q20 _ _ _ (@Tropic.spot_intro q6 q20 5 _ 11 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q16)) _ q33
                           have q35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q20 _ _ (@Tropic.Mag.ofOne q6 q20 _ (Tropic.spot_intro q6 q20 0 q8 11 rfl rfl))) _ q34
                           have q36 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 0 q8 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 4 _ 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q10))) q12 _ q35
                             (@Tropic.checked q6 q20 _ 11 rfl rfl)
                           have q37 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q3.h) q13 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q10))
                           have q38 := Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q6 q20 6 q13 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 7 _ 11 rfl rfl) (Tropic.Step.cost_lb q6 q13) (Tropic.Step.cmp_z _ _ _ _ q37) q27
                           have q39 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q20 _ q13 _ (@Tropic.spot_intro q6 q20 7 _ 11 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q13 (Tropic.Mag.leftMark _ _ _ _ q15))) _ q38
                           have q40 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q20 _ _ (@Tropic.Mag.ofOne q6 q20 _ (Tropic.spot_intro q6 q20 0 q8 11 rfl rfl))) _ q39
                           have q41 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 0 q8 11 rfl rfl) _ _ (Tropic.spot_intro q6 q20 6 q13 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q10))) q12 _ q40
                             (@Tropic.checked q6 q20 _ 11 rfl rfl)
                           have q42 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q31 q36) q41
                           have q45 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q13 q14) q7) (Scale.v (Params.d q2))) (Scale.v q3.r)) (Scale.v q3.h))
                           have q46 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q45)
                           have q47 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q46)
                           have q48 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q20 9 _ 11 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q47)
                           have q49 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q20 _ _ (@Tropic.Mag.ofOne q6 q20 _ (Tropic.spot_intro q6 q20 0 q8 11 rfl rfl))) _ q48
                           have q50 := @Iff.mp _ (¬Tropic.Cmp q6 q23 q14 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                           have q51 := Tropic.spot_intro q6 q20 9 (Tropic.Step.cost q6 q14) 11 rfl rfl
                           have q52 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q13 q14) q7) (Scale.v (Params.d q2))) (Scale.v q3.r)) (Scale.v q3.h))
                           have q53 := Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q6 q20 10 q14 11 rfl rfl) _ _ q51 (Tropic.Step.cost_lb q6 q14) (Tropic.Step.cmp_z _ _ _ _ q50) q52
                           have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 15 _ 11 rfl rfl) q14 _ (Tropic.spot_intro q6 q20 10 q14 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 16 _ 11 rfl rfl)
                             (@Tropic.Op.subRow q6 _ q14)) _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 17 _ 11 rfl rfl) q19 _ (Tropic.spot_intro q6 q20 18 q19 11 rfl rfl) _ _
                             (@Tropic.spot_intro q6 q20 16 _ 11 rfl rfl) (@Tropic.Op.subRow q6 _ q19)))
                           have q60 := fun (q58 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 (HB.b (Slot.I t)) q19)) => Iff.mp (Tropic.Op.ltNot q6 q19 (HB.b (Slot.I t))) (HB.lt (Slot.I t)) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 _ q19)
                             (@Tropic.Step.sign_cover q6 _ q58))
                           have q61 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro q6 q20 17 _ 11 rfl rfl) (Classical.byContradiction q60)
                           have q62 := Tropic.spot_intro q6 q20 15 (Tropic.Op.sub q6 (HB.b (Slot.I t)) q14) 11 rfl rfl
                           have q63 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (HB.b (Slot.I t)) q14)) (Tropic.Op.leSub q6 (HB.b (Slot.I t)) q14) (@And.left _ _ tl)
                           have q64 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 15))) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q62 q63) (Tropic.Pack.spot (Nat.pow 11 17)) q61
                           have q66 := fun (q54 : ¬Tropic.Cmp q6 q25 q19 q14) => have q56 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q20 10 q14 11 rfl rfl) q54 :); have q57 := (Tropic.Lin.plus _ _ _ _ _
                             (Tropic.Lin.ofZero _ _ true q19 _ q55) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) q56 :);
                             (Tropic.Lin.finish q6 q20 true q19 true (Tropic.Pack.spot (Nat.pow 11 18)) (Tropic.spot_intro q6 q20 18 q19 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 11 15)) (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 11 17)) (Tropic.Pack.spot (Nat.pow 11 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 16)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 11 15))) (Tropic.Pack.spot (Nat.pow 11 17)))) (Tropic.Lin.plus _ _ _ _ _ q57 _ q64) 0 (@Tropic.checked q6 q20 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q19)
                             (@HB.a_pos _)) :)
                           let q68 := Tropic.Step.zero q6
                           have q72 := fun (q67 : Tropic.Good q6 false false q19) => have q69 := (Iff.mpr (Tropic.Step.inv_good q6 q19 q18 rfl false false) q67 :); have q70 := (Iff.mp (Tropic.Step.inv_good q6 q19 q18 rfl true true)
                             (Tropic.Step.of_zero q6 q18 true q69) :); (@Iff.mp (0 < q19) (¬Tropic.Good q6 true true q19) (Tropic.Op.ltNot q6 q68 q19) (HB.a_pos (Slot.I t)) q70 :)
                           have q73 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 18 q19 11 rfl rfl) _ _ (Tropic.spot_intro q6 q20 10 q14 11 rfl rfl) (Classical.byContradiction q66) q72 q52
                           have q74 := Tropic.Mag.plus _ _ _ _ q49 _ (Tropic.Mag.plus _ _ _ _ q53 _ q73)
                           have q76 := @Iff.mp _ (¬Tropic.Cmp q6 q14 q7 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                           have q77 := @Iff.mp _ (¬Tropic.Cmp q6 q23 q7 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                           have q78 := Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q6 q20 11 q7 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 12 _ 11 rfl rfl) (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q77) q52
                           have q79 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q20 _ q7 _ (@Tropic.spot_intro q6 q20 12 _ 11 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q7 (Tropic.Mag.leftMark _ _ _ _ q46))) _ q78
                           have q80 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q20 _ _ (@Tropic.Mag.ofOne q6 q20 _ (Tropic.spot_intro q6 q20 0 q8 11 rfl rfl))) _ q79
                           have q81 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 0 q8 11 rfl rfl) _ _ (Tropic.spot_intro q6 q20 11 q7 11 rfl rfl) q76 q12 _ q80 (@Tropic.checked q6 q20 _ 11 rfl rfl)
                           have q82 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q20 _ _ (@Tropic.Mag.ofOne q6 q20 _ (Tropic.spot_intro q6 q20 0 q8 11 rfl rfl))) _ (@Tropic.Mag.plus q6 q20 _ _ (@Tropic.Mag.marked q6 q20 _ _ _ q21
                             (@Tropic.Mag.rightMark q6 _ _ _ q46)) _ (@Tropic.Mag.weak q6 q20 _ q25 _ _ q26 _ _ q21 (Tropic.Step.cost_lb q6 (Scale.v (Params.d q2))) (Tropic.Step.cmp_z _ _ _ _ q24) q52))
                           have q83 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 0 q8 11 rfl rfl) _ _ q26 q9 q12 _ q82 (@Tropic.checked q6 q20 _ 11 rfl rfl)
                           have q86 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q20 _ _ (@Tropic.Mag.ofOne q6 q20 _ (Tropic.spot_intro q6 q20 0 q8 11 rfl rfl))) _ (@Tropic.Mag.plus q6 q20 _ _ (@Tropic.Mag.marked q6 q20 _ _ _
                             (@Tropic.spot_intro q6 q20 5 _ 11 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q45)) _ (@Tropic.Mag.weak q6 q20 _ q25 _ _ (@Tropic.spot_intro q6 q20 4 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 5 _ 11 rfl rfl)
                             (@Tropic.Step.cost_lb q6 _) (Tropic.Step.cmp_z _ _ _ _ q32) q52))
                           have q87 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 0 q8 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 4 _ 11 rfl rfl) q32 q12 _ q86 (@Tropic.checked q6 q20 _ 11 rfl rfl)
                           have q88 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q20 _ _ (@Tropic.Mag.ofOne q6 q20 _ (Tropic.spot_intro q6 q20 0 q8 11 rfl rfl))) _ (@Tropic.Mag.plus q6 q20 _ _ (@Tropic.Mag.marked q6 q20 _ q13 _
                             (@Tropic.spot_intro q6 q20 7 _ 11 rfl rfl) (@Tropic.Mag.leftMark q6 _ q13 q14 q47)) _ (@Tropic.Mag.weak q6 q20 _ q25 q13 _ (Tropic.spot_intro q6 q20 6 q13 11 rfl rfl) _ _
                             (@Tropic.spot_intro q6 q20 7 _ 11 rfl rfl) (Tropic.Step.cost_lb q6 q13) (Tropic.Step.cmp_z _ _ _ _ q37) q52))
                           have q89 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 0 q8 11 rfl rfl) _ _ (Tropic.spot_intro q6 q20 6 q13 11 rfl rfl) q37 q12 _ q88 (@Tropic.checked q6 q20 _ 11 rfl rfl)
                           have q91 := fun (q44 : ¬Tropic.Cmp q6 q13 q19 q8) => have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 0 q8 11 rfl rfl) _ _ (Tropic.spot_intro q6 q20 18 q19 11 rfl rfl) q44 q12 _ q74
                             (@Tropic.checked q6 q20 _ 11 rfl rfl) :); have q84 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q75 q81) q83 :); have q85 := (Tropic.Mag.joinOut _ _ _ _ q84 (@Tropic.Mag.forceOut q6 q20 _ _ q8 _
                             (Tropic.spot_intro q6 q20 0 q8 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 3 _ 11 rfl rfl) q11 q12 _ (@Tropic.Mag.weak q6 q20 _ _ _ _ (@Tropic.spot_intro q6 q20 3 _ 11 rfl rfl) q8 _
                             (Tropic.spot_intro q6 q20 0 q8 11 rfl rfl) (And.left q10) (Tropic.Step.cmp_z _ _ _ _ q11) (@Tropic.Mag.rightMark q6 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q45))) (@Tropic.checked q6 q20 _ 11 rfl rfl)) :);
                             have q90 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q85 q87) q89 :); (Tropic.Mag.finish _ _ q90 :)
                           have q95 := Tropic.spot_intro q6 q20 13 (Tropic.Op.sub q6 q18 q14) 11 rfl rfl
                           have q96 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q18 q14)) (Tropic.Op.leSub q6 q18 q14) (@And.left _ _ (@And.right _ _ tl))
                           have q101 := fun (q99 : Tropic.Good q6 true true q18) => @Iff.mp (0 < q19) (¬Tropic.Good q6 true true q19) (Tropic.Op.ltNot q6 q68 q19) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                             (Tropic.Step.inv_good q6 q19 q18 rfl true true) q99)
                           have q103 := fun (q93 : ¬Tropic.Cmp q6 q25 q18 q14) => have q94 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q20 10 q14 11 rfl rfl) q93 :); have q97 := (Tropic.Lin.plus _ _ _ _
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) q94 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 13))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q95 q96) :); have q98 := (Tropic.Lin.plus _ _ _ _ _
                             (@Tropic.Lin.ofZero q6 q20 _ q18 _ (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 13 _ 11 rfl rfl) q14 _ (Tropic.spot_intro q6 q20 10 q14 11 rfl rfl) q18 _ (Tropic.spot_intro q6 q20 14 q18 11 rfl rfl)
                             (@Tropic.Op.subRow q6 q18 q14))) _ q97 :); (Tropic.Lin.finish q6 q20 true q18 true (Tropic.Pack.spot (Nat.pow 11 14)) (Tropic.spot_intro q6 q20 14 q18 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 13)) (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 14)))) (Tropic.Pack.plus
                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 13))))) q98 0 (@Tropic.checked q6 q20 _ 11 rfl rfl) q101 :)
                           have q106 := fun (q104 : Tropic.Good q6 false false q18) => @Iff.mp (0 < q19) (¬Tropic.Good q6 true true q19) (Tropic.Op.ltNot q6 q68 q19) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                             (Tropic.Step.inv_good q6 q19 q18 rfl true true) (@Tropic.Step.of_zero q6 q18 _ q104))
                           have q107 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 14 q18 11 rfl rfl) _ _ (Tropic.spot_intro q6 q20 10 q14 11 rfl rfl) (Classical.byContradiction q103) q106 q52
                           have q108 := Tropic.Mag.plus _ _ _ _ q49 _ (Tropic.Mag.plus _ _ _ _ q53 _ q107)
                           have q113 := fun (q92 : ¬Tropic.Cmp q6 q13 q18 q8) => have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 0 q8 11 rfl rfl) _ _ (Tropic.spot_intro q6 q20 14 q18 11 rfl rfl) q92 q12 _ q108
                             (@Tropic.checked q6 q20 _ 11 rfl rfl) :); have q110 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q109 q81) q83 :); have q111 := (Tropic.Mag.joinOut _ _ _ _ q110
                             (@Tropic.Mag.forceOut q6 q20 _ _ q8 _ (Tropic.spot_intro q6 q20 0 q8 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 3 _ 11 rfl rfl) q11 q12 _ (@Tropic.Mag.weak q6 q20 _ _ _ _
                             (@Tropic.spot_intro q6 q20 3 _ 11 rfl rfl) q8 _ (Tropic.spot_intro q6 q20 0 q8 11 rfl rfl) (And.left q10) (Tropic.Step.cmp_z _ _ _ _ q11) (@Tropic.Mag.rightMark q6 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q45)))
                             (@Tropic.checked q6 q20 _ 11 rfl rfl)) :); have q112 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q111 q87) q89 :); (Tropic.Mag.finish _ _ q112 :)
                           have q119 := Tropic.spot_intro q6 q20 19 (Tropic.Op.sub q6 (Slot.t t) q14) 11 rfl rfl
                           have q120 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Slot.t t) q14)) (Tropic.Op.leSub q6 (Slot.t t) q14) (@And.right _ _ (@And.right _ _ tl))
                           have q121 := Tropic.Lin.ofGood _ _ _ (Slot.t t) _ _ _ q119 q120
                           have q125 := fun (q117 : ¬Tropic.Cmp q6 q25 (Slot.t t) q14) => have q118 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q20 10 q14 11 rfl rfl) q117 :); have q122 := (Tropic.Lin.plus _ _ _ _
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) q118 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 19))) q121 :); have q123 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q20 _ _ _
                             (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 19 _ 11 rfl rfl) q14 _ (Tropic.spot_intro q6 q20 10 q14 11 rfl rfl) _ _ (Tropic.spot_intro q6 q20 8 (Slot.t t) 11 rfl rfl)
                             (@Tropic.Op.subRow q6 _ q14))) _ q122 :); (Tropic.Lin.finish q6 q20 true (Slot.t t) true (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.spot_intro q6 q20 8 (Slot.t t) 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 19)) (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8)))) (Tropic.Pack.plus
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 19))))) q123 0 (@Tropic.checked q6 q20 _ 11 rfl rfl)
                                                                          (@Iff.mp _ _ (@Tropic.Op.ltNot q6 q68 _) (@Slot.t_pos t)) :)
                           have q128 := fun (q126 : Tropic.Good q6 false false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q6 true true (Slot.t t)) (Tropic.Op.ltNot q6 q68 (Slot.t t)) (Slot.t_pos t) (Tropic.Step.of_zero q6
                             (Slot.t t) true q126)
                           have q129 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 8 (Slot.t t) 11 rfl rfl) _ _ (Tropic.spot_intro q6 q20 10 q14 11 rfl rfl) (Classical.byContradiction q125) q128 q27
                           have q130 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q20 _ q25 q14 _ (Tropic.spot_intro q6 q20 10 q14 11 rfl rfl) _ _ q51 (Tropic.Step.cost_lb q6 q14) (Tropic.Step.cmp_z _ _ _ _ q50) q27) _ q129
                           have q131 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q20 _ _ (@Tropic.Mag.ofUnit q6 q20 _ _ (@Tropic.Mag.ofOne q6 q20 _ (Tropic.spot_intro q6 q20 0 q8 11 rfl rfl))) _ (@Tropic.Mag.marked q6 q20 _ q14 _ q51
                             (@Tropic.Mag.rightMark q6 _ _ q14 q15))) _ q130
                           have q133 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q20 _ _ (@Tropic.Mag.ofOne q6 q20 _ (Tropic.spot_intro q6 q20 0 q8 11 rfl rfl))) _ (@Tropic.Mag.plus q6 q20 _ _ (@Tropic.Mag.marked q6 q20 _ q7 _
                             (@Tropic.spot_intro q6 q20 12 _ 11 rfl rfl) (@Tropic.Mag.leftMark q6 _ q7 _ q17)) _ (@Tropic.Mag.weak q6 q20 _ q25 q7 _ (Tropic.spot_intro q6 q20 11 q7 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 12 _ 11 rfl rfl)
                             (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q77) q27))
                           have q134 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 0 q8 11 rfl rfl) _ _ (Tropic.spot_intro q6 q20 11 q7 11 rfl rfl) q76 q12 _ q133 (@Tropic.checked q6 q20 _ 11 rfl rfl)
                           have q136 := fun (q1 : ¬Slot.Mod q4 t) => have q116 := (fun (q43 : Tropic.Cmp q6 q13 (Slot.t t) q8) => have q114 := (@And.intro (Scale.Mod q4 q18) (Scale.Mod q4 (Slot.t t)) (Classical.byContradiction q113) q43 :);
                             have q115 := (@And.intro (Scale.Mod q4 (Slot.a t)) _ (Classical.byContradiction q91) q114 :); (q1 q115 :) :); have q132 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 0 q8 11 rfl rfl) _ _
                             (Tropic.spot_intro q6 q20 8 (Slot.t t) 11 rfl rfl) q116 q12 _ q131 (@Tropic.checked q6 q20 _ 11 rfl rfl) :); have q135 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q42 q132) q134 :);
                             (Tropic.Mag.finish _ _ q135 :)
                           exact Classical.byContradiction q136)) (fun m => b.angle (f m) m p) (mul_nonneg b.amount_nonneg (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                                let q2 := z.toParams
                                                                                                                                let q3 := q2.toSettings
                                                                                                                                let q4 := q3.G
                                                                                                                                let q5 := HPrime.log p
                                                                                                                                let q6 := Slot.t s * q5
                                                                                                                                let q7 := Scale.res q4 q6
                                                                                                                                have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                                let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                                                                                                                                let q11 := Scale.v q4
                                                                                                                                let q12 := Tropic.Step.one q10
                                                                                                                                have q13 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                                                                                let q14 := Scale.v (Params.d q2)
                                                                                                                                have q15 := @Iff.mp _ (¬Tropic.Cmp q10 q14 q3.bar q12) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))
                                                                                                                                let q16 := Scale.v q3.r
                                                                                                                                have q17 := Tropic.Step.cmp_link q10 q16 q3.bar q12 (And.left q13) (Tropic.Step.cmp_z _ _ _ _ q15)
                                                                                                                                have q19 := Tropic.Op.ltNot q10 (Tropic.Step.zero q10) (Slot.t s)
                                                                                                                                have q21 := fun (q18 : Tropic.Good q10 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s)
                                                                                                                                  (¬Tropic.Good q10 true true (Slot.t s)) q19 (Slot.t_pos s) (Tropic.Step.of_zero q10 (Slot.t s) true q18)
                                                                                                                                let q23 := Tropic.Step.two q10
                                                                                                                                have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                                                let q25 := Tropic.Op.inv q10 2
                                                                                                                                have q26 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q10 q12 2) (Tropic.Op.oneRow q10)
                                                                                                                                let q27 := Scale.R.val q7
                                                                                                                                let q28 := q6 - q27
                                                                                                                                let q29 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
                                                                                                                                  (@Scale.R.val q4 0) q27
                                                                                                                                let q30 := Params.slotCap q2
                                                                                                                                let q31 := Params.floorWide q2
                                                                                                                                let q32 : (Tropic.Basis q10) := { base := 13, env := Tropic.fork q10 10 (Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q28) fun h => q12) (Tropic.fork q10 2 (fun h => q29) (Tropic.fork q10 3 (fun h => q27) fun h => Tropic.Op.sub q10 (Slot.t s) q30))) (Tropic.fork q10 7 (Tropic.fork q10 5 (fun h => q30) (Tropic.fork q10 6 (fun h => Slot.t s) fun h => q6)) (Tropic.fork q10 8 (fun h => q5) (Tropic.fork q10 9 (fun h => Tropic.Step.cost q10 q30) fun h => q31)))) (Tropic.fork q10 16
                                                                                                                                  (Tropic.fork q10 13 (Tropic.fork q10 11 (fun h => Tropic.Step.cost q10 q31) (Tropic.fork q10 12 (fun h => q14)
                                                                                                                                  fun h => Tropic.Step.cost q10 q14)) (Tropic.fork q10 14 (fun h => q3.bar) (Tropic.fork q10 15 (fun h =>
                                                                                                                                  Scale.v q3.h) fun h => Tropic.Step.cost q10 (Scale.v q3.h)))) (Tropic.fork q10 19 (Tropic.fork q10 17
                                                                                                                                  (fun h => q11) (Tropic.fork q10 18 (fun h => Tropic.Step.cost q10 q11) fun h => 1 / 2)) (Tropic.fork q10 20
                                                                                                                                  (fun h => q25) (Tropic.fork q10 21 (fun h => Tropic.Op.sub q10 (1 / 2) q5) fun h => Tropic.Step.zero q10)))) }
                                                                                                                                have q33 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q10 q32 19 (1 / 2) 13 rfl rfl) _ _
                                                                                                                                  (Tropic.spot_intro q10 q32 20 q25 13 rfl rfl) _ _ q26
                                                                                                                                have q34 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q10 q32 21 _ 13 rfl rfl) _ _
                                                                                                                                  (Tropic.spot_intro q10 q32 8 q5 13 rfl rfl) _ _ (Tropic.spot_intro q10 q32 19 (1 / 2) 13 rfl rfl)
                                                                                                                                  (Tropic.Op.subRow q10 (1 / 2) q5)
                                                                                                                                have q35 := Tropic.Lin.ofZero _ _ true q25 _ (Tropic.Lin.rzPlus _ _ _ q33 _ q34)
                                                                                                                                have q37 := Tropic.spot_intro q10 q32 21 (Tropic.Op.sub q10 (1 / 2) q5) 13 rfl rfl
                                                                                                                                have q38 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 (1 / 2) q5)) (Tropic.Op.leSub q10
                                                                                                                                  (1 / 2) q5) (And.left (HPrime.log_bounds p))
                                                                                                                                have q40 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q10 2)
                                                                                                                                have q42 := fun (q22 : ¬Tropic.Cmp q10 q23 q25 q5) => have q36 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                                                  (Tropic.spot_intro q10 q32 8 q5 13 rfl rfl) q22 :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                                                                  (Tropic.Pack.spot (Nat.pow 13 8))) q36 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 21)))
                                                                                                                                  (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q37 q38) :);
                                                                                                                                  (Tropic.Lin.finish q10 q32 true q25 true (Tropic.Pack.spot (Nat.pow 13 20))
                                                                                                                                     (@Tropic.spot_intro q10 _ 20 q25 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 19)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                                                     (Tropic.Pack.spot (Nat.pow 13 20)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                     (Nat.pow 13 21)) (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 19)))))
                                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                     (Nat.pow 13 21))))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q39) 0 (@Tropic.checked q10 q32 _ 13 rfl rfl)
                                                                                                                                     (Tropic.Op.scalePos _ _ _ _ q40) :)
                                                                                                                                have q45 := fun (q43 : Tropic.Good q10 false false q25) => Tropic.Op.scalePos _ _ _ _ q40
                                                                                                                                  (Tropic.Step.of_zero _ _ true q43)
                                                                                                                                have q46 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42) q45
                                                                                                                                have q47 := Tropic.Step.prod_nz q10 (Slot.t s) q5 q6 rfl q21 q46
                                                                                                                                have q48 := Tropic.spot_intro q10 q32 6 (Slot.t s) 13 rfl rfl
                                                                                                                                have q49 := Tropic.Mag.ofMul _ _ _ _ q48 _ _ (Tropic.spot_intro q10 q32 8 q5 13 rfl rfl) _ _
                                                                                                                                  (Tropic.spot_intro q10 q32 7 q6 13 rfl rfl) (@Eq.refl (Hy ℝ) q6) q47
                                                                                                                                let q50 := Scale.v q3.u
                                                                                                                                have q51 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10
                                                                                                                                  (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q11 q30) q31) q14) q16)
                                                                                                                                  (Scale.v q3.h)) q50) _ q49
                                                                                                                                have q52 := Tropic.Mag.rootMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10
                                                                                                                                  (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q11 q30) q31) q14) q16) (Scale.v q3.h)) q50)
                                                                                                                                have q53 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q52)
                                                                                                                                have q54 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q53)
                                                                                                                                have q55 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q54)
                                                                                                                                have q56 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q32 9 _ 13 rfl rfl) q55
                                                                                                                                have q57 := @Iff.mp _ (¬Tropic.Cmp q10 q50 q30 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _
                                                                                                                                  (@Params.gaps_slotCap q2)))
                                                                                                                                have q58 := Tropic.spot_intro q10 q32 9 (Tropic.Step.cost q10 q30) 13 rfl rfl
                                                                                                                                have q59 := Tropic.Mag.twoMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10
                                                                                                                                  (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q11 q30) q31) q14) q16) (Scale.v q3.h)) q50)
                                                                                                                                have q60 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q10 q32 5 q30 13 rfl rfl) _ _ q58
                                                                                                                                  (Tropic.Step.cost_lb q10 q30) (Tropic.Step.cmp_z _ _ _ _ q57) q59
                                                                                                                                have q63 := Tropic.spot_intro q10 q32 4 (Tropic.Op.sub q10 (Slot.t s) q30) 13 rfl rfl
                                                                                                                                have q64 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 (Slot.t s) q30)) (Tropic.Op.leSub q10
                                                                                                                                  (Slot.t s) q30) (@And.right _ _ (@And.right _ _ sl))
                                                                                                                                have q68 := fun (q61 : ¬Tropic.Cmp q10 q23 (Slot.t s) q30) =>
                                                                                                                                  have q62 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q32 5 q30 13 rfl rfl) q61 :);
                                                                                                                                  have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q62
                                                                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q63 q64) :);
                                                                                                                                  have q66 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q32 _ _ _ (@Tropic.Lin.radd q10 q32 _ _
                                                                                                                                  (@Tropic.spot_intro q10 q32 4 _ 13 rfl rfl) q30 _ (Tropic.spot_intro q10 q32 5 q30 13 rfl rfl) _ _ q48
                                                                                                                                  (@Tropic.Op.subRow q10 _ q30))) _ q65 :);
                                                                                                                                  (Tropic.Lin.finish q10 q32 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 13 6)) q48 (Tropic.Pack.plus
                                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 5)))
                                                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                     (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) q66 0
                                                                                                                                     (@Tropic.checked q10 q32 _ 13 rfl rfl) (@Iff.mp _ _ q19 (Slot.t_pos s)) :)
                                                                                                                                have q69 := Tropic.Mag.weak _ _ _ _ _ _ q48 _ _ (Tropic.spot_intro q10 q32 5 q30 13 rfl rfl)
                                                                                                                                  (Classical.byContradiction q68) q21 q59
                                                                                                                                have q70 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 q32 _ q50 q5 _
                                                                                                                                  (Tropic.spot_intro q10 q32 8 q5 13 rfl rfl) q12 _ (@Tropic.spot_intro q10 q32 1 q12 13 rfl rfl)
                                                                                                                                  (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) q46 (@Tropic.Mag.rightMark q10 _ _ q50 q52)) _ q69
                                                                                                                                have q71 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q51 _ q56) _ (Tropic.Mag.plus _ _ _ _ q60 _ q70)
                                                                                                                                have q73 := @Iff.mp _ (¬Tropic.Cmp q10 q30 q31 q12) (@Iff.refl _) (@And.right _ _ (@And.right _ _
                                                                                                                                  (@Params.gaps_slotCap q2)))
                                                                                                                                have q74 := @Iff.mp _ (¬Tropic.Cmp q10 q50 q31 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _
                                                                                                                                  (@Params.gaps_floorWide q2)))
                                                                                                                                have q75 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q10 q32 10 q31 13 rfl rfl) _ _
                                                                                                                                  (@Tropic.spot_intro q10 q32 11 _ 13 rfl rfl) (Tropic.Step.cost_lb q10 q31) (Tropic.Step.cmp_z _ _ _ _ q74) q59
                                                                                                                                have q76 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 q32 _ q31 _
                                                                                                                                  (@Tropic.spot_intro q10 q32 11 _ 13 rfl rfl) (@Tropic.Mag.rightMark q10 _ _ q31 q54)) _ q75
                                                                                                                                have q77 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q32 _ _ (@Tropic.Mag.ofOne q10 q32 _
                                                                                                                                  (Tropic.spot_intro q10 q32 1 q12 13 rfl rfl))) _ q76
                                                                                                                                have q78 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 1 q12 13 rfl rfl) _ _
                                                                                                                                  (Tropic.spot_intro q10 q32 10 q31 13 rfl rfl) q73 q17 _ q77 (@Tropic.checked q10 q32 _ 13 rfl rfl)
                                                                                                                                have q79 := @Iff.mp _ (¬Tropic.Cmp q10 q31 q14 q12) (@Iff.refl _) (@And.right _ _ (@And.right _ _
                                                                                                                                  (@Params.gaps_floorWide q2)))
                                                                                                                                have q80 := @Iff.mp _ (¬Tropic.Cmp q10 q50 q14 q12) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
                                                                                                                                have q81 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q10 q32 12 q14 13 rfl rfl) _ _
                                                                                                                                  (@Tropic.spot_intro q10 q32 13 _ 13 rfl rfl) (Tropic.Step.cost_lb q10 q14) (Tropic.Step.cmp_z _ _ _ _ q80) q59
                                                                                                                                have q82 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 q32 _ q14 _
                                                                                                                                  (@Tropic.spot_intro q10 q32 13 _ 13 rfl rfl) (@Tropic.Mag.rightMark q10 _ _ q14
                                                                                                                                  (Tropic.Mag.leftMark _ _ _ _ q53))) _ q81
                                                                                                                                have q83 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q32 _ _ (@Tropic.Mag.ofOne q10 q32 _
                                                                                                                                  (Tropic.spot_intro q10 q32 1 q12 13 rfl rfl))) _ q82
                                                                                                                                have q84 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 1 q12 13 rfl rfl) _ _
                                                                                                                                  (Tropic.spot_intro q10 q32 12 q14 13 rfl rfl) q79 q17 _ q83 (@Tropic.checked q10 q32 _ 13 rfl rfl)
                                                                                                                                have q87 := @Iff.mp _ (¬Tropic.Cmp q10 q16 (Scale.v q3.h) q12) (@Iff.refl _) (@And.left _ _
                                                                                                                                  (@And.right _ _ q13))
                                                                                                                                have q88 := Tropic.Mag.weak _ _ _ q23 _ _ (@Tropic.spot_intro q10 q32 15 _ 13 rfl rfl) _ _
                                                                                                                                  (@Tropic.spot_intro q10 q32 16 _ 13 rfl rfl) (@Tropic.Step.cost_lb q10 _) (Tropic.Step.cmp_z _ _ _ _ q87) q59
                                                                                                                                have q89 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 q32 _ _ _
                                                                                                                                  (@Tropic.spot_intro q10 q32 16 _ 13 rfl rfl) (@Tropic.Mag.rightMark q10 _ _ _
                                                                                                                                  (Tropic.Mag.leftMark _ _ _ _ q52))) _ q88
                                                                                                                                have q90 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q32 _ _ (@Tropic.Mag.ofOne q10 q32 _
                                                                                                                                  (Tropic.spot_intro q10 q32 1 q12 13 rfl rfl))) _ q89
                                                                                                                                have q91 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 1 q12 13 rfl rfl) _ _
                                                                                                                                  (@Tropic.spot_intro q10 q32 15 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                                                                                                  (@And.right _ _ q13))) q17 _ q90 (@Tropic.checked q10 q32 _ 13 rfl rfl)
                                                                                                                                have q92 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q3.h) q11 q12) (@Iff.refl _) (@And.right _ _
                                                                                                                                  (@And.right _ _ q13))
                                                                                                                                have q93 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q10 q32 17 q11 13 rfl rfl) _ _
                                                                                                                                  (@Tropic.spot_intro q10 q32 18 _ 13 rfl rfl) (Tropic.Step.cost_lb q10 q11) (Tropic.Step.cmp_z _ _ _ _ q92) q59
                                                                                                                                have q94 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 q32 _ q11 _
                                                                                                                                  (@Tropic.spot_intro q10 q32 18 _ 13 rfl rfl) (@Tropic.Mag.leftMark q10 _ q11 q30
                                                                                                                                  (Tropic.Mag.leftMark _ _ _ _ q54))) _ q93
                                                                                                                                have q95 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q32 _ _ (@Tropic.Mag.ofOne q10 q32 _
                                                                                                                                  (Tropic.spot_intro q10 q32 1 q12 13 rfl rfl))) _ q94
                                                                                                                                have q96 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 1 q12 13 rfl rfl) _ _
                                                                                                                                  (Tropic.spot_intro q10 q32 17 q11 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                                                                                                  (@And.right _ _ q13))) q17 _ q95 (@Tropic.checked q10 q32 _ 13 rfl rfl)
                                                                                                                                have q98 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 1 q12 13 rfl rfl) _ _
                                                                                                                                  (Tropic.spot_intro q10 q32 5 q30 13 rfl rfl) q57 q17 _ (@Tropic.Mag.plus q10 q32 _ _
                                                                                                                                  (@Tropic.Mag.ofUnit q10 q32 _ _ (@Tropic.Mag.ofOne q10 q32 _ (Tropic.spot_intro q10 q32 1 q12 13 rfl rfl))) _
                                                                                                                                  (@Tropic.Mag.plus q10 q32 _ _ q56 _ q60)) (@Tropic.checked q10 q32 _ 13 rfl rfl)
                                                                                                                                have q100 := fun (q8 : ¬Tropic.Cmp q10 q11 q6 q12) => have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                                                  (@Tropic.spot_intro q10 _ 1 q12 13 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 7 q6 13 rfl rfl) q8 q17 _ q71
                                                                                                                                  (@Tropic.checked q10 q32 _ 13 rfl rfl) :); have q85 := (Tropic.Mag.joinOut _ _ _ _
                                                                                                                                  (Tropic.Mag.joinOut _ _ _ _ q72 q78) q84 :); have q86 := (Tropic.Mag.joinOut _ _ _ _ q85
                                                                                                                                  (@Tropic.Mag.forceOut q10 q32 _ q14 q12 _ (Tropic.spot_intro q10 q32 1 q12 13 rfl rfl) _ _
                                                                                                                                  (@Tropic.spot_intro q10 q32 14 _ 13 rfl rfl) q15 q17 _ (@Tropic.Mag.weak q10 q32 _ q16 _ _
                                                                                                                                  (@Tropic.spot_intro q10 q32 14 _ 13 rfl rfl) q12 _ (Tropic.spot_intro q10 q32 1 q12 13 rfl rfl) (And.left q13)
                                                                                                                                  (Tropic.Step.cmp_z _ _ _ _ q15) (@Tropic.Mag.rightMark q10 _ _ q16 q53))
                                                                                                                                  (@Tropic.checked q10 q32 _ 13 rfl rfl)) :); have q97 := (Tropic.Mag.joinOut _ _ _ _
                                                                                                                                  (Tropic.Mag.joinOut _ _ _ _ q86 q91) q96 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q97 q98) :)
                                                                                                                                have q101 := Tropic.Op.impApp _ _ (@Scale.res_approx q4 q6) (Classical.byContradiction q100)
                                                                                                                                have q102 := @Iff.mp _ (¬Tropic.Cmp q10 q11 q12 q28) (@Iff.refl _) q101
                                                                                                                                have q107 := fun (q105 : ¬Tropic.Good q10 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s)
                                                                                                                                  (¬Tropic.Good q10 true true (Slot.t s)) q19 (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q105)
                                                                                                                                have q111 := fun (q109 : ¬Tropic.Good q10 true false q25) => Tropic.Op.scalePos _ _ _ _ q40
                                                                                                                                  (Tropic.Step.sign_cover _ _ q109)
                                                                                                                                have q112 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q10 q32 20 q25 13 rfl rfl)
                                                                                                                                  (Classical.byContradiction q111)
                                                                                                                                have q113 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 20)) q112 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                  (Nat.pow 13 21))) (@Tropic.Lin.ofGood q10 q32 _ q5 _ _ _ q37 q38)
                                                                                                                                have q114 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q32 _ q5 _
                                                                                                                                  (Tropic.Lin.rzPlus _ _ _ q33 _ q34)) _ q113
                                                                                                                                have q116 := fun (q108 : ¬Tropic.Good q10 true false q5) => Tropic.Lin.finish q10 q32 true q5 false
                                                                                                                                  (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.spot_intro q10 q32 8 q5 13 rfl rfl) (Tropic.Pack.plus
                                                                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 19)) 1) (Tropic.Pack.swap
                                                                                                                                  (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 20)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                  (Tropic.Pack.spot (Nat.pow 13 21)) (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                  (Nat.pow 13 19))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 20)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                  (Nat.pow 13 21))))) q114 0 (@Tropic.checked q10 q32 _ 13 rfl rfl) q108
                                                                                                                                have q117 := Tropic.Step.prod_sign q10 (Slot.t s) q5 q6 rfl false false (Classical.byContradiction q107)
                                                                                                                                  (Classical.byContradiction q116)
                                                                                                                                have q118 := fun (q104 : Tropic.Promo q10 false q27 q6) => Tropic.Step.promo_sign _ _ _ _ q104 q117
                                                                                                                                have q119 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q32 7 q6 13 rfl rfl) q118
                                                                                                                                have q142 := Tropic.Lin.ofZero _ _ false q29 _ (@Tropic.Lin.rzNeg q10 q32 _ (@Tropic.Lin.radd q10 q32 q29 _
                                                                                                                                  (Tropic.spot_intro q10 q32 2 q29 13 rfl rfl) q27 _ (Tropic.spot_intro q10 q32 3 q27 13 rfl rfl) _ _
                                                                                                                                  (@Tropic.spot_intro q10 q32 22 _ 13 rfl rfl) (@Tropic.Op.subRow q10 _ q27)))
                                                                                                                                have q143 := Tropic.spot_intro q10 q32 22 (Tropic.Step.zero q10) 13 rfl rfl
                                                                                                                                have q144 := Tropic.Lin.ofGood _ _ false q29 true _ _ q143 rfl
                                                                                                                                have q152 := Tropic.checked q10 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1))
                                                                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                  (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                  (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus
                                                                                                                                  (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
                                                                                                                                have q154 := fun (q1 : ¬0 ≤ q7) => have q124 := (fun (q123 : Tropic.Good q10 true false q27) => q1 (@Iff.mpr _ _
                                                                                                                                  (@RTrop.le q4 _ q7) q123) :); have q126 := (fun (q103 : ¬Tropic.Promo q10 true q27 q28) =>
                                                                                                                                  have q120 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q32 0 q28 13 rfl rfl) q103 :);
                                                                                                                                  have q121 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 7)) q119 (Tropic.Pack.swap
                                                                                                                                  (Tropic.Pack.spot (Nat.pow 13 0))) q120 :); have q122 := (Tropic.Lin.plus _ _ _ _ _
                                                                                                                                  (@Tropic.Lin.ofZero q10 q32 _ q27 _ (@Tropic.Lin.radd q10 q32 q28 _
                                                                                                                                  (@Tropic.spot_intro q10 q32 0 q28 13 rfl rfl) q27 _ (Tropic.spot_intro q10 q32 3 q27 13 rfl rfl) q6 _
                                                                                                                                  (Tropic.spot_intro q10 q32 7 q6 13 rfl rfl) (@Tropic.Op.subRow q10 q6 q27))) _ q121 :);
                                                                                                                                  (Tropic.Lin.finish q10 q32 true q27 false (Tropic.Pack.spot (Nat.pow 13 3))
                                                                                                                                  (Tropic.spot_intro q10 q32 3 q27 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                  (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                  (Nat.pow 13 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                  (Nat.pow 13 0))))) q122 0 (@Tropic.checked q10 q32 _ 13 rfl rfl) q124 :) :);
                                                                                                                                  have q127 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q126) :); have q130 := (fun
                                                                                                                                  (q128 : Tropic.Good q10 false false q27) => have q129 := (@Iff.mpr _ (Tropic.Good q10 true false q27)
                                                                                                                                  (@RTrop.le q4 0 q7) (Tropic.Step.of_zero q10 q27 false q128) :); (q1 q129 :) :); have q135 := (fun (q132 : @Eq
                                                                                                                                  (NSA.Obj.El (fixed ℝ)) (@Scale.R.val q4 0) q27) => have q133 := (Tropic.Step.of_zero q10 q27 false
                                                                                                                                  (@Iff.mp _ _ (@Tropic.Op.eqZero q10 q27) q132) :); have q134 := (@Iff.mpr _ (Tropic.Good q10 true false q27)
                                                                                                                                  (@RTrop.le q4 0 q7) q133 :); (q1 q134 :) :); have q136 := (Tropic.Op.impApp _ _ (@Scale.R.gap q4 0 q7)
                                                                                                                                  (Iff.mpr (@Iff.refl _) q135) :); have q138 := (fun (q131 : ¬Tropic.Cmp q10 q11 q12 q29) => @Iff.mp _
                                                                                                                                  (¬¬Grow q11 1 q29) (@Iff.refl _) q136 (@Iff.mpr _ _ (@Iff.refl _) q131) :);
                                                                                                                                  have q139 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q32 1 q12 13 rfl rfl) _ _
                                                                                                                                  (Tropic.spot_intro q10 q32 2 q29 13 rfl rfl) (Classical.byContradiction q138) q17
                                                                                                                                  (Tropic.Mag.rootMark q10 q11) :); have q140 := (Tropic.Mag.weak _ _ _ q23 _ _
                                                                                                                                  (Tropic.spot_intro q10 q32 3 q27 13 rfl rfl) _ _ (Tropic.spot_intro q10 q32 0 q28 13 rfl rfl) q127 q130
                                                                                                                                  (Tropic.Mag.twoMark q10 q11) :); have q147 := (Tropic.Step.cmp_link _ _ _ _
                                                                                                                                  (Classical.byContradiction q138) q17 :); have q149 := (fun (q141 : ¬Tropic.Cmp q10 q23 q29 q27) =>
                                                                                                                                  have q145 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q32 3 q27 13 rfl rfl) q141 :);
                                                                                                                                  have q146 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 22))) q144
                                                                                                                                  (Tropic.Pack.spot (Nat.pow 13 3)) q145 :); (Tropic.Lin.finish q10 q32 false q29 true (Tropic.Pack.spot
                                                                                                                                  (Nat.pow 13 2)) (Tropic.spot_intro q10 q32 2 q29 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3)))
                                                                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 22))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                  (Nat.pow 13 22))) (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Lin.plus _ _ _ _ _ q142 _ q146) 0
                                                                                                                                  (@Tropic.checked q10 q32 _ 13 rfl rfl) q147 :) :); have q150 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                                                  (Tropic.spot_intro q10 q32 2 q29 13 rfl rfl) _ _ (Tropic.spot_intro q10 q32 3 q27 13 rfl rfl)
                                                                                                                                  (Classical.byContradiction q149) q147 (Tropic.Mag.twoMark q10 q11) :);
                                                                                                                                  have q151 := (Tropic.Mag.plus _ _ _ _ q139 _ (Tropic.Mag.plus _ _ _ _ q140 _ q150) :);
                                                                                                                                  have q153 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 0 q28 13 rfl rfl) _ _
                                                                                                                                  (Tropic.spot_intro q10 q32 1 q12 13 rfl rfl) q102 (Tropic.Step.cmp_link _ q23 _ _ q127 q130) _ q151 q152 :);
                                                                                                                                  (Tropic.Mag.finish _ _ q153 :)
                                                                                                                                exact Classical.byContradiction q154)))
    ?_ ?_
  · intro m l r i j
    have il := j.left.then_sub i
    have ir := j.right.then_sub i
    have g : (f m).SplitCell (f l) (f r) := by
      unfold Slot.SplitCell
      rw [wt,wt,wt,(ends i).1,(ends i).2,(ends il).1,(ends il).2,(ends ir).1,(ends ir).2,
        j.1,j.2.1,j.2.2.1]
      simp
    exact b.split_spread (pair i).low hp z.valid_canon g
      (z.res_lo_ker (pair i) g.left.le j.left.le (pair il))
      (z.res_lo_ker (pair i) g.right.le j.right.le (pair ir))
  intro m i
  have v := b.low_slope (pair i)
  rwa [wt,Scale.res_mul (by (set_option backward.isDefEq.respectTransparency false in
                             let q2 := z.toParams
                             let q3 := q2.toSettings
                             let q4 := q3.G
                             have q5 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                             have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                             let q8 := Tropic.Step.one q7
                             have q9 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v (Params.d q2)) q3.bar q8) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))
                             have q10 := Tropic.Step.cmp_link q7 (Scale.v q3.r) q3.bar q8 (And.left q5) (Tropic.Step.cmp_z _ _ _ _ q9)
                             let q11 := Params.slotCap q2
                             let q12 := Params.floorWide q2
                             let q13 := Scale.v q3.u
                             have q14 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q4) q11) q12) (Scale.v (Params.d q2)))
                               (Scale.v q3.r)) (Scale.v q3.h)) q13)
                             have q15 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
                             have q16 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15)
                             have q17 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q16)
                             have q18 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => Slot.t s * HPrime.log p) (Tropic.fork q7 2 (fun h => Slot.t s)
                                                                   fun h => HPrime.log p)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q11) fun h => q11) (Tropic.fork q7 6 (fun h => q12) fun h =>
                                                                   Tropic.Step.cost q7 q12))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2)))
                               (Tropic.fork q7 10 (fun h => q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q7 14 (fun h =>
                               Tropic.Step.cost q7 (Scale.v q4)) fun h => Tropic.Op.sub q7 (Slot.t s) q11))) }) 4 (Tropic.Step.cost q7 q11) 13 rfl rfl
                             have q19 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => Slot.t s * HPrime.log p) (Tropic.fork q7 2 (fun h => Slot.t s)
                                                                   fun h => HPrime.log p)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q11) fun h => q11) (Tropic.fork q7 6 (fun h => q12) fun h =>
                                                                   Tropic.Step.cost q7 q12))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2)))
                               (Tropic.fork q7 10 (fun h => q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q7 14 (fun h =>
                               Tropic.Step.cost q7 (Scale.v q4)) fun h => Tropic.Op.sub q7 (Slot.t s) q11))) }) 2 (Slot.t s) 13 rfl rfl
                             have q20 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => Slot.t s * HPrime.log p) (Tropic.fork q7 2 (fun h => Slot.t s)
                                                                   fun h => HPrime.log p)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q11) fun h => q11) (Tropic.fork q7 6 (fun h => q12) fun h =>
                                                                   Tropic.Step.cost q7 q12))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2)))
                               (Tropic.fork q7 10 (fun h => q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q7 14 (fun h =>
                               Tropic.Step.cost q7 (Scale.v q4)) fun h => Tropic.Op.sub q7 (Slot.t s) q11))) }) 3 (HPrime.log p) 13 rfl rfl
                             have q21 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => Slot.t s * HPrime.log p) (Tropic.fork q7 2 (fun h => Slot.t s)
                                                                   fun h => HPrime.log p)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q11) fun h => q11) (Tropic.fork q7 6 (fun h => q12) fun h =>
                                                                   Tropic.Step.cost q7 q12))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2)))
                               (Tropic.fork q7 10 (fun h => q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q7 14 (fun h =>
                               Tropic.Step.cost q7 (Scale.v q4)) fun h => Tropic.Op.sub q7 (Slot.t s) q11))) }) 1 (Slot.t s * HPrime.log p) 13 rfl rfl
                             have q22 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Slot.t s * HPrime.log p)
                             have q27 := @Iff.mp _ (¬Tropic.Cmp q7 q13 q11 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                             let q28 := Tropic.Step.two q7
                             have q29 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => Slot.t s * HPrime.log p) (Tropic.fork q7 2 (fun h => Slot.t s)
                                                                   fun h => HPrime.log p)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q11) fun h => q11) (Tropic.fork q7 6 (fun h => q12) fun h =>
                                                                   Tropic.Step.cost q7 q12))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2)))
                               (Tropic.fork q7 10 (fun h => q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q7 14 (fun h =>
                               Tropic.Step.cost q7 (Scale.v q4)) fun h => Tropic.Op.sub q7 (Slot.t s) q11))) }) 5 q11 13 rfl rfl
                             have q30 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q4) q11) q12) (Scale.v (Params.d q2)))
                               (Scale.v q3.r)) (Scale.v q3.h)) q13)
                             have q31 := Tropic.Mag.weak _ _ _ q28 _ _ q29 _ _ q18 (Tropic.Step.cost_lb q7 q11) (Tropic.Step.cmp_z _ _ _ _ q27) q30
                             have q38 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => Slot.t s * HPrime.log p) (Tropic.fork q7 2 (fun h => Slot.t s)
                                                                   fun h => HPrime.log p)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q11) fun h => q11) (Tropic.fork q7 6 (fun h => q12) fun h =>
                                                                   Tropic.Step.cost q7 q12))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2)))
                               (Tropic.fork q7 10 (fun h => q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q7 14 (fun h =>
                               Tropic.Step.cost q7 (Scale.v q4)) fun h => Tropic.Op.sub q7 (Slot.t s) q11))) }) 15 (Tropic.Op.sub q7 (Slot.t s) q11) 13 rfl rfl
                             have q39 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (Slot.t s) q11)) (Tropic.Op.leSub q7 (Slot.t s) q11) (@And.right _ _ (@And.right _ _ sl))
                             have q43 := fun (q37 : ¬Tropic.Promo q7 true (Slot.t s) q11) => have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (@Tropic.Lin.ofNotPromo q7 _ _ _ q11 _ q29 q37)
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))) (Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q38 q39) :); have q41 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 _ _ _ _ (@Tropic.Lin.radd q7 _ _ _
                               (@Tropic.spot_intro q7 _ 15 _ 13 rfl rfl) q11 _ q29 _ _ q19 (@Tropic.Op.subRow q7 _ q11))) _ q40 :);
                               (Tropic.Lin.finish q7 ({ base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => Slot.t s * HPrime.log p) (Tropic.fork q7 2 (fun h => Slot.t s) fun h =>
                                                          HPrime.log p)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q11) fun h => q11) (Tropic.fork q7 6 (fun h => q12) fun h => Tropic.Step.cost q7 q12)))
                                                          (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2))) (Tropic.fork q7 10 (fun h => q3.bar)
                                  fun h => Scale.v q3.h)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q7 14 (fun h => Tropic.Step.cost q7 (Scale.v q4)) fun h =>
                                  Tropic.Op.sub q7 (Slot.t s) q11))) }) true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 13 2)) q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 15)) (Tropic.Pack.spot
                                  (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))))) q41 0
                                  (@Tropic.checked q7 _ _ 13 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 _ _) (@Slot.t_pos s)) :)
                             have q44 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q43)
                             have q46 := Tropic.Op.ltNot q7 (Tropic.Step.zero q7) (Slot.t s)
                             have q48 := fun (q45 : Tropic.Good q7 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) q46 (Slot.t_pos s) (Tropic.Step.of_zero q7 (Slot.t s) true q45)
                             have q49 := Tropic.Mag.weak _ _ _ q28 _ _ q19 _ _ q29 q44 q48 q30
                             have q51 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => Slot.t s * HPrime.log p) (Tropic.fork q7 2 (fun h => Slot.t s)
                                                                   fun h => HPrime.log p)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q11) fun h => q11) (Tropic.fork q7 6 (fun h => q12) fun h =>
                                                                   Tropic.Step.cost q7 q12))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2)))
                               (Tropic.fork q7 10 (fun h => q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q7 14 (fun h =>
                               Tropic.Step.cost q7 (Scale.v q4)) fun h => Tropic.Op.sub q7 (Slot.t s) q11))) }) 0 q8 13 rfl rfl
                             have q52 := Tropic.checked q7 ({ base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => Slot.t s * HPrime.log p) (Tropic.fork q7 2 (fun h => Slot.t s)
                                                                fun h => HPrime.log p)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q11) fun h => q11) (Tropic.fork q7 6 (fun h => q12) fun h =>
                                                                Tropic.Step.cost q7 q12))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2)))
                               (Tropic.fork q7 10 (fun h => q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q7 14 (fun h =>
                               Tropic.Step.cost q7 (Scale.v q4)) fun h => Tropic.Op.sub q7 (Slot.t s) q11))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 13 2)))))))) 13 rfl rfl
                             have q54 := @Iff.mp _ (¬Tropic.Cmp q7 q11 q12 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                             have q55 := @Iff.mp _ (¬Tropic.Cmp q7 q13 q12 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                             have q56 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => Slot.t s * HPrime.log p) (Tropic.fork q7 2 (fun h => Slot.t s)
                                                                   fun h => HPrime.log p)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q11) fun h => q11) (Tropic.fork q7 6 (fun h => q12) fun h =>
                                                                   Tropic.Step.cost q7 q12))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2)))
                               (Tropic.fork q7 10 (fun h => q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q7 14 (fun h =>
                               Tropic.Step.cost q7 (Scale.v q4)) fun h => Tropic.Op.sub q7 (Slot.t s) q11))) }) 6 q12 13 rfl rfl
                             have q57 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => Slot.t s * HPrime.log p) (Tropic.fork q7 2 (fun h => Slot.t s)
                                                                   fun h => HPrime.log p)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q11) fun h => q11) (Tropic.fork q7 6 (fun h => q12) fun h =>
                                                                   Tropic.Step.cost q7 q12))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2)))
                               (Tropic.fork q7 10 (fun h => q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q7 14 (fun h =>
                               Tropic.Step.cost q7 (Scale.v q4)) fun h => Tropic.Op.sub q7 (Slot.t s) q11))) }) 7 (Tropic.Step.cost q7 q12) 13 rfl rfl
                             have q58 := Tropic.Mag.weak _ _ _ q28 _ _ q56 _ _ q57 (Tropic.Step.cost_lb q7 q12) (Tropic.Step.cmp_z _ _ _ _ q55) q30
                             have q59 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ q12 _ (@Tropic.spot_intro q7 _ 7 _ 13 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q12 q16)) _ q58
                             have q60 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q51)) _ q59
                             have q61 := Tropic.Mag.forceOut _ _ _ _ _ _ q51 _ _ (@Tropic.spot_intro q7 _ 6 q12 13 rfl rfl) q54 q10 _ q60 (@Tropic.checked q7 _ _ 13 rfl rfl)
                             have q62 := @Iff.mp _ (¬Tropic.Cmp q7 q12 (Scale.v (Params.d q2)) q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                             have q63 := @Iff.mp _ (¬Tropic.Cmp q7 q13 (Scale.v (Params.d q2)) q8) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
                             have q64 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => Slot.t s * HPrime.log p) (Tropic.fork q7 2 (fun h => Slot.t s)
                                                                   fun h => HPrime.log p)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q11) fun h => q11) (Tropic.fork q7 6 (fun h => q12) fun h =>
                                                                   Tropic.Step.cost q7 q12))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2)))
                               (Tropic.fork q7 10 (fun h => q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q7 14 (fun h =>
                               Tropic.Step.cost q7 (Scale.v q4)) fun h => Tropic.Op.sub q7 (Slot.t s) q11))) }) 8 (Scale.v (Params.d q2)) 13 rfl rfl
                             have q65 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => Slot.t s * HPrime.log p) (Tropic.fork q7 2 (fun h => Slot.t s)
                                                                   fun h => HPrime.log p)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q11) fun h => q11) (Tropic.fork q7 6 (fun h => q12) fun h =>
                                                                   Tropic.Step.cost q7 q12))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2)))
                               (Tropic.fork q7 10 (fun h => q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q7 14 (fun h =>
                               Tropic.Step.cost q7 (Scale.v q4)) fun h => Tropic.Op.sub q7 (Slot.t s) q11))) }) 9 (Tropic.Step.cost q7 (Scale.v (Params.d q2))) 13 rfl rfl
                             have q66 := Tropic.Mag.weak _ _ _ q28 _ _ q64 _ _ q65 (Tropic.Step.cost_lb q7 (Scale.v (Params.d q2))) (Tropic.Step.cmp_z _ _ _ _ q63) q30
                             have q67 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ _ _ (@Tropic.spot_intro q7 _ 9 _ 13 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15))) _ q66
                             have q68 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q51)) _ q67
                             have q69 := Tropic.Mag.forceOut _ _ _ _ _ _ q51 _ _ (@Tropic.spot_intro q7 _ 8 _ 13 rfl rfl) q62 q10 _ q68 (@Tropic.checked q7 _ _ 13 rfl rfl)
                             have q72 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.r) (Scale.v q3.h) q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q5))
                             have q73 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => Slot.t s * HPrime.log p) (Tropic.fork q7 2 (fun h => Slot.t s)
                                                                   fun h => HPrime.log p)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q11) fun h => q11) (Tropic.fork q7 6 (fun h => q12) fun h =>
                                                                   Tropic.Step.cost q7 q12))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2)))
                               (Tropic.fork q7 10 (fun h => q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q7 14 (fun h =>
                               Tropic.Step.cost q7 (Scale.v q4)) fun h => Tropic.Op.sub q7 (Slot.t s) q11))) }) 11 (Scale.v q3.h) 13 rfl rfl
                             have q74 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => Slot.t s * HPrime.log p) (Tropic.fork q7 2 (fun h => Slot.t s)
                                                                   fun h => HPrime.log p)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q11) fun h => q11) (Tropic.fork q7 6 (fun h => q12) fun h =>
                                                                   Tropic.Step.cost q7 q12))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2)))
                               (Tropic.fork q7 10 (fun h => q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q7 14 (fun h =>
                               Tropic.Step.cost q7 (Scale.v q4)) fun h => Tropic.Op.sub q7 (Slot.t s) q11))) }) 12 (Tropic.Step.cost q7 (Scale.v q3.h)) 13 rfl rfl
                             have q75 := Tropic.Mag.weak _ _ _ q28 _ _ q73 _ _ q74 (Tropic.Step.cost_lb q7 (Scale.v q3.h)) (Tropic.Step.cmp_z _ _ _ _ q72) q30
                             have q76 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ _ _ (@Tropic.spot_intro q7 _ 12 _ 13 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14))) _ q75
                             have q77 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q51)) _ q76
                             have q78 := Tropic.Mag.forceOut _ _ _ _ _ _ q51 _ _ (@Tropic.spot_intro q7 _ 11 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q5))) q10 _ q77 (@Tropic.checked q7 _ _ 13 rfl rfl)
                             have q79 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.h) (Scale.v q4) q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q5))
                             have q80 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => Slot.t s * HPrime.log p) (Tropic.fork q7 2 (fun h => Slot.t s)
                                                                   fun h => HPrime.log p)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q11) fun h => q11) (Tropic.fork q7 6 (fun h => q12) fun h =>
                                                                   Tropic.Step.cost q7 q12))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2)))
                               (Tropic.fork q7 10 (fun h => q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q7 14 (fun h =>
                               Tropic.Step.cost q7 (Scale.v q4)) fun h => Tropic.Op.sub q7 (Slot.t s) q11))) }) 13 (Scale.v q4) 13 rfl rfl
                             have q81 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => Slot.t s * HPrime.log p) (Tropic.fork q7 2 (fun h => Slot.t s)
                                                                   fun h => HPrime.log p)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q11) fun h => q11) (Tropic.fork q7 6 (fun h => q12) fun h =>
                                                                   Tropic.Step.cost q7 q12))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2)))
                               (Tropic.fork q7 10 (fun h => q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q7 14 (fun h =>
                               Tropic.Step.cost q7 (Scale.v q4)) fun h => Tropic.Op.sub q7 (Slot.t s) q11))) }) 14 (Tropic.Step.cost q7 (Scale.v q4)) 13 rfl rfl
                             have q82 := Tropic.Mag.weak _ _ _ q28 _ _ q80 _ _ q81 (Tropic.Step.cost_lb q7 (Scale.v q4)) (Tropic.Step.cmp_z _ _ _ _ q79) q30
                             have q83 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ _ _ (@Tropic.spot_intro q7 _ 14 _ 13 rfl rfl) (@Tropic.Mag.leftMark q7 _ _ q11 (Tropic.Mag.leftMark _ _ _ _ q16))) _ q82
                             have q84 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q51)) _ q83
                             have q85 := Tropic.Mag.forceOut _ _ _ _ _ _ q51 _ _ (@Tropic.spot_intro q7 _ 13 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q5))) q10 _ q84 (@Tropic.checked q7 _ _ 13 rfl rfl)
                             have q87 := Tropic.Mag.forceOut _ _ _ _ _ _ q51 _ _ q29 q27 q10 _ (@Tropic.Mag.plus q7 _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q51)) _ (@Tropic.Mag.plus q7 _ _ _
                               (Tropic.Mag.marked _ _ _ _ _ q18 q17) _ q31)) (@Tropic.checked q7 _ _ 13 rfl rfl)
                             have q89 := fun (q1 : ¬Scale.Mod q4 (Slot.t s * HPrime.log p)) => have q23 := (Tropic.Step.cmp_z q7 (Scale.v q4) (Slot.t s * HPrime.log p) q8 q1 :);
                               have q24 := (Tropic.Mag.ofMul _ _ _ _ q19 _ _ q20 _ _ q21 q22 q23 :); have q25 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7
                               (Tropic.Mag.join q7 (Scale.v q4) q11) q12) (Scale.v (Params.d q2))) (Scale.v q3.r)) (Scale.v q3.h)) q13) _ q24 :); have q26 := (Tropic.Mag.plus _ _ _ _ q25 _ (Tropic.Mag.marked _ _ _ _ _ q18 q17) :);
                               have q35 := (fun (q32 : Tropic.Good q7 false false (HPrime.log p)) => have q33 := (Tropic.Step.prod_right q7 (Slot.t s) (HPrime.log p) (Slot.t s * HPrime.log p) rfl q32 :); (Tropic.Step.cmp_z q7 (Scale.v q4)
                               (Slot.t s * HPrime.log p) q8 q1 q33 :) :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _ q20 _ _ (@Tropic.spot_intro q7 _ 0 q8 13 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) q35
                               (@Tropic.Mag.rightMark q7 _ _ q13 q14) :); have q50 := (Tropic.Mag.plus _ _ _ _ q31 _ (Tropic.Mag.plus _ _ _ _ q36 _ q49) :); have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ q51 _ _ q21 q1 q10 _
                               (Tropic.Mag.plus _ _ _ _ q26 _ q50) q52 :); have q70 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q53 q61) q69 :); have q71 := (Tropic.Mag.joinOut _ _ _ _ q70
                               (@Tropic.Mag.forceOut q7 _ _ _ q8 _ q51 _ _ (@Tropic.spot_intro q7 _ 10 _ 13 rfl rfl) q9 q10 _ (@Tropic.Mag.weak q7 _ _ _ _ _ (@Tropic.spot_intro q7 _ 10 _ 13 rfl rfl) q8 _ q51 (And.left q5)
                               (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.rightMark q7 _ _ _ q15)) (@Tropic.checked q7 _ _ 13 rfl rfl)) :); have q86 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q71 q78) q85 :);
                               (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q86 q87) :)
                             exact Classical.byContradiction q89)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                        let q2 := z.toParams
                                                                        let q3 := q2.toSettings
                                                                        let q4 := q3.G
                                                                        have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                        let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                        let q7 := HB.b (Slot.I m)
                                                                        have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                        let q9 := Tropic.Op.sub q6 q7 (2 * Slot.a m)
                                                                        let q10 := Tropic.Step.one q6
                                                                        let q11 := HB.ell (Slot.I m)
                                                                        let q12 := HB.a (Slot.I t)
                                                                        let q13 := (Slot.a t)⁻¹
                                                                        let q14 := Params.slotCap q2
                                                                        let q15 := Params.floorWide q2
                                                                        let q16 := Scale.v (Params.d q2)
                                                                        let q17 := Scale.v q4
                                                                        let q18 : (Tropic.Basis q6) := { base := 29, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 q7 (HB.a
                                                                                                           (Slot.I m))) (Tropic.fork q6 1 (fun h => HB.a (Slot.I m)) fun h => q7)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => 2 * Slot.a m)
                                                                                                           fun h => q9) (Tropic.fork q6 5 (fun h => q10) fun h => Slot.mu m / Slot.b m))) (Tropic.fork q6 10 (Tropic.fork q6 8 (Tropic.fork q6 7
                                                                                                           (fun h => Slot.t m) fun h => q11) (Tropic.fork q6 9 (fun h => Slot.t m * Slot.ell m) fun h => Tropic.Op.inv q6 q7))
                                                                                                           (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => q12) fun h => q13) (Tropic.fork q6 13 (fun h => Tropic.Step.cost q6 q14) fun h =>
                                                                                                           q14)))) (Tropic.fork q6 21 (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => q15) (Tropic.fork q6 16 (fun h => Tropic.Step.cost q6 q15)
                                                                          fun h => q16)) (Tropic.fork q6 19 (Tropic.fork q6 18 (fun h => Tropic.Step.cost q6 q16) fun h => q3.bar) (Tropic.fork q6 20 (fun h => Scale.v q3.h) fun h =>
                                                                          Tropic.Step.cost q6 (Scale.v q3.h)))) (Tropic.fork q6 25 (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q17) fun h => Tropic.Step.cost q6 q17) (Tropic.fork q6 24
                                                                          (fun h => Tropic.Op.sub q6 (Slot.t t) q14) fun h => Slot.t t)) (Tropic.fork q6 27 (Tropic.fork q6 26 (fun h => Tropic.Op.sub q6 (Slot.t m) (Slot.t t)) fun h =>
                                                                          Tropic.Op.sub q6 q10 q11) (Tropic.fork q6 28 (fun h => Tropic.Op.sub q6 q12 (HB.a (Slot.I m))) fun h => Tropic.Op.sub q6 q13 q14)))) }
                                                                        have q19 := Tropic.spot_intro q6 q18 0 (Tropic.Op.sub q6 q7 (HB.a (Slot.I m))) 29 rfl rfl
                                                                        have q20 := Tropic.spot_intro q6 q18 1 (HB.a (Slot.I m)) 29 rfl rfl
                                                                        have q21 := Tropic.Lin.radd _ _ _ _ q19 _ _ q20 _ _ (Tropic.spot_intro q6 q18 2 q7 29 rfl rfl) (Tropic.Op.subRow q6 q7 (HB.a (Slot.I m)))
                                                                        have q22 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q21) 2
                                                                        have q23 := Tropic.spot_intro q6 q18 3 (2 * Slot.a m) 29 rfl rfl
                                                                        have q24 := Tropic.Op.scaleMul q6 2 (HB.a (Slot.I m)) (2 * Slot.a m) 1 2 rfl (Tropic.Op.castRow q6 2)
                                                                        have q25 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q23 _ _ q20 _ _ q24)
                                                                        have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q18 4 q9 29 rfl rfl) _ _ q23 _ _ (Tropic.spot_intro q6 q18 2 q7 29 rfl rfl) (Tropic.Op.subRow q6 q7
                                                                          (2 * Slot.a m))
                                                                        have q27 := Tropic.Lin.rzPlus _ _ _ q22 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q26)
                                                                        have q29 := Tropic.spot_intro q6 q18 6 (Slot.mu m / Slot.b m) 29 rfl rfl
                                                                        have q30 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                        have q31 := @Iff.mp _ (¬Tropic.Cmp q6 q16 q3.bar q10) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))
                                                                        let q32 := Scale.v q3.r
                                                                        have q33 := Tropic.Step.cmp_link q6 q32 q3.bar q10 (And.left q30) (Tropic.Step.cmp_z _ _ _ _ q31)
                                                                        have q34 := Tropic.spot_intro q6 q18 9 (Slot.t m * Slot.ell m) 29 rfl rfl
                                                                        let q36 := Tropic.Step.zero q6
                                                                        have q38 := fun (q35 : Tropic.Good q6 false false (Slot.t m)) => @Iff.mp (0 < Slot.t m) (¬Tropic.Good q6 true true (Slot.t m)) (Tropic.Op.ltNot q6 q36 (Slot.t m))
                                                                          (Slot.t_pos m) (Tropic.Step.of_zero q6 (Slot.t m) true q35)
                                                                        have q41 := fun (q39 : Tropic.Good q6 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 q36 q11) (HB.ell_pos (Slot.I m))
                                                                          (Tropic.Step.of_zero q6 q11 true q39)
                                                                        have q42 := Tropic.Step.prod_nz q6 (Slot.t m) q11 (Slot.t m * Slot.ell m) rfl q38 q41
                                                                        have q43 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q18 7 (Slot.t m) 29 rfl rfl) _ _ (Tropic.spot_intro q6 q18 8 q11 29 rfl rfl) _ _ q34 rfl q42
                                                                        let q44 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q17 q14) q15) q16) q32) (Scale.v q3.h)
                                                                        have q45 := Tropic.spot_intro q6 q18 10 (Tropic.Op.inv q6 q7) 29 rfl rfl
                                                                        have q47 := Tropic.Step.inv_good q6 q7 (Tropic.Op.inv q6 q7) rfl false false
                                                                        have q58 := fun (q54 : Tropic.Good q6 false false q12) => have q55 := (Iff.mpr (Tropic.Step.inv_good q6 q12 q13 rfl false false) q54 :); have q56 := (Iff.mp
                                                                          (Tropic.Step.inv_good q6 q12 q13 rfl true true) (Tropic.Step.of_zero q6 q13 true q55) :);
                                                                          (@Iff.mp (0 < q12) (¬Tropic.Good q6 true true q12) (Tropic.Op.ltNot q6 q36 q12) (HB.a_pos (Slot.I t)) q56 :)
                                                                        have q59 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q18 11 q12 29 rfl rfl) _ _ (Tropic.spot_intro q6 q18 12 q13 29 rfl rfl) rfl q58
                                                                        have q60 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q6 q44 _ q32 (@Tropic.Mag.leftMark q6 q44 _ _ (@Tropic.Mag.rootMark q6 q44)))
                                                                        have q61 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q60)
                                                                        have q62 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q18 13 _ 29 rfl rfl) q61
                                                                        have q63 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q44 _ q59) _ (Tropic.Mag.times _ _ _ _ q62 2)
                                                                        let q65 := Scale.v q3.u
                                                                        have q66 := @Iff.mp _ (¬Tropic.Cmp q6 q65 q14 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                        let q67 := Tropic.Step.two q6
                                                                        have q68 := Tropic.Mag.weak _ _ _ q67 _ _ (Tropic.spot_intro q6 q18 14 q14 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 13 _ 29 rfl rfl) (Tropic.Step.cost_lb q6 q14)
                                                                          (Tropic.Step.cmp_z _ _ _ _ q66) (Tropic.Mag.twoMark q6 q44)
                                                                        have q70 := Tropic.Lin.ofZero _ _ true (Slot.t m) _ (@Tropic.Lin.rzPlus q6 q18 _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 24 _ 29 rfl rfl) q14 _
                                                                          (Tropic.spot_intro q6 q18 14 q14 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 25 _ 29 rfl rfl) (@Tropic.Op.subRow q6 _ q14)) _ (@Tropic.Lin.radd q6 q18 _ _
                                                                          (@Tropic.spot_intro q6 q18 26 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 25 _ 29 rfl rfl) _ _ (Tropic.spot_intro q6 q18 7 (Slot.t m) 29 rfl rfl)
                                                                          (@Tropic.Op.subRow q6 _ _)))
                                                                        have q73 := Tropic.spot_intro q6 q18 24 (Tropic.Op.sub q6 (Slot.t t) q14) 29 rfl rfl
                                                                        have q74 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Slot.t t) q14)) (Tropic.Op.leSub q6 (Slot.t t) q14) (@And.right _ _ (@And.right _ _ tl))
                                                                        have q75 := Tropic.spot_intro q6 q18 26 (Tropic.Op.sub q6 (Slot.t m) (Slot.t t)) 29 rfl rfl
                                                                        have q76 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ _) (@And.right _ _ (@And.right _ _ i)))
                                                                        have q77 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 24))) (Tropic.Lin.ofGood _ _ _ (Slot.t m) _ _ _ q73 q74) (Tropic.Pack.swap
                                                                          (Tropic.Pack.spot (Nat.pow 29 26))) (Tropic.Lin.ofGood _ _ _ (Slot.t m) _ _ _ q75 q76)
                                                                        have q79 := fun (q69 : ¬Tropic.Promo q6 true (Slot.t m) q14) => have q71 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q18 14 q14 29 rfl rfl) q69 :);
                                                                          have q72 := (Tropic.Lin.plus _ _ _ _ _ q70 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14))) q71 :);
                                                                          (Tropic.Lin.finish q6 q18 true (Slot.t m) true (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.spot_intro q6 q18 7 (Slot.t m) 29 rfl rfl) (Tropic.Pack.plus
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 24)) (Tropic.Pack.spot (Nat.pow 29 14))) (Tropic.Pack.swap
                                                                             (Tropic.Pack.spot (Nat.pow 29 25)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 26)) (Tropic.Pack.spot (Nat.pow 29 25))) (Tropic.Pack.swap
                                                                             (Tropic.Pack.spot (Nat.pow 29 7))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 24)))
                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 26))))) (Tropic.Lin.plus _ _ _ _ _ q72 _ q77) 0 (@Tropic.checked q6 q18 _ 29 rfl rfl) (@Iff.mp _ _
                                                                          (Tropic.Op.ltNot q6 q36 (Slot.t m)) (Slot.t_pos m)) :)
                                                                        have q80 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q79)
                                                                        have q81 := Tropic.Mag.weak _ _ _ q67 _ _ (Tropic.spot_intro q6 q18 7 (Slot.t m) 29 rfl rfl) _ _ (Tropic.spot_intro q6 q18 14 q14 29 rfl rfl) q80 q38
                                                                          (Tropic.Mag.twoMark q6 q44)
                                                                        have q83 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 27 _ 29 rfl rfl) q11 _
                                                                          (Tropic.spot_intro q6 q18 8 q11 29 rfl rfl) q10 _ (Tropic.spot_intro q6 q18 5 q10 29 rfl rfl) (@Tropic.Op.subRow q6 q10 q11)))
                                                                        have q87 := fun (q85 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q10 q11)) => @Iff.mp (q11 < 1) _ (Tropic.Op.ltNot q6 q11 q10) (Slot.ell_lt m) (@Iff.mpr _ _
                                                                          (@Tropic.Op.leSub q6 q10 q11) (@Tropic.Step.sign_cover q6 _ q85))
                                                                        have q88 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q6 q18 27 _ 29 rfl rfl) (Classical.byContradiction q87)
                                                                        have q91 := fun (q82 : ¬Tropic.Cmp q6 q67 q11 q10) => have q84 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q18 5 q10 29 rfl rfl) q82 :);
                                                                          have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) q84 (Tropic.Pack.spot (Nat.pow 29 27)) q88 :);
                                                                          (Tropic.Lin.finish q6 q18 true q11 true (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.spot_intro q6 q18 8 q11 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 27)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5)))))
                                                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.spot (Nat.pow 29 27)))) (Tropic.Lin.plus _ _ _ _ _ q83 _ q89) 0
                                                                             (@Tropic.checked q6 q18 _ 29 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q36 q11) (HB.ell_pos (Slot.I m))) :)
                                                                        have q92 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 8 q11 29 rfl rfl) _ _ (Tropic.spot_intro q6 q18 5 q10 29 rfl rfl) (Classical.byContradiction q91) q41
                                                                          (Tropic.Mag.twoMark q6 q44)
                                                                        have q93 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q68 2) _ (Tropic.Mag.plus _ _ _ _ q81 _ q92)
                                                                        have q95 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 q18 _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 28 _ 29 rfl rfl) _ _ q20 q12 _
                                                                          (Tropic.spot_intro q6 q18 11 q12 29 rfl rfl) (@Tropic.Op.subRow q6 q12 _)) 2) _ (@Tropic.Lin.rzPlus q6 q18 _ (Tropic.Lin.rscale _ _ _ _ q23 _ _ q20 _ _ q24) _
                                                                          (@Tropic.Lin.rzNeg q6 q18 _ q26))
                                                                        have q100 := Tropic.spot_intro q6 q18 29 (Tropic.Op.sub q6 q13 q14) 29 rfl rfl
                                                                        have q101 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q13 q14)) (Tropic.Op.leSub q6 q13 q14) (@And.left _ _ (@And.right _ _ tl))
                                                                        have q106 := fun (q104 : Tropic.Good q6 true true q13) => @Iff.mp (0 < q12) (¬Tropic.Good q6 true true q12) (Tropic.Op.ltNot q6 q36 q12) (HB.a_pos (Slot.I t))
                                                                          (@Iff.mp _ _ (Tropic.Step.inv_good q6 q12 q13 rfl true true) q104)
                                                                        have q108 := fun (q98 : ¬Tropic.Cmp q6 q67 q13 q14) => have q99 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q18 14 q14 29 rfl rfl) q98 :);
                                                                          have q102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14))) q99 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 29)))
                                                                          (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q100 q101) :); have q103 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ q13 _ (@Tropic.Lin.radd q6 q18 _ _
                                                                          (@Tropic.spot_intro q6 q18 29 _ 29 rfl rfl) q14 _ (Tropic.spot_intro q6 q18 14 q14 29 rfl rfl) q13 _ (Tropic.spot_intro q6 q18 12 q13 29 rfl rfl)
                                                                          (@Tropic.Op.subRow q6 q13 q14))) _ q102 :); (Tropic.Lin.finish q6 q18 true q13 true (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.spot_intro q6 q18 12 q13 29 rfl rfl)
                                                                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 29)) (Tropic.Pack.spot
                                                                                                                         (Nat.pow 29 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                         (Tropic.Pack.spot (Nat.pow 29 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 29))))) q103 0
                                                                                                                         (@Tropic.checked q6 q18 _ 29 rfl rfl) q106 :)
                                                                        have q111 := fun (q109 : Tropic.Good q6 false false q13) => @Iff.mp (0 < q12) (¬Tropic.Good q6 true true q12) (Tropic.Op.ltNot q6 q36 q12) (HB.a_pos (Slot.I t))
                                                                          (@Iff.mp _ _ (Tropic.Step.inv_good q6 q12 q13 rfl true true) (@Tropic.Step.of_zero q6 q13 _ q109))
                                                                        have q112 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 12 q13 29 rfl rfl) _ _ (Tropic.spot_intro q6 q18 14 q14 29 rfl rfl)
                                                                          (Classical.byContradiction q108) q111 (Tropic.Mag.twoMark q6 q44)
                                                                        have q117 := @Iff.mp _ (¬Tropic.Cmp q6 q14 q15 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                        have q118 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q18 5 q10 29 rfl rfl)
                                                                        have q119 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q18 16 _ 29 rfl rfl) (@Tropic.Mag.rightMark q6 q44 _ q15 q60)
                                                                        have q120 := @Iff.mp _ (¬Tropic.Cmp q6 q65 q15 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                        have q121 := Tropic.Mag.weak _ _ _ q67 _ _ (Tropic.spot_intro q6 q18 15 q15 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 16 _ 29 rfl rfl) (Tropic.Step.cost_lb q6 q15)
                                                                          (Tropic.Step.cmp_z _ _ _ _ q120) (Tropic.Mag.twoMark q6 q44)
                                                                        have q122 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q44 _ q118) _ (Tropic.Mag.plus _ _ _ _ q119 _ q121)
                                                                        have q123 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 5 q10 29 rfl rfl) _ _ (Tropic.spot_intro q6 q18 15 q15 29 rfl rfl) q117 q33 _ q122
                                                                          (@Tropic.checked q6 q18 _ 29 rfl rfl)
                                                                        have q124 := @Iff.mp _ (¬Tropic.Cmp q6 q15 q16 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                        have q125 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q6 q44 _ q32 (@Tropic.Mag.leftMark q6 q44 _ _ (@Tropic.Mag.rootMark q6 q44)))
                                                                        have q126 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q18 18 _ 29 rfl rfl) q125
                                                                        have q127 := @Iff.mp _ (¬Tropic.Cmp q6 q65 q16 q10) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
                                                                        have q128 := Tropic.Mag.weak _ _ _ q67 _ _ (Tropic.spot_intro q6 q18 17 q16 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 18 _ 29 rfl rfl) (Tropic.Step.cost_lb q6 q16)
                                                                          (Tropic.Step.cmp_z _ _ _ _ q127) (Tropic.Mag.twoMark q6 q44)
                                                                        have q129 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q44 _ q118) _ (Tropic.Mag.plus _ _ _ _ q126 _ q128)
                                                                        have q130 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 5 q10 29 rfl rfl) _ _ (Tropic.spot_intro q6 q18 17 q16 29 rfl rfl) q124 q33 _ q129
                                                                          (@Tropic.checked q6 q18 _ 29 rfl rfl)
                                                                        have q132 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 q18 19 _ 29 rfl rfl) _ _ (Tropic.spot_intro q6 q18 5 q10 29 rfl rfl) (And.left q30)
                                                                          (Tropic.Step.cmp_z _ _ _ _ q31) (@Tropic.Mag.rightMark q6 q44 _ q32 (@Tropic.Mag.leftMark q6 q44 _ _ (@Tropic.Mag.rootMark q6 q44)))
                                                                        have q133 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 5 q10 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 19 _ 29 rfl rfl) q31 q33 _ q132
                                                                          (@Tropic.checked q6 q18 _ 29 rfl rfl)
                                                                        have q134 := @Iff.mp _ (¬Tropic.Cmp q6 q32 (Scale.v q3.h) q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q30))
                                                                        have q135 := Tropic.Mag.weak _ _ _ q67 _ _ (@Tropic.spot_intro q6 q18 20 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 21 _ 29 rfl rfl) (@Tropic.Step.cost_lb q6 _)
                                                                          (Tropic.Step.cmp_z _ _ _ _ q134) (Tropic.Mag.twoMark q6 q44)
                                                                        have q136 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q18 q44 _ _ (@Tropic.spot_intro q6 q18 21 _ 29 rfl rfl) (@Tropic.Mag.rightMark q6 q44 _ _
                                                                          (@Tropic.Mag.rootMark q6 q44))) _ q135
                                                                        have q137 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q44 _ q118) _ q136
                                                                        have q138 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 5 q10 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 20 _ 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                          (@And.left _ _ (@And.right _ _ q30))) q33 _ q137 (@Tropic.checked q6 q18 _ 29 rfl rfl)
                                                                        have q140 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q60)
                                                                        have q141 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q18 23 _ 29 rfl rfl) q140
                                                                        have q142 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q3.h) q17 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q30))
                                                                        have q143 := Tropic.Mag.weak _ _ _ q67 _ _ (Tropic.spot_intro q6 q18 22 q17 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 23 _ 29 rfl rfl) (Tropic.Step.cost_lb q6 q17)
                                                                          (Tropic.Step.cmp_z _ _ _ _ q142) (Tropic.Mag.twoMark q6 q44)
                                                                        have q144 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q44 _ q118) _ (Tropic.Mag.plus _ _ _ _ q141 _ q143)
                                                                        have q145 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 5 q10 29 rfl rfl) _ _ (Tropic.spot_intro q6 q18 22 q17 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                          (@And.right _ _ (@And.right _ _ q30))) q33 _ q144 (@Tropic.checked q6 q18 _ 29 rfl rfl)
                                                                        have q150 := Tropic.spot_intro q6 q18 28 (Tropic.Op.sub q6 q12 (HB.a (Slot.I m))) 29 rfl rfl
                                                                        have q151 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q12 (HB.a (Slot.I m)))) (Tropic.Op.leSub q6 q12 (HB.a (Slot.I m))) (And.left i)
                                                                        have q152 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 28))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q150 q151) 2
                                                                        have q168 := fun (q166 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q7 (HB.a (Slot.I m)))) => Iff.mp (Tropic.Op.ltNot q6 (HB.a (Slot.I m)) q7) (HB.lt (Slot.I m))
                                                                          (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q7 _) (@Tropic.Step.sign_cover q6 _ q166))
                                                                        have q169 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q19 (Classical.byContradiction q168)
                                                                        have q170 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 0)) q169 2
                                                                        have q178 := fun (q1 : ¬Scale.Mod q4 (Slot.mu m / Slot.b m)) => have q50 := (fun (q46 : Tropic.Good q6 false false q7) => have q48 := (Tropic.Step.prod_right _
                                                                          (Slot.t m * Slot.ell m) _ (Slot.mu m / Slot.b m) (Tropic.Op.divRow q6 (Slot.t m * Slot.ell m) q7) (Iff.mpr q47 q46) :); (Tropic.Step.cmp_z q6 q17
                                                                          (Slot.mu m / Slot.b m) q10 q1 q48 :) :); have q51 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q18 2 q7 29 rfl rfl) _ _ q45 rfl q50 :);
                                                                          have q52 := (Tropic.Mag.ofUnit _ _ q44 _ (Tropic.Mag.negUnit _ _ _ q51) :); have q53 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q44 _ q43) _ q52 :);
                                                                          have q64 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q18 q44 _ (@Tropic.Mag.ofMul q6 q18 _ _ q34 _ _ q45 _ _ q29 (Tropic.Op.divRow q6
                                                                          (Slot.t m * Slot.ell m) q7) (@Tropic.Step.cmp_z q6 q17 _ q10 q1))) _ q63 :); have q147 := (fun (q96 : Tropic.Promo q6 true q12 q7) =>
                                                                          have q97 := (Tropic.Mag.weak _ _ _ q67 _ _ (Tropic.spot_intro q6 q18 11 q12 29 rfl rfl) _ _ (Tropic.spot_intro q6 q18 2 q7 29 rfl rfl)
                                                                          (Tropic.Step.promo_cmp _ _ _ _ q96) q58 (Tropic.Mag.twoMark q6 q44) :); have q113 := (Tropic.Mag.plus _ _ _ _ q92 _ (Tropic.Mag.plus _ _ _ _ q97 _ q112) :);
                                                                          have q114 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q18 q44 _ (Tropic.Mag.times _ _ _ _ q68 2) _ q81) _ q113 :); have q115 := (Tropic.Mag.plus _ _ _ _
                                                                          (Tropic.Mag.plus _ _ _ _ q53 _ q64) _ q114 :); have q116 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 5 q10 29 rfl rfl) _ _ q29 q1 q33 _ q115
                                                                          (@Tropic.checked q6 q18 _ 29 rfl rfl) :); have q131 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q116 q123) q130 :);
                                                                          have q139 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q131 q133) q138 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q139 q145) :) :);
                                                                          have q148 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q18 2 q7 29 rfl rfl) q147 :); have q149 := (Tropic.Lin.plus _ _ _ _ _
                                                                          (Tropic.Lin.ofZero _ _ true q12 _ q95) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))) q148 :); have q156 := (fun (q94 : ¬Tropic.Cmp q6 q67 q12 q9) =>
                                                                          have q153 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q6 q18 4 q9 29 rfl rfl) q94 :); have q154 := (Tropic.Lin.plus _ _ _ _ _ q152
                                                                          (Tropic.Pack.spot (Nat.pow 29 4)) q153 :); (Tropic.Lin.finish q6 q18 true q12 true (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.spot_intro q6 q18 11 q12 29 rfl rfl)
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 28)) (Tropic.Pack.spot
                                                                          (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 3)) 1)
                                                                          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4))
                                                                          (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus
                                                                          (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 28))) 2) (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Lin.plus _ _ _ _ _ q149 _ q154) 1
                                                                          (@Tropic.checked q6 q18 _ 29 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q36 q12) (HB.a_pos (Slot.I t))) :) :); have q157 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                          (Tropic.spot_intro q6 q18 11 q12 29 rfl rfl) _ _ (Tropic.spot_intro q6 q18 4 q9 29 rfl rfl) (Classical.byContradiction q156) q58 (Tropic.Mag.twoMark q6 q44) :);
                                                                          have q164 := (fun (q28 : Tropic.Promo q6 true q9 q7) => have q158 := (Tropic.Mag.plus _ _ _ _ q157 _ (@Tropic.Mag.plus q6 q18 q44 _ q112 _
                                                                          (@Tropic.Mag.weak q6 q18 q44 q67 q9 _ (Tropic.spot_intro q6 q18 4 q9 29 rfl rfl) q7 _ (Tropic.spot_intro q6 q18 2 q7 29 rfl rfl)
                                                                          (@Tropic.Step.promo_cmp q6 q9 q7 _ q28) (@Tropic.Step.cmp_link q6 q67 q12 q9 (Classical.byContradiction q156) q58) (Tropic.Mag.twoMark q6 q44))) :);
                                                                          have q159 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q53 _ q64) _ (Tropic.Mag.plus _ _ _ _ q93 _ q158) :); have q160 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                          (Tropic.spot_intro q6 q18 5 q10 29 rfl rfl) _ _ q29 q1 q33 _ q159 (@Tropic.checked q6 q18 _ 29 rfl rfl) :); have q161 := (Tropic.Mag.joinOut _ _ _ _
                                                                          (Tropic.Mag.joinOut _ _ _ _ q160 q123) q130 :); have q162 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q161 q133) q138 :); (Tropic.Mag.finish _ _
                                                                          (Tropic.Mag.joinOut _ _ _ _ q162 q145) :) :); have q165 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q18 2 q7 29 rfl rfl) q164 :);
                                                                          have q171 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))) q165 _ q170 :); have q172 := (Tropic.Lin.plus _ _ _ _ _
                                                                          (Tropic.Lin.ofZero _ _ true q9 _ q27) _ q171 :); have q176 := (fun (q173 : Tropic.Good q6 true false q9) => have q174 := (Tropic.Step.sign_zero _ _ q173 (@Iff.mp _ _
                                                                          (@Tropic.Op.leSub q6 q7 _) (@Params.b_le m)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q156) q58 q174 :) :);
                                                                          (Tropic.Lin.finish q6 q18 true q9 false (Tropic.Pack.spot (Nat.pow 29 4)) (@Tropic.spot_intro _ _ 4 _ 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                             (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap
                                                                             (Tropic.Pack.spot (Nat.pow 29 2))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 3)) 1)
                                                                             (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4))
                                                                             (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))
                                                                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 0)) 2))) q172 0 (@Tropic.checked q6 q18 _ 29 rfl rfl) q176 :)
                                                                        exact Classical.byContradiction q178)),← mul_assoc] at v

end Span

namespace Plates
variable (z : Plates true)

/-- Lens binding. -/
def glaze (U s t p) := (z.lo s t p).image (z.knot U s p .canon)

theorem legal_glaze : Legal z.glaze := by unfold glaze; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (Plot.app
                                            (Hom.legal_image J_3) (Plot.app (Plot.app (Plot.app (legal_Y z J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                            (plot_id J_3))))) ‹Plot x_3›) (legal_auto Mode.canon J_3))) (Plot.app (Plot.app (Plot.app (legal_Lens z J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                            (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) ‹Plot x_3›)) (Plot.app (Plot.app (Plot.app
                                            (legal_lo z J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3)
                                            (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) ‹Plot x_3›)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_knot z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app
  (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
  (plot_id J_3))))) ‹Plot x_3›) (legal_auto Mode.canon J_3))

theorem glaze_mono {U V} (i : U ≤ V) (s t p) :
    z.glaze U s t p ≤ z.glaze V s t p :=
  Hom.image_mono _ (z.knot_mono i ..)

end Plates

namespace Sync
variable {z : Plates true} [Rooted z] {U} (u : Sync z U)
variable {s t p k} (h : z.Pairing s t p k)
include u h

theorem hi : (z.hi s t p).image (z.knot U t p .canon) = z.glaze U s t p := by
  have l := h.low
  have r := h.high
  have hp := h.has
  have w := z.wide_floor.width
  rw [Plates.glaze,← u.ey_eq l hp w (by (set_option backward.isDefEq.respectTransparency false in
                                         let q2 := z.toParams
                                         let q3 := q2.toSettings
                                         let q4 := Scale.v q3.sharp
                                         let q5 := Slot.t s * HPrime.log p
                                         let q6 := Params.floorWide q2
                                         have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                         let q10 := Tropic.Step.two q9
                                         let q11 := q5 - q6
                                         let q12 := max q11 0
                                         let q13 := Tropic.Step.zero q9
                                         let q14 := Params.slotCap q2
                                         let q15 := Tropic.Step.one q9
                                         have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                         let q17 := Tropic.Op.inv q9 2
                                         let q18 : (Tropic.Basis q9) := { base := 15, env := Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => Tropic.Op.sub q9 q12 q13) fun h => q13) (Tropic.fork q9 2
                                                                            (fun h => q12) fun h => q11)) (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h => q6) fun h => q5) (Tropic.fork q9 6 (fun h => Tropic.Op.sub q9 q12 q11) fun h =>
                                                                            Tropic.Op.sub q9 (Slot.t s) q14))) (Tropic.fork q9 11 (Tropic.fork q9 9 (Tropic.fork q9 8 (fun h => q14) fun h => Slot.t s) (Tropic.fork q9 10 (fun h => q15)
                                           fun h => HPrime.log p)) (Tropic.fork q9 13 (Tropic.fork q9 12 (fun h => Tropic.Step.cost q9 q14) fun h => 1 / 2) (Tropic.fork q9 14 (fun h => q17) fun h => Tropic.Op.sub q9 (1 / 2)
                                           (HPrime.log p)))) }
                                         have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 3 q11 15 rfl rfl) _ _ (Tropic.spot_intro q9 q18 4 q6 15 rfl rfl) _ _ (Tropic.spot_intro q9 q18 5 q5 15 rfl rfl)
                                           (Tropic.Op.subRow q9 q5 q6)
                                         have q20 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q9 q18 6 _ 15 rfl rfl) _ _ (Tropic.spot_intro q9 q18 3 q11 15 rfl rfl) _ _ (Tropic.spot_intro q9 q18 2 q12 15 rfl rfl)
                                           (Tropic.Op.subRow q9 q12 q11)
                                         have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ q20
                                         have q23 := @Iff.mp _ (¬Tropic.Cmp q9 q14 q6 q15) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                         let q24 := Scale.v q3.u
                                         let q25 := q3.bar
                                         have q26 := @Iff.mp _ (¬Tropic.Cmp q9 q24 q25 q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                         have q27 := Tropic.Step.cmp_link q9 (Scale.v q3.r) q25 q15 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q26)
                                         have q28 := Tropic.spot_intro q9 q18 11 (HPrime.log p) 15 rfl rfl
                                         have q31 := fun (q29 : Tropic.Good q9 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q9 true true (Slot.t s)) (Tropic.Op.ltNot q9 q13 (Slot.t s)) (Slot.t_pos s)
                                           (Tropic.Step.of_zero q9 (Slot.t s) true q29)
                                         have q33 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q9 q15 2) (Tropic.Op.oneRow q9)
                                         have q34 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q18 13 (1 / 2) 15 rfl rfl) _ _ (Tropic.spot_intro q9 q18 14 q17 15 rfl rfl) _ _ q33
                                         have q35 := Tropic.Lin.rzPlus _ _ _ q34 _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 15 _ 15 rfl rfl) _ _ q28 _ _ (Tropic.spot_intro q9 q18 13 (1 / 2) 15 rfl rfl)
                                           (@Tropic.Op.subRow q9 _ _))
                                         have q36 := Tropic.spot_intro q9 q18 15 (Tropic.Op.sub q9 (1 / 2) (HPrime.log p)) 15 rfl rfl
                                         have q37 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q9 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                         have q40 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 2)
                                         have q42 := fun (q32 : ¬Tropic.Promo q9 true q17 (HPrime.log p)) => have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11)))
                                           (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q28 q32) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q36 q37) :); have q39 := (Tropic.Lin.plus _ _ _ _ _
                                           (Tropic.Lin.ofZero _ _ true q17 _ q35) _ q38 :); (Tropic.Lin.finish q9 q18 true q17 true (Tropic.Pack.spot (Nat.pow 15 14)) (Tropic.spot_intro q9 q18 14 q17 15 rfl rfl) (Tropic.Pack.plus
                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                               (Tropic.Pack.spot (Nat.pow 15 14)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.Pack.spot
                                                                                               (Nat.pow 15 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11)))
                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))))) q39 0 (@Tropic.checked q9 q18 _ 15 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q40) :)
                                         have q43 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q42)
                                         have q46 := fun (q44 : Tropic.Good q9 false false q17) => Tropic.Op.scalePos _ _ _ _ q40 (Tropic.Step.of_zero _ _ true q44)
                                         have q47 := Tropic.Step.prod_nz q9 (Slot.t s) (HPrime.log p) q5 rfl q31 (Tropic.Step.cmp_link _ q10 _ _ q43 q46)
                                         have q48 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q18 9 (Slot.t s) 15 rfl rfl) _ _ q28 _ _ (Tropic.spot_intro q9 q18 5 q5 15 rfl rfl) rfl q47
                                         have q49 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q9 q14 q24) _ q48
                                         have q50 := @Iff.mp _ (¬Tropic.Cmp q9 q24 q14 q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                         have q51 := Tropic.spot_intro q9 q18 12 (Tropic.Step.cost q9 q14) 15 rfl rfl
                                         have q52 := Tropic.Mag.twoMark q9 (Tropic.Mag.join q9 q14 q24)
                                         have q53 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q9 q18 8 q14 15 rfl rfl) _ _ q51 (Tropic.Step.cost_lb q9 q14) (Tropic.Step.cmp_z _ _ _ _ q50) q52
                                         have q54 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 q18 _ q14 _ (@Tropic.spot_intro q9 q18 12 _ 15 rfl rfl) (@Tropic.Mag.leftMark q9 _ q14 q24 (@Tropic.Mag.rootMark q9 _))) _ q53
                                         have q57 := Tropic.spot_intro q9 q18 7 (Tropic.Op.sub q9 (Slot.t s) q14) 15 rfl rfl
                                         have q58 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (Slot.t s) q14)) (Tropic.Op.leSub q9 (Slot.t s) q14) (@And.right _ _ (@And.right _ _ l))
                                         have q62 := fun (q55 : ¬Tropic.Promo q9 true (Slot.t s) q14) => have q56 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q18 8 q14 15 rfl rfl) q55 :); have q59 := (Tropic.Lin.plus _ _ _ _
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) q56 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q57 q58) :);
                                           have q60 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q18 _ _ _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 7 _ 15 rfl rfl) q14 _ (Tropic.spot_intro q9 q18 8 q14 15 rfl rfl) _ _
                                           (Tropic.spot_intro q9 q18 9 (Slot.t s) 15 rfl rfl) (@Tropic.Op.subRow q9 _ q14))) _ q59 :);
                                           (Tropic.Lin.finish q9 q18 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.spot_intro q9 q18 9 (Slot.t s) 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) q60 0 (@Tropic.checked q9 q18 _ 15 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q9 q13 (Slot.t s)) (Slot.t_pos s)) :)
                                         have q63 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q62)
                                         have q64 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q9 q18 9 (Slot.t s) 15 rfl rfl) _ _ (Tropic.spot_intro q9 q18 8 q14 15 rfl rfl) q63 q31 q52
                                         have q69 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 10 q15 15 rfl rfl) _ _ (Tropic.spot_intro q9 q18 8 q14 15 rfl rfl) q50 q27 _ (@Tropic.Mag.plus q9 q18 _ _
                                           (@Tropic.Mag.ofUnit q9 q18 _ _ (@Tropic.Mag.ofOne q9 q18 _ (Tropic.spot_intro q9 q18 10 q15 15 rfl rfl))) _ q54) (@Tropic.checked q9 q18 _ 15 rfl rfl)
                                         have q71 := fun (q22 : Tropic.Cmp q9 q10 q6 q5) => have q65 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 q18 _ q10 q6 _ (Tropic.spot_intro q9 q18 4 q6 15 rfl rfl) q5 _
                                           (Tropic.spot_intro q9 q18 5 q5 15 rfl rfl) q22 (@Tropic.Step.cmp_z q9 q14 q6 q15 q23) q52) _ q64 :); have q66 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 q18 _ q24 _ _ q28 q15 _
                                           (Tropic.spot_intro q9 q18 10 q15 15 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) (Tropic.Step.cmp_link _ q10 _ _ q43 q46) (@Tropic.Mag.rightMark q9 _ q14 q24
                                           (@Tropic.Mag.rootMark q9 _))) _ q65 :); have q67 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q49 _ q54) _ q66 :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                           (Tropic.spot_intro q9 q18 10 q15 15 rfl rfl) _ _ (Tropic.spot_intro q9 q18 4 q6 15 rfl rfl) q23 q27 _ q67 (@Tropic.checked q9 q18 _ 15 rfl rfl) :);
                                           (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q68 q69) :)
                                         have q72 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q18 5 q5 15 rfl rfl) q71
                                         have q73 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q72
                                         have q76 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 0 _ 15 rfl rfl) q13 _
                                           (@Tropic.spot_intro q9 q18 1 q13 15 rfl rfl) q12 _ (Tropic.spot_intro q9 q18 2 q12 15 rfl rfl) (@Tropic.Op.subRow q9 q12 q13)))
                                         have q77 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q13)
                                         have q78 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q9 q18 1 q13 15 rfl rfl) q77
                                         have q79 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q9 q18 0 _ 15 rfl rfl) (Tropic.Op.maxY q9 q11 q13)
                                         have q80 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q78 (Tropic.Pack.spot (Nat.pow 15 0)) q79
                                         have q82 := fun (q75 : ¬Tropic.Good q9 true false q12) => Tropic.Lin.finish q9 q18 true q12 false (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q9 q18 2 q12 15 rfl rfl) (Tropic.Pack.plus
                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Lin.plus _ _ _ _ _ q76 _ q80) 0 (@Tropic.checked q9 q18 _ 15 rfl rfl) q75
                                         have q84 := fun (q74 : Tropic.Promo q9 false q6 q12) => Tropic.Step.promo_sign _ _ _ _ q74 (Classical.byContradiction q82)
                                         have q85 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q18 2 q12 15 rfl rfl) q84
                                         have q90 := fun (q88 : Tropic.Good q9 true true q6) => have q89 := (Tropic.Step.sign_zero q9 q6 (@And.left _ _ w) q88 :); (Tropic.Step.cmp_z _ _ _ _ q23 q89 :)
                                         have q92 := fun (q7 : ¬Tropic.Cmp q9 q10 q6 (Tropic.Op.sub q9 q12 q11)) => have q86 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q9 q18 6 _ 15 rfl rfl) q7 :);
                                           have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 2)) q85 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q86 :);
                                           (Tropic.Lin.finish q9 q18 true q6 true (Tropic.Pack.spot (Nat.pow 15 4)) (@Tropic.spot_intro q9 _ 4 q6 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Lin.plus _ _ _ _ _ q73 _ q87) 0
                                              (@Tropic.checked q9 q18 _ 15 rfl rfl) q90 :)
                                         have q93 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q92) (Tropic.Step.cmp_z _ _ _ _ q23)
                                         have q94 := Tropic.Step.of_zero _ (Tropic.Op.sub q9 q12 q13) true (Tropic.Op.maxComp q9 q11 q13 q93)
                                         have q95 := Tropic.spot_intro q9 q18 0 (Tropic.Op.sub q9 q12 q13) 15 rfl rfl
                                         have q96 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q13)
                                         have q97 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q9 q18 1 q13 15 rfl rfl) q96
                                         have q98 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q97 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q95 q94)
                                         have q99 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.radd q9 q18 _ _ q95 q13 _ (Tropic.spot_intro q9 q18 1 q13 15 rfl rfl) q12 _ (Tropic.spot_intro q9 q18 2 q12 15 rfl rfl)
                                           (@Tropic.Op.subRow q9 q12 q13))
                                         have q107 := fun (q1 : ¬AlmostLE q4 q5 q6) => have q102 := (fun (q101 : ¬Tropic.Cmp q9 q4 q15 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q101) :); have q105 := (fun
                                           (q100 : Tropic.Good q9 true true q12) => have q103 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q82) q100 :); (Tropic.Step.cmp_link _ _ _ _
                                           (Classical.byContradiction q102) q27 q103 :) :); (Tropic.Lin.finish q9 q18 true q12 true (Tropic.Pack.spot (Nat.pow 15 2)) (@Tropic.spot_intro _ _ 2 _ 15 rfl rfl) (Tropic.Pack.plus
                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                               (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))))
                                                                                               (Tropic.Lin.plus _ _ _ _ _ q99 _ q98) 0 (@Tropic.checked q9 q18 _ 15 rfl rfl) q105 :)
                                         exact Classical.byContradiction q107)),← u.ey_eq r hp w (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                      let q2 := z.toParams
                                                                                                      let q3 := q2.toSettings
                                                                                                      let q4 := Scale.v q3.sharp
                                                                                                      let q5 := Slot.t t * HPrime.log p
                                                                                                      let q6 := Params.floorWide q2
                                                                                                      have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                      let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                                                                      let q10 := Tropic.Step.two q9
                                                                                                      let q11 := q5 - q6
                                                                                                      let q12 := max q11 0
                                                                                                      let q13 := Tropic.Step.zero q9
                                                                                                      let q14 := Params.slotCap q2
                                                                                                      let q15 := Tropic.Step.one q9
                                                                                                      have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                      let q17 := Tropic.Op.inv q9 2
                                                                                                      let q18 : (Tropic.Basis q9) := { base := 15, env := Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h =>
                                                                                                                                         Tropic.Op.sub q9 q12 q13) fun h => q13) (Tropic.fork q9 2 (fun h => q12) fun h => q11))
                                                                                                                                         (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h => q6) fun h => q5) (Tropic.fork q9 6 (fun h =>
                                                                                                                                         Tropic.Op.sub q9 q12 q11) fun h => Tropic.Op.sub q9 (Slot.t t) q14))) (Tropic.fork q9 11
                                                                                                        (Tropic.fork q9 9 (Tropic.fork q9 8 (fun h => q14) fun h => Slot.t t) (Tropic.fork q9 10 (fun h => q15) fun h => HPrime.log p))
                                                                                                        (Tropic.fork q9 13 (Tropic.fork q9 12 (fun h => Tropic.Step.cost q9 q14) fun h => 1 / 2) (Tropic.fork q9 14 (fun h => q17) fun h =>
                                                                                                        Tropic.Op.sub q9 (1 / 2) (HPrime.log p)))) }
                                                                                                      have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 3 q11 15 rfl rfl) _ _ (Tropic.spot_intro q9 q18 4 q6 15 rfl rfl) _ _
                                                                                                        (Tropic.spot_intro q9 q18 5 q5 15 rfl rfl) (Tropic.Op.subRow q9 q5 q6)
                                                                                                      have q20 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q9 q18 6 _ 15 rfl rfl) _ _ (Tropic.spot_intro q9 q18 3 q11 15 rfl rfl) _ _
                                                                                                        (Tropic.spot_intro q9 q18 2 q12 15 rfl rfl) (Tropic.Op.subRow q9 q12 q11)
                                                                                                      have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ q20
                                                                                                      have q23 := @Iff.mp _ (¬Tropic.Cmp q9 q14 q6 q15) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                                                      let q24 := Scale.v q3.u
                                                                                                      let q25 := q3.bar
                                                                                                      have q26 := @Iff.mp _ (¬Tropic.Cmp q9 q24 q25 q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                                                      have q27 := Tropic.Step.cmp_link q9 (Scale.v q3.r) q25 q15 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q26)
                                                                                                      have q28 := Tropic.spot_intro q9 q18 11 (HPrime.log p) 15 rfl rfl
                                                                                                      have q31 := fun (q29 : Tropic.Good q9 false false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q9 true true (Slot.t t))
                                                                                                        (Tropic.Op.ltNot q9 q13 (Slot.t t)) (Slot.t_pos t) (Tropic.Step.of_zero q9 (Slot.t t) true q29)
                                                                                                      have q33 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q9 q15 2) (Tropic.Op.oneRow q9)
                                                                                                      have q34 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q18 13 (1 / 2) 15 rfl rfl) _ _
                                                                                                        (Tropic.spot_intro q9 q18 14 q17 15 rfl rfl) _ _ q33
                                                                                                      have q35 := Tropic.Lin.rzPlus _ _ _ q34 _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 15 _ 15 rfl rfl) _ _ q28 _ _
                                                                                                        (Tropic.spot_intro q9 q18 13 (1 / 2) 15 rfl rfl) (@Tropic.Op.subRow q9 _ _))
                                                                                                      have q36 := Tropic.spot_intro q9 q18 15 (Tropic.Op.sub q9 (1 / 2) (HPrime.log p)) 15 rfl rfl
                                                                                                      have q37 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q9 (1 / 2) (HPrime.log p))
                                                                                                        (And.left (HPrime.log_bounds p))
                                                                                                      have q40 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 2)
                                                                                                      have q42 := fun (q32 : ¬Tropic.Promo q9 true q17 (HPrime.log p)) => have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                                        (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q28 q32) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15)))
                                                                                                        (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q36 q37) :); have q39 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q35) _ q38 :);
                                                                                                        (Tropic.Lin.finish q9 q18 true q17 true (Tropic.Pack.spot (Nat.pow 15 14)) (Tropic.spot_intro q9 q18 14 q17 15 rfl rfl)
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 13)) 1) (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 14)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 15))
                                                                                                           (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))))) q39 0
                                                                                                           (@Tropic.checked q9 q18 _ 15 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q40) :)
                                                                                                      have q43 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q42)
                                                                                                      have q46 := fun (q44 : Tropic.Good q9 false false q17) => Tropic.Op.scalePos _ _ _ _ q40 (Tropic.Step.of_zero _ _ true q44)
                                                                                                      have q47 := Tropic.Step.prod_nz q9 (Slot.t t) (HPrime.log p) q5 rfl q31 (Tropic.Step.cmp_link _ q10 _ _ q43 q46)
                                                                                                      have q48 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q18 9 (Slot.t t) 15 rfl rfl) _ _ q28 _ _
                                                                                                        (Tropic.spot_intro q9 q18 5 q5 15 rfl rfl) rfl q47
                                                                                                      have q49 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q9 q14 q24) _ q48
                                                                                                      have q50 := @Iff.mp _ (¬Tropic.Cmp q9 q24 q14 q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                                                      have q51 := Tropic.spot_intro q9 q18 12 (Tropic.Step.cost q9 q14) 15 rfl rfl
                                                                                                      have q52 := Tropic.Mag.twoMark q9 (Tropic.Mag.join q9 q14 q24)
                                                                                                      have q53 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q9 q18 8 q14 15 rfl rfl) _ _ q51 (Tropic.Step.cost_lb q9 q14)
                                                                                                        (Tropic.Step.cmp_z _ _ _ _ q50) q52
                                                                                                      have q54 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 q18 _ q14 _ (@Tropic.spot_intro q9 q18 12 _ 15 rfl rfl)
                                                                                                        (@Tropic.Mag.leftMark q9 _ q14 q24 (@Tropic.Mag.rootMark q9 _))) _ q53
                                                                                                      have q57 := Tropic.spot_intro q9 q18 7 (Tropic.Op.sub q9 (Slot.t t) q14) 15 rfl rfl
                                                                                                      have q58 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (Slot.t t) q14)) (Tropic.Op.leSub q9 (Slot.t t) q14) (@And.right _ _
                                                                                                        (@And.right _ _ r))
                                                                                                      have q62 := fun (q55 : ¬Tropic.Promo q9 true (Slot.t t) q14) => have q56 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                                        (Tropic.spot_intro q9 q18 8 q14 15 rfl rfl) q55 :); have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                        (Nat.pow 15 8))) q56 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Lin.ofGood _ _ _ (Slot.t t) _ _ _ q57 q58) :);
                                                                                                        have q60 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q18 _ _ _ (@Tropic.Lin.radd q9 q18 _ _
                                                                                                        (@Tropic.spot_intro q9 q18 7 _ 15 rfl rfl) q14 _ (Tropic.spot_intro q9 q18 8 q14 15 rfl rfl) _ _ (Tropic.spot_intro q9 q18 9
                                                                                                        (Slot.t t) 15 rfl rfl) (@Tropic.Op.subRow q9 _ q14))) _ q59 :);
                                                                                                        (Tropic.Lin.finish q9 q18 true (Slot.t t) true (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.spot_intro q9 q18 9 (Slot.t t) 15 rfl rfl)
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 8)))
                                                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))
                                                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) q60 0 (@Tropic.checked q9 q18 _ 15 rfl rfl) (@Iff.mp _ _
                                                                                                        (Tropic.Op.ltNot q9 q13 (Slot.t t)) (Slot.t_pos t)) :)
                                                                                                      have q63 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q62)
                                                                                                      have q64 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q9 q18 9 (Slot.t t) 15 rfl rfl) _ _
                                                                                                        (Tropic.spot_intro q9 q18 8 q14 15 rfl rfl) q63 q31 q52
                                                                                                      have q69 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 10 q15 15 rfl rfl) _ _
                                                                                                        (Tropic.spot_intro q9 q18 8 q14 15 rfl rfl) q50 q27 _ (@Tropic.Mag.plus q9 q18 _ _ (@Tropic.Mag.ofUnit q9 q18 _ _
                                                                                                        (@Tropic.Mag.ofOne q9 q18 _ (Tropic.spot_intro q9 q18 10 q15 15 rfl rfl))) _ q54) (@Tropic.checked q9 q18 _ 15 rfl rfl)
                                                                                                      have q71 := fun (q22 : Tropic.Cmp q9 q10 q6 q5) => have q65 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 q18 _ q10 q6 _
                                                                                                        (Tropic.spot_intro q9 q18 4 q6 15 rfl rfl) q5 _ (Tropic.spot_intro q9 q18 5 q5 15 rfl rfl) q22
                                                                                                        (@Tropic.Step.cmp_z q9 q14 q6 q15 q23) q52) _ q64 :); have q66 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 q18 _ q24 _ _ q28 q15 _
                                                                                                        (Tropic.spot_intro q9 q18 10 q15 15 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) (Tropic.Step.cmp_link _ q10 _ _ q43 q46)
                                                                                                        (@Tropic.Mag.rightMark q9 _ q14 q24 (@Tropic.Mag.rootMark q9 _))) _ q65 :); have q67 := (Tropic.Mag.plus _ _ _ _
                                                                                                        (Tropic.Mag.plus _ _ _ _ q49 _ q54) _ q66 :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                        (Tropic.spot_intro q9 q18 10 q15 15 rfl rfl) _ _ (Tropic.spot_intro q9 q18 4 q6 15 rfl rfl) q23 q27 _ q67
                                                                                                        (@Tropic.checked q9 q18 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q68 q69) :)
                                                                                                      have q72 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q18 5 q5 15 rfl rfl) q71
                                                                                                      have q73 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q72
                                                                                                      have q76 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 _ _
                                                                                                        (@Tropic.spot_intro q9 q18 0 _ 15 rfl rfl) q13 _ (@Tropic.spot_intro q9 q18 1 q13 15 rfl rfl) q12 _
                                                                                                        (Tropic.spot_intro q9 q18 2 q12 15 rfl rfl) (@Tropic.Op.subRow q9 q12 q13)))
                                                                                                      have q77 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q13)
                                                                                                      have q78 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q9 q18 1 q13 15 rfl rfl) q77
                                                                                                      have q79 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q9 q18 0 _ 15 rfl rfl) (Tropic.Op.maxY q9 q11 q13)
                                                                                                      have q80 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q78 (Tropic.Pack.spot (Nat.pow 15 0)) q79
                                                                                                      have q82 := fun (q75 : ¬Tropic.Good q9 true false q12) => Tropic.Lin.finish q9 q18 true q12 false (Tropic.Pack.spot (Nat.pow 15 2))
                                                                                                        (Tropic.spot_intro q9 q18 2 q12 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                        (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus
                                                                                                        (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Lin.plus _ _ _ _ _ q76 _ q80) 0
                                                                                                        (@Tropic.checked q9 q18 _ 15 rfl rfl) q75
                                                                                                      have q84 := fun (q74 : Tropic.Promo q9 false q6 q12) => Tropic.Step.promo_sign _ _ _ _ q74 (Classical.byContradiction q82)
                                                                                                      have q85 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q18 2 q12 15 rfl rfl) q84
                                                                                                      have q90 := fun (q88 : Tropic.Good q9 true true q6) => have q89 := (Tropic.Step.sign_zero q9 q6 (@And.left _ _ w) q88 :);
                                                                                                        (Tropic.Step.cmp_z _ _ _ _ q23 q89 :)
                                                                                                      have q92 := fun (q7 : ¬Tropic.Cmp q9 q10 q6 (Tropic.Op.sub q9 q12 q11)) => have q86 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                        (@Tropic.spot_intro q9 q18 6 _ 15 rfl rfl) q7 :); have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 2)) q85
                                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q86 :);
                                                                                                        (Tropic.Lin.finish q9 q18 true q6 true (Tropic.Pack.spot (Nat.pow 15 4)) (@Tropic.spot_intro q9 _ 4 q6 15 rfl rfl) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                                                                                                           (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))
                                                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Lin.plus _ _ _ _ _ q73 _ q87) 0 (@Tropic.checked q9 q18 _ 15 rfl rfl) q90 :)
                                                                                                      have q93 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q92) (Tropic.Step.cmp_z _ _ _ _ q23)
                                                                                                      have q94 := Tropic.Step.of_zero _ (Tropic.Op.sub q9 q12 q13) true (Tropic.Op.maxComp q9 q11 q13 q93)
                                                                                                      have q95 := Tropic.spot_intro q9 q18 0 (Tropic.Op.sub q9 q12 q13) 15 rfl rfl
                                                                                                      have q96 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q13)
                                                                                                      have q97 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q9 q18 1 q13 15 rfl rfl) q96
                                                                                                      have q98 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q97 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                        (Nat.pow 15 0))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q95 q94)
                                                                                                      have q99 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.radd q9 q18 _ _ q95 q13 _ (Tropic.spot_intro q9 q18 1 q13 15 rfl rfl) q12 _
                                                                                                        (Tropic.spot_intro q9 q18 2 q12 15 rfl rfl) (@Tropic.Op.subRow q9 q12 q13))
                                                                                                      have q107 := fun (q1 : ¬AlmostLE q4 q5 q6) => have q102 := (fun (q101 : ¬Tropic.Cmp q9 q4 q15 q12) => q1 (@Iff.mpr _ _
                                                                                                        (@Iff.refl _) q101) :); have q105 := (fun (q100 : Tropic.Good q9 true true q12) => have q103 := (Tropic.Step.sign_zero _ _
                                                                                                        (Classical.byContradiction q82) q100 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q102) q27 q103 :) :);
                                                                                                        (Tropic.Lin.finish q9 q18 true q12 true (Tropic.Pack.spot (Nat.pow 15 2)) (@Tropic.spot_intro _ _ 2 _ 15 rfl rfl) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.spot (Nat.pow 15 0))))) (Tropic.Lin.plus _ _ _ _ _ q99 _ q98) 0 (@Tropic.checked q9 q18 _ 15 rfl rfl) q105 :)
                                                                                                      exact Classical.byContradiction q107)),
    ← Hom.image_comp,← Hom.image_comp,z.lo_ey h w]

/-- Lens binding length by saturation of `angle_bound` across intervals. -/
theorem dim_glaze :
    (z.glaze U s t p).dim = z.mass U * z.G.res (s.t * t.nu * p.log) := by
  rw [← Obj.Sub.leak_bot,Plates.glaze,Hom.leak_image,Hom.preimage_bot]
  refine u.exact_if_spread _ ?_ (fun b => b.angle_bound h)
  rw [Hom.ker,← Hom.leak_image,Obj.Sub.leak_bot,Hom.image_top,(z.lo_surj h).range,
    Obj.Sub.dim_top,z.dim_Lens_mass h]

end Sync

end OAI.NumberTheory.RankCircuits.Square
