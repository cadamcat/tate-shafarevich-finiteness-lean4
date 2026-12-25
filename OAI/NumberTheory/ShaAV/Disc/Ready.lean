-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.Disc.Solve
public import OAI.NumberTheory.ShaAV.Disc.Realize
public import OAI.NumberTheory.ShaAV.Disc.Estimates
public import OAI.NumberTheory.ShaAV.Analytic.Lipschitz

/-!
# Affine estimates from the solution
-/

public section

open OAI.NumberTheory.RankCircuits.EC (World)

namespace SAV.AV.Params

lemma disc_mem {ι : Type*} [Finite ι] {w : World} {x : ι → ℂ} {r : ℝ}
    (hx : w.sup x < r) : x ∈ w.disc (fun _ => r) :=
  fun i => (w.le_sup x i).trans_lt hx

namespace Budget

variable {X : AV} {p : X.Params} {s : p.System 0} {w : World} {C : ℝ}
  [SmoothKit] (h : Budget s w C)
include h

lemma origin_gauss (j) : w.Gauss (fun _ => solveRadius C) ((p.arc 0).coord j) (C ^ 2) :=
  arc_zero_aff p j ▸ h.gauss_aff j

lemma converges : p.Converges w (fun _ => solveRadius C) :=
  fun j => (h.origin_gauss j).converges

set_option maxRecDepth 20000 in
lemma ready : Ready s w C where
  toBudget := h
  zero := disc_at_zero ..
  ne ht := (h.converges.point (disc_mem ht)).1
  eval ht := h.converges.eval (disc_mem ht)
  analytic j := (h.converges.hasSeries j).analytic
  bound ht := w.sup_le (sq_nonneg _) fun j => by
    rw [(h.converges.point (disc_mem ht)).2 j]
    exact (h.origin_gauss j).bound _ (disc_mem ht)
  inverse {y} hy ha ht := by
    refine disc_eq hy fun j => ?_
    simpa only [arc_zero_aff, eval_zero, sub_zero] using
      (h.sum_aff hy (disc_mem ha) (by rw [eval_zero, sub_zero]; exact disc_mem ht) j).symm
  lip {u t} hu ht := by
    have hu' := disc_mem (h.relax hu)
    refine w.sup_le (by (set_option backward.isDefEq.respectTransparency false in
                         have q3 := @Finite.of_fintype (Fin (AV.g X)) (Fin.fintype (AV.g X))
                         have q4 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 9) (World.sup w
                           (u - t)))
                         have q5 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_odd OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 9) 4 rfl false
                         have q8 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C
                         have q9 := @Iff.mp (1 ≤ C) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                           (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C)) q8 (one h)
                         have q13 := fun (q1 : (¬0 ≤ C ^ 9 * World.sup w (u - t) :)) => have q7 := (fun (q2 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false C) =>
                           have q6 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ q4 _ false (Iff.mpr q5 q2) (@World.sup_nonneg w _ q3 (u - t)) :); (q1 q6 :) :);
                           have q10 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C true q9 q7 :);
                           have q11 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) q10 :);
                           (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q11 :)
                         exact Classical.byContradiction q13)) fun j => ?_
    rw [Pi.sub_apply, (h.converges.point hu').2 j,
      (h.converges.point (disc_mem (h.relax ht))).2 j]
    have ht' : w.sup t < solveRadius C / w.loss 2 := by (set_option backward.isDefEq.respectTransparency false in
                                                         let q2 := World.sup w t
                                                         let q3 := solveRadius C
                                                         have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                         let q5 := World.loss w 2
                                                         let q7 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit
                                                         have q8 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 100000 (Real.log
                                                           (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2))) (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 69314 q7)
                                                         let q9 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q5
                                                         let q10 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.div OAI.NumberTheory.RankCircuits.Mist.kit q3 q5
                                                         let q11 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                           (Real.log q3) (Real.log q9)) (Real.log q10)
                                                         let q12 := discRadius C
                                                         let q13 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q12) (Real.log q2)
                                                         let q14 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 100000 (Real.log
                                                           (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2))) (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 69314 q7)
                                                         let q15 := @OAI.NumberTheory.RankCircuits.Tropic.Basis.mk OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 9610692967)
                                                           (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 12) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
                                                           (nat_lit 5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 2)
                                                           (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 0) (fun (h : Nat) => Real.log q9)
                                                           (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 1) (fun (h : Nat) => Real.log q5) fun (h : Nat) =>
                                                           OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 3)
                                                           (fun (h : Nat) => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 4) (fun (h : Nat) =>
                                                           OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q9)) fun (h : Nat) => q11)))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 8) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
                                                           (nat_lit 6) (fun (h : Nat) => Real.log q10) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 7) (fun (h : Nat) =>
                                                           OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log q2)) fun (h : Nat) => Real.log q2))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 10) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
                                                           (nat_lit 9) (fun (h : Nat) => q13) fun (h : Nat) => Real.log q12) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 11) (fun (h : Nat) =>
                                                           OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log C)) fun (h : Nat) => Real.log C))))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 19) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
                                                           (nat_lit 15) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 13) (fun (h : Nat) => Real.log
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C (nat_lit 5))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
                                                           (nat_lit 14) (fun (h : Nat) => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C (nat_lit 5)))) fun (h : Nat) =>
                                                           OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q7)))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 17) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
                                                           (nat_lit 16) (fun (h : Nat) => Real.log q7) fun (h : Nat) => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C (nat_lit 20)))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 18) (fun (h : Nat) => Real.log
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C
                                                           (nat_lit 20)))) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Mist.Rule.scale (nat_lit 100000) (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat (nat_lit 2))))))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 22) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
                                                           (nat_lit 20) (fun (h : Nat) => Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat (nat_lit 2))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
                                                           (nat_lit 21) (fun (h : Nat) => OAI.NumberTheory.RankCircuits.Mist.Rule.scale (nat_lit 69314) q7) fun (h : Nat) => q7))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 24) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
                                                           (nat_lit 23) (fun (h : Nat) => q14) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Mist.Rule.scale (nat_lit 69315) q7)
                                                           (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 25) (fun (h : Nat) =>
                                                           OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Mist.Rule.scale (nat_lit 100000) (Real.log
                                                           (OAI.NumberTheory.RankCircuits.Mist.Rule.nat (nat_lit 2)))) (OAI.NumberTheory.RankCircuits.Mist.Rule.scale (nat_lit 69315) q7)) fun (h : Nat) =>
                                                           OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat (nat_lit 2))))))))
                                                         have q16 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q15 23 q14 9610692967 rfl rfl
                                                         have q17 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q15 21 (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 69314 q7) 9610692967 rfl rfl
                                                         have q18 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q15 19 (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 100000 (Real.log
                                                           (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2))) 9610692967 rfl rfl
                                                         have q19 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q16 _ _ q17 _ _ q18 q8
                                                         have q20 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q19
                                                         have q21 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q20 69315
                                                         have q22 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _
                                                           (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 21 _ 9610692967 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 22 _ 9610692967 rfl rfl) 1 69314
                                                           (@OAI.NumberTheory.RankCircuits.Mist.Rule.scale_row _ 69314)) 69315) _ q21
                                                         have q23 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _
                                                           (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 19 _ 9610692967 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 20 _ 9610692967 rfl rfl) 1 100000
                                                           (@OAI.NumberTheory.RankCircuits.Mist.Rule.scale_row _ 100000))) _ q22
                                                         have q24 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q15 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q15 _ _
                                                           (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q15 24 _ 9610692967 rfl rfl) q7 _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q15 22 q7 9610692967 rfl rfl) 1 69315
                                                           (@OAI.NumberTheory.RankCircuits.Mist.Rule.scale_row q7 69315))) 69314
                                                         have q25 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q15 24 (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 69315 q7) 9610692967 rfl rfl
                                                         have q26 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 100000 (Real.log
                                                           (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2))) (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 69315 q7)
                                                         have q27 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q15 25 _ 9610692967 rfl rfl) _ _ q25 _ _ q18 q26
                                                         have q28 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q27 69314
                                                         have q29 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q24 _ q28
                                                         have q30 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q15 20 (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2)) 9610692967 rfl rfl
                                                         have q31 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q15 1 (Real.log q5) 9610692967 rfl rfl
                                                         have q32 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2))
                                                         have q33 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q15 26 _ 9610692967 rfl rfl) _ _ q30 _ _ q31 q32
                                                         have q34 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q33
                                                         have q35 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q34 100000
                                                         have q36 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q15 16 (Real.log q7) 9610692967 rfl rfl
                                                         have q37 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q7)
                                                         have q38 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q15 15 _ 9610692967 rfl rfl) _ _ q36 _ _ q31 q37
                                                         have q39 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q38 100000
                                                         have q40 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q35 _ q39
                                                         have q41 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q29 _ q40
                                                         have q42 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q23 _ q41
                                                         have q43 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q14 _ q42
                                                         have q44 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q14 true _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q15 25 _ 9610692967 rfl rfl)
                                                           (@OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ OAI.NumberTheory.RankCircuits.Mist.Rule.log_two_upper)
                                                         have q45 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                           (Nat.pow 9610692967 25))) q44 69314
                                                         have q46 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q43 _ q45
                                                         have q47 := OAI.NumberTheory.RankCircuits.Tropic.Op.eqSub OAI.NumberTheory.RankCircuits.Mist.kit q5 (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2)
                                                         have q49 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q15 9 q13 9610692967 rfl rfl
                                                         have q50 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q15 0 (Real.log q9) 9610692967 rfl rfl
                                                         have q51 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q15 2
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) 9610692967 rfl rfl
                                                         have q52 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q5
                                                         have q53 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q50 _ _ q31 _ _ q51 q52
                                                         have q54 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q15 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q15 _ _
                                                           (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q15 3 _ 9610692967 rfl rfl) _ _ q50 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q15 4 _ 9610692967 rfl rfl) rfl)) _
                                                           (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q15 q11 _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q15 5 q11 9610692967 rfl rfl) _ _
                                                           (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q15 6 _ 9610692967 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q15 4 _ 9610692967 rfl rfl)
                                                           (@OAI.NumberTheory.RankCircuits.Tropic.Op.subRow _ _ _))
                                                         have q55 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q53 _ q54
                                                         have q56 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q15 8 (Real.log q2) 9610692967 rfl rfl
                                                         have q57 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q15 10 (Real.log q12) 9610692967 rfl rfl
                                                         have q58 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q12) (Real.log q2)
                                                         have q59 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q49 _ _ q56 _ _ q57 q58
                                                         have q60 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q59
                                                         have q61 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q15 12 (Real.log C) 9610692967 rfl rfl
                                                         have q62 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log C)
                                                         have q63 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q15 11 _ 9610692967 rfl rfl) _ _ q61 _ _ q31 q62
                                                         have q64 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q63 15
                                                         have q65 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q60 _ q64
                                                         have q66 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q15 7
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log q2)) 9610692967 rfl rfl
                                                         have q67 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q15 6 (Real.log q10) 9610692967 rfl rfl
                                                         have q68 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log q2)
                                                         have q69 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q66 _ _ q56 _ _ q67 q68
                                                         have q70 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q69 _ q65
                                                         have q71 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q55 _ q70
                                                         have q72 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q15 14 (Real.log
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))) 9610692967 rfl rfl
                                                         have q73 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q15 13 (Real.log
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) 9610692967 rfl rfl
                                                         have q74 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)
                                                         have q75 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q72 _ _ q73 _ _ q51 q74
                                                         have q76 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q15 3 (Real.log q3) 9610692967 rfl rfl
                                                         have q77 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_log _ _ (solveRadius_eq C)
                                                         have q78 := OAI.NumberTheory.RankCircuits.Tropic.Lin.req _ _ _ _ q76 _ _ q72 q77
                                                         have q79 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q75 _ q78
                                                         have q80 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q15 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q15 _ _
                                                           (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q15 13 _ 9610692967 rfl rfl) _ _ q61 1 5 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 5))) _ q79
                                                         have q81 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q15 18 (Real.log
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))) 9610692967 rfl rfl
                                                         have q82 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_log _ _ (discRadius_eq C)
                                                         have q83 := OAI.NumberTheory.RankCircuits.Tropic.Lin.req _ _ _ _ q57 _ _ q81 q82
                                                         have q84 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q83
                                                         have q85 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q15 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q15 _ _
                                                           (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q15 18 _ 9610692967 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q15 17 _ 9610692967 rfl rfl) _ _ q51
                                                           (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv _))) _ q84
                                                         have q86 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ q15 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ q15 _
                                                           (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q15 _ q38) 14) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q15 _ _
                                                           (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q15 17 _ 9610692967 rfl rfl) _ _ q61 1 20 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 20))) _ q85
                                                         have q87 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q80 _ q86
                                                         have q88 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q71 _ q87
                                                         have q89 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q13 _ q88
                                                         have q90 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                                         have q91 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ false q90
                                                         have q92 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q13 _ _ _ q51 q91
                                                         have q93 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q15 5 q11 9610692967 rfl rfl
                                                         have q94 := OAI.NumberTheory.RankCircuits.Tropic.Op.divRow OAI.NumberTheory.RankCircuits.Mist.kit q3 q5
                                                         have q97 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit q2 q12
                                                         have q98 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q12 q2
                                                         have q100 := fun (q96 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q12 q2)) => have q99 := (@Iff.mpr _
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q12 q2)) q98 q96 :); (Iff.mp q97 ht q99 :)
                                                         have q101 := @Finite.of_fintype (Fin (AV.g X)) (Fin.fintype (AV.g X))
                                                         have q102 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ true (discRadius_eq C)
                                                         have q103 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))
                                                         have q104 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ q103 true true
                                                         have q105 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit C
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20) 19 rfl
                                                         have q106 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit C
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5) 4 rfl
                                                         have q107 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))
                                                         have q108 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ q107 false false
                                                         have q109 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ q107 true false
                                                         have q110 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_odd OAI.NumberTheory.RankCircuits.Mist.kit C
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5) 2 rfl false
                                                         have q111 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ true (solveRadius_eq C)
                                                         have q122 := OAI.NumberTheory.RankCircuits.Tropic.Op.eqSub OAI.NumberTheory.RankCircuits.Mist.kit q5 q7
                                                         let q124 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q5 q7
                                                         have q127 := OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one OAI.NumberTheory.RankCircuits.Mist.kit
                                                         have q128 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q5 q9 rfl true true
                                                         have q138 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q10 q2
                                                         have q140 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit q2 q10
                                                         have q144 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q5 q9 rfl true false
                                                         have q148 := fun (q145 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q7) =>
                                                           have q146 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q145 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q146 :)
                                                         have q150 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ false (solveRadius_eq C)
                                                         have q159 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q5 C
                                                         have q160 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q5 C)) q159 (two h)
                                                         have q165 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q7) false Real.log_one
                                                         have q166 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q13 _ _ _ q36 q165
                                                         have q167 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 16)) q166 14
                                                         have q168 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q15 15
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q7)) 9610692967 rfl rfl
                                                         have q189 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q7) true Real.log_one
                                                         have q190 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q14 _ _ _ q36 q189
                                                         have q191 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                           (Nat.pow 9610692967 16))) q190 100000
                                                         have q195 := OAI.NumberTheory.RankCircuits.Mist.Rule.pos_nat 0
                                                         have q209 := fun (q206 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2)) =>
                                                           have q207 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q206 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.pos_nat _ q207 :)
                                                         have q258 := fun (q1 : ¬q2 < q3 / q5) => have q141 := (fun (q139 : ¬OAI.NumberTheory.RankCircuits.Tropic.Op.le OAI.NumberTheory.RankCircuits.Mist.kit q10 q2) => q1
                                                           (Iff.mpr q140 q139) :); have q142 := (@Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q10 q2)) q138 (Classical.byContradiction q141) :); have q244 := (fun
                                                           (q6 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false C) => have q120 := (fun
                                                           (q95 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q3) =>
                                                           have q112 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q3 true q95 :); have q113 := (@Iff.mp
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q3)
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))) q111 q112 :); have q114 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _
                                                           (Iff.mpr q109 (Iff.mpr q110 q6)) q113 :); have q115 := (@Iff.mp (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q106 (Iff.mp q108 q114) :); have q116 := (@Iff.mpr
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q105 q115 :);
                                                           have q117 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ true q116 :); have q118 := (@Iff.mpr
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q12)
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))) q102 (Iff.mpr q104 q117) :);
                                                           (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q12 q2 false q100 (@World.sup_nonneg w _ q101 t) q118 :) :); have q151 := (@Iff.mpr
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q3)
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))) q150 (Iff.mpr q109 (Iff.mpr q110 q6)) :); have q183 := (fun
                                                           (q48 : ¬(q5 = 2 ∧ ¬OAI.NumberTheory.RankCircuits.Mist.Ultra (World.v w))) => have q123 := (And.left (@OAI.NumberTheory.RankCircuits.Tropic.Op.orElim _ _
                                                           (@World.loss_cases w _) q48) :); have q125 := (@Iff.mp (q5 = 1) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q124) q122 q123 :);
                                                           have q126 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q124 false q125 :); have q131 := (fun
                                                           (q121 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q9) =>
                                                           have q129 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q9 true q121 :);
                                                           (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q5 q7 false q126 q127 (Iff.mp q128 q129) :) :);
                                                           have q132 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q3 q9 q10 q94 q120 q131 :);
                                                           have q133 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ q94 q132 :);
                                                           have q134 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q11 true q133 :);
                                                           have q135 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q13 _ _ _ q93 q134 :); have q136 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 2)) q92 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                           (Nat.pow 9610692967 5))) q135 :); have q137 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q89 _ q136 :);
                                                           have q149 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q5 q7 false q126 (Classical.byContradiction q148) :);
                                                           have q152 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q10 q94 _ _ q151 (Iff.mpr q144 q149) :); have q155 := (fun
                                                           (q143 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q10) =>
                                                           have q153 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q152 q143 :);
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q3 q9 q10 q94 q120 q131 q153 :) :);
                                                           have q156 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q10 q2 false q142 q155 :);
                                                           have q157 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q13 true _ _ q66 q156 :);
                                                           have q158 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q5 q7 false q126 q127 :); have q161 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q5 C false q160 q158 :);
                                                           have q162 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q13 true _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q15 11 _ 9610692967 rfl rfl) q161 :);
                                                           have q163 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                           (Nat.pow 9610692967 11))) q162 15 :); have q164 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 7))) q157 _ q163 :); have q169 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_eq _ _ q125 :);
                                                           have q170 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q7)) false q169 :);
                                                           have q171 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q13 _ _ _ q168 q170 :); have q172 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 15)) q171 14 :); have q173 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q167 _ q172 :);
                                                           have q174 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q164 _ q173 :); have q175 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q137 _ q174 :);
                                                           have q180 := (fun (q176 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q2) =>
                                                           have q177 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q10 q2 true q142 q176 :); have q178 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q152 q177 :);
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q3 q9 q10 q94 q120 q131 q178 :) :);
                                                           have q181 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q12 q2 false q100 q180 :);
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q15 true q13 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 9)) q49
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 0)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                           (Nat.pow 9610692967 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 2))))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 3)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                           (Nat.pow 9610692967 0))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 4)))))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 5))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 6))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                           (Nat.pow 9610692967 4)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 7)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 8)))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 6)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 9)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 8)))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 10))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 11))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 12))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                           (Nat.pow 9610692967 1)))) 15)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 13)) 1)
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 12)) 5))))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 14)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 13)))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 3)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                           (Nat.pow 9610692967 14)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 15)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 16)))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 1))))) 14) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 17)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 12)) 20)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 18)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 17)))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 2))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 10)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 18))))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                           (Nat.pow 9610692967 2)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 5)))))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 7))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 11))) 15)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 16)) 14) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                           (Nat.pow 9610692967 15)) 14)))) q175 0 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q15 _ 9610692967 rfl rfl) q181 :) :); have q184 := (@Iff.mp (q5 = 2)
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q5
                                                           (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2))) q47 (And.left (Classical.byContradiction q183)) :); have q185 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_eq _ _ q184 :);
                                                           have q186 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2))) false q185 :);
                                                           have q187 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q15 26 _ 9610692967 rfl rfl) q186 :);
                                                           have q188 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 26)) q187 100000 :);
                                                           have q194 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ false q184 :); have q198 := (fun
                                                           (q193 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q9) =>
                                                           have q196 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q9 true q193 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q5
                                                           (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2) false q194 q195 (Iff.mp q128 q196) :) :);
                                                           have q199 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q3 q9 q10 q94 q120 q198 :);
                                                           have q200 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ q94 q199 :);
                                                           have q201 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q11 true q200 :);
                                                           have q202 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q13 _ _ _ q93 q201 :); have q203 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 2)) q92 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                           (Nat.pow 9610692967 5))) q202 :); have q204 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q89 _ q203 :);
                                                           have q210 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q5 (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2) false q194 (Classical.byContradiction q209) :);
                                                           have q211 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q10 q94 _ _ q151 (Iff.mpr q144 q210) :); have q214 := (fun
                                                           (q205 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q10) =>
                                                           have q212 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q211 q205 :);
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q3 q9 q10 q94 q120 q198 q212 :) :);
                                                           have q215 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q10 q2 false q142 q214 :);
                                                           have q216 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q13 true _ _ q66 q215 :); have q217 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q5
                                                           (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2) false q194 q195 :); have q218 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q5 C false q160 q217 :);
                                                           have q219 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q13 true _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q15 11 _ 9610692967 rfl rfl) q218 :);
                                                           have q220 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                           (Nat.pow 9610692967 11))) q219 15 :); have q221 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 7))) q216 _ q220 :); have q232 := (fun
                                                           (q228 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q2) =>
                                                           have q229 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q10 q2 true q142 q228 :); have q230 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q211 q229 :);
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q3 q9 q10 q94 q120 q198 q230 :) :);
                                                           have q233 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q12 q2 false q100 q232 :); have q235 := (fun
                                                           (q192 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q124) =>
                                                           have q222 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_l q5 q7 false q192 q127 :);
                                                           have q223 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q13 false _ _ q168 q222 :); have q224 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 15)) q223 14 :); have q225 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q167 _ q224 :);
                                                           have q226 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q221 _ q225 :); have q227 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q204 _ q226 :);
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q15 true q13 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 9)) q49
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 0)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                           (Nat.pow 9610692967 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 2))))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 3)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                           (Nat.pow 9610692967 0))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 4)))))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 5))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 6))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                           (Nat.pow 9610692967 4)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 7)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 8)))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 6)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 9)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 8)))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 10))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 11))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 12))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                           (Nat.pow 9610692967 1)))) 15)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 13)) 1)
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 12)) 5))))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 14)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 13)))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 3)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                           (Nat.pow 9610692967 14)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 15)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 16)))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 1))))) 14) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 17)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 12)) 20)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 18)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 17)))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 2))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 10)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 18))))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                           (Nat.pow 9610692967 2)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 5)))))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 7))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 11))) 15)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 16)) 14) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                           (Nat.pow 9610692967 15)) 14)))) q227 0 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q15 _ 9610692967 rfl rfl) q233 :) :);
                                                           have q236 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q235 :); have q237 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q5 q7 false q236 q217 :);
                                                           have q238 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q14 true _ _ q168 q237 :); have q239 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 15))) q238 100000 :);
                                                           have q240 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q191 _ q239 :); have q241 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q188 _ q240 :);
                                                           have q242 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q46 _ q241 :);
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q15 true q14 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 23))
                                                           (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 23 _ 9610692967 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 19)) 1)
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 20)) 100000))))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 21)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 22)) 69314))) 69315)
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 23)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                           (Nat.pow 9610692967 21))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 19))))) 69315)))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 24)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 22)) 69315)))) 69314) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 25))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 24))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                           (Nat.pow 9610692967 19)))) 69314)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 26))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 20))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                           (Nat.pow 9610692967 1))))) 100000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 15)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 16)))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 1)))) 100000)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 25))) 69314)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 26)) 100000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610692967 16))) 100000)
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                           (Nat.pow 9610692967 15))) 100000)))) q242 69314
                                                           (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q15 _ 9610692967 rfl rfl) OAI.NumberTheory.RankCircuits.Mist.Rule.log_two_lower :) :); have q249 := (fun
                                                           (q247 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q9) => OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q5 C true q160 q244
                                                           (@Iff.mp _ _ q144 q247) :); have q250 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q249 :); have q252 := (fun
                                                           (q245 : q5 = 2 ∧ ¬OAI.NumberTheory.RankCircuits.Mist.Ultra (World.v w)) => have q246 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ false (@Iff.mp _ _ q47
                                                           (@And.left _ _ q245)) :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q5 (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2) false q246 q195 (Iff.mp q128 q250) :) :);
                                                           have q253 := (OAI.NumberTheory.RankCircuits.Tropic.Op.orElim _ _ (World.loss_cases w 2) q252 :); have q254 := (@Iff.mp (q5 = 1)
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q124) q122 (And.left q253) :);
                                                           have q255 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q124 false q254 :);
                                                           have q256 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q5 q7 false q255 (Classical.byContradiction q148) :);
                                                           (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q5 C true q160 q244 q256 :)
                                                         exact Classical.byContradiction q258)
    have hl : 0 ≤ w.sup (u - t) / solveRadius C := by (set_option backward.isDefEq.respectTransparency false in
                                                       let q2 := World.sup w (u - t)
                                                       let q3 := solveRadius C
                                                       have q5 := OAI.NumberTheory.RankCircuits.Tropic.Op.divRow OAI.NumberTheory.RankCircuits.Mist.kit q2 q3
                                                       have q6 := @Finite.of_fintype (Fin (AV.g X)) (Fin.fintype (AV.g X))
                                                       have q7 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q3
                                                         (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3) rfl true false
                                                       have q8 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ false (solveRadius_eq C)
                                                       have q9 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                                                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))
                                                       have q10 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ q9 true false
                                                       have q11 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_odd OAI.NumberTheory.RankCircuits.Mist.kit C
                                                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5) 2 rfl false
                                                       have q15 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C
                                                       have q16 := @Iff.mp (1 ≤ C) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                                         (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C)) q15
                                                         (one h)
                                                       have q20 := fun (q1 : ¬0 ≤ q2 / q3) => have q14 := (fun (q4 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false C) => have q12 := (@Iff.mpr
                                                         (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q3)
                                                         (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                                                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))) q8 (Iff.mpr q10 (Iff.mpr q11 q4)) :);
                                                         have q13 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ q2 _ (OAI.NumberTheory.RankCircuits.Tropic.Op.div OAI.NumberTheory.RankCircuits.Mist.kit q2 q3) q5 false _
                                                         (@World.sup_nonneg w _ q6 (u - t)) (Iff.mpr q7 q12) :); (q1 q13 :) :); have q17 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np
                                                         (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C true q16 q14 :);
                                                         have q18 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover OAI.NumberTheory.RankCircuits.Mist.kit
                                                         (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) q17 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q18 :)
                                                       exact Classical.byContradiction q20)
    refine ((h.origin_gauss j).lipschitz hu' (disc_mem ht') hl ?_).trans ?_
    · intro i
      rw [div_mul_cancel₀ _ h.solve_pos.ne']
      exact w.le_sup (u - t) i
    · (set_option backward.isDefEq.respectTransparency false in
       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
       let q3 := World.loss w 4
       let q4 := World.sup w (u - t)
       let q5 := solveRadius C
       have q6 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 2
       let q7 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2
       let q8 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q3 q7
       let q9 := Real.log q8
       let q10 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q5
       let q11 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.div OAI.NumberTheory.RankCircuits.Mist.kit q4 q5
       let q12 := Real.log q11
       let q13 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q8 q11
       let q14 := Real.log q13
       let q15 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 9
       let q16 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q15 q4
       let q17 := Real.log q16
       let q18 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q14 q17
       have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
       let q20 := World.loss w 8
       let q21 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit
       let q22 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 100000 (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2)))
         (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 69314 q21)
       let q23 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 4))
       let q24 := @OAI.NumberTheory.RankCircuits.Tropic.Basis.mk OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 9612042967) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 18)
         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 8) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 3)
         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 1) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 0) (fun (h : Nat) => Real.log q7) fun
         (h : Nat) => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 2) (fun (h : Nat) => Real.log q3) fun (h : Nat) =>
         OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q7))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 5)
         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 4) (fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
         (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q7)) q9) fun (h : Nat) => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 6)
         (fun (h : Nat) => Real.log q10) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 7) (fun (h : Nat) => Real.log q5) fun (h : Nat) =>
         OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 13)
         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 10) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 9) (fun (h : Nat) => Real.log q4) fun
         (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) (Real.log q10)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 11) (fun
         (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) (Real.log q10)) q12)
         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 12) (fun (h : Nat) => q12) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 q12)))
         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 15) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 14) (fun (h : Nat) =>
         OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 q12) q14) fun (h : Nat) => q14)
         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 16) (fun (h : Nat) => Real.log q15) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 17) (fun
         (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q15) (Real.log q4)) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
         (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q15) (Real.log q4)) q17))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 28)
         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 23) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 20)
         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 19) (fun (h : Nat) => q17) fun (h : Nat) => q18) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
         (nat_lit 21) (fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q20) (Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
         (nat_lit 22) (fun (h : Nat) => Real.log q20) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q21))))
         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 25) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 24) (fun (h : Nat) => Real.log q21) fun
         (h : Nat) => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C (nat_lit 5))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 26) (fun
         (h : Nat) => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C (nat_lit 5))))
         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 27) (fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q20) (Real.log q21)) fun
         (h : Nat) => OAI.NumberTheory.RankCircuits.Mist.Rule.scale (nat_lit 100000) (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat (nat_lit 2))))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
         (nat_lit 33) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 30) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 29) (fun (h : Nat) => Real.log
         (OAI.NumberTheory.RankCircuits.Mist.Rule.nat (nat_lit 2))) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Mist.Rule.scale (nat_lit 69314) q21) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
         (nat_lit 31) (fun (h : Nat) => q21) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 32) (fun (h : Nat) => q22) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Mist.Rule.scale
         (nat_lit 69315) q21))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 35) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 34) (fun (h : Nat) =>
         OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Mist.Rule.scale (nat_lit 100000) (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat (nat_lit 2))))
         (OAI.NumberTheory.RankCircuits.Mist.Rule.scale (nat_lit 69315) q21)) fun (h : Nat) => Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat (nat_lit 4)))
         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 36) (fun (h : Nat) => q23) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 37) (fun (h : Nat) =>
         Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat (nat_lit 8))) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q20) (Real.log
         (OAI.NumberTheory.RankCircuits.Mist.Rule.nat (nat_lit 8)))))))))
       have q25 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q24 0 (Real.log q7) 9612042967 rfl rfl
       have q26 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q24 1 (Real.log C) 9612042967 rfl rfl
       have q27 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ q25 _ _ q26 _ _ q6
       have q28 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q27
       have q29 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q28 25000
       have q30 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q24 5 q9 9612042967 rfl rfl
       have q31 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q24 4 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
         (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q7)) q9) 9612042967 rfl rfl
       have q32 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q24 3 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3)
         (Real.log q7)) 9612042967 rfl rfl
       have q33 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q7)) q9
       have q34 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q31 _ _ q30 _ _ q32 q33
       have q35 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q34
       have q36 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q35 25000
       have q37 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ q24 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q24 _ _
         (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 2 _ 9612042967 rfl rfl) _ _ q25 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 3 _ 9612042967 rfl rfl) rfl) 25000) _ q36
       have q38 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q29 _ q37
       have q39 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q24 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q24 _ _
         (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 6 _ 9612042967 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 7 _ 9612042967 rfl rfl) _ _
         (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 8 _ 9612042967 rfl rfl) (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q5))) 25000
       have q40 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q24 12 q12 9612042967 rfl rfl
       have q41 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q24 11 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
         (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) (Real.log q10)) q12) 9612042967 rfl rfl
       have q42 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q24 10 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4)
         (Real.log q10)) 9612042967 rfl rfl
       have q43 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) (Real.log q10)) q12
       have q44 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q41 _ _ q40 _ _ q42 q43
       have q45 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q44
       have q46 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q45 25000
       have q47 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ q24 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q24 _ _
         (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 9 _ 9612042967 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 6 _ 9612042967 rfl rfl) _ _
         (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 10 _ 9612042967 rfl rfl) rfl) 25000) _ q46
       have q48 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q39 _ q47
       have q49 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q38 _ q48
       have q50 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q24 15 q14 9612042967 rfl rfl
       have q51 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q24 14 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
         (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 q12) q14) 9612042967 rfl rfl
       have q52 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q24 13 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 q12) 9612042967 rfl rfl
       have q53 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 q12) q14
       have q54 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q51 _ _ q50 _ _ q52 q53
       have q55 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q54
       have q56 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q55 25000
       have q57 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q56 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ q24 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q24 _ _
         (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 16 _ 9612042967 rfl rfl) _ _ q26 1 9 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 9)) 25000)
       have q58 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ q24 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q24 q9 _ q30 q12 _ q40 _ _
         (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 13 _ 9612042967 rfl rfl) rfl) 25000) _ q57
       have q59 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q24 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q24 _ _
         (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 16 _ 9612042967 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 9 _ 9612042967 rfl rfl) _ _
         (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 17 _ 9612042967 rfl rfl) rfl)) 25000
       have q60 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q24 20 q18 9612042967 rfl rfl
       have q61 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q24 19 q17 9612042967 rfl rfl
       have q62 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q14 q17
       have q63 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q60 _ _ q61 _ _ q50 q62
       have q64 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q63
       have q65 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q64 25000
       have q66 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q24 18 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
         (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q15) (Real.log q4)) q17) 9612042967 rfl rfl
       have q67 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q24 17 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q15)
         (Real.log q4)) 9612042967 rfl rfl
       have q68 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q15) (Real.log q4)) q17
       have q69 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q66 _ _ q61 _ _ q67 q68
       have q70 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q69 25000
       have q71 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q70 _ q65
       have q72 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q59 _ q71
       have q73 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q58 _ q72
       have q74 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q49 _ q73
       have q75 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q24 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q24 _ _
         (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 28 _ 9612042967 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 29 _ 9612042967 rfl rfl) 1 100000
         (@OAI.NumberTheory.RankCircuits.Mist.Rule.scale_row _ 100000))) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ q24 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q24 _ _
         (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 30 _ 9612042967 rfl rfl) q21 _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 31 q21 9612042967 rfl rfl) 1 69314
         (@OAI.NumberTheory.RankCircuits.Mist.Rule.scale_row q21 69314)) 69315)
       have q76 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q24 22 (Real.log q20) 9612042967 rfl rfl
       have q77 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q20) (Real.log C)
       have q78 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 21 _ 9612042967 rfl rfl) _ _ q26 _ _ q76 q77
       have q79 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q78 50000
       have q80 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q79 _ q75
       have q81 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q24 32 q22 9612042967 rfl rfl
       have q82 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q24 30 (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 69314 q21) 9612042967 rfl rfl
       have q83 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q24 28 (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 100000 (Real.log
         (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2))) 9612042967 rfl rfl
       have q84 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 100000 (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2)))
         (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 69314 q21)
       have q85 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q81 _ _ q82 _ _ q83 q84
       have q86 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q85
       have q87 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q86 69315
       have q88 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q24 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q24 _ _
         (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 33 _ 9612042967 rfl rfl) q21 _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 31 q21 9612042967 rfl rfl) 1 69315
         (@OAI.NumberTheory.RankCircuits.Mist.Rule.scale_row q21 69315))) 69314
       have q89 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q24 33 (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 69315 q21) 9612042967 rfl rfl
       have q90 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 100000 (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2)))
         (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 69315 q21)
       have q91 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 34 _ 9612042967 rfl rfl) _ _ q89 _ _ q83 q90
       have q92 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q91 69314
       have q93 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q88 _ q92
       have q94 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q87 _ q93
       have q95 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q80 _ q94
       have q96 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q24 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q24 _ _
         (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 35 _ 9612042967 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 29 _ 9612042967 rfl rfl) 1 2
         (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_power 0 2))) 25000
       have q97 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q24 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q24 _ _
         (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 25 _ 9612042967 rfl rfl) _ _ q26 1 5 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 5))) 25000
       have q98 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q24 36 q23 9612042967 rfl rfl
       have q99 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q24 35 (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 4)) 9612042967 rfl rfl
       have q100 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q24 2 (Real.log q3) 9612042967 rfl rfl
       have q101 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 4))
       have q102 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q98 _ _ q99 _ _ q100 q101
       have q103 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q102 25000
       have q104 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q103 _ q97
       have q105 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q96 _ q104
       have q106 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q24 7 (Real.log q5) 9612042967 rfl rfl
       have q107 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q24 26 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))) 9612042967 rfl rfl
       have q108 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_log _ _ (solveRadius_eq C)
       have q109 := OAI.NumberTheory.RankCircuits.Tropic.Lin.req _ _ _ _ q106 _ _ q107 q108
       have q110 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q109 25000
       have q111 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ q24 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q24 _ _
         (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 26 _ 9612042967 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 25 _ 9612042967 rfl rfl) _ _
         (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 8 _ 9612042967 rfl rfl) (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv _)) 25000) _ q110
       have q112 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q24 37 (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 8)) 9612042967 rfl rfl
       have q113 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q20) (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 8))
       have q114 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 38 _ 9612042967 rfl rfl) _ _ q112 _ _ q76 q113
       have q115 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q114
       have q116 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q115 50000
       have q117 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ q24 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q24 _ _
         (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 37 _ 9612042967 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 29 _ 9612042967 rfl rfl) 1 3
         (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_power 0 3)) 50000) _ q116
       have q118 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q111 _ q117
       have q119 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q105 _ q118
       have q120 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q95 _ q119
       have q121 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q74 _ q120
       have q122 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q18 _ q121
       have q125 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q13 q16
       have q128 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_odd OAI.NumberTheory.RankCircuits.Mist.kit C q15 4 rfl false
       have q131 := OAI.NumberTheory.RankCircuits.Tropic.Op.eqSub OAI.NumberTheory.RankCircuits.Mist.kit q20 q21
       have q133 := OAI.NumberTheory.RankCircuits.Tropic.Op.eqSub OAI.NumberTheory.RankCircuits.Mist.kit q20 (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 8)
       have q139 := fun (q136 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 8)) =>
         have q137 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q136 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.pos_nat _ q137 :)
       have q148 := fun (q145 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q21) => have q146 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q145 :);
         (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q146 :)
       have q150 := fun (q130 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q20) => have q141 := (fun (q132 : q20 = 8 ∧ ¬OAI.NumberTheory.RankCircuits.Mist.Ultra (World.v w)) =>
         have q134 := (@Iff.mp (q20 = 8) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q20
         (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 8))) q133 (And.left q132) :); have q135 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ false q134 :); have q140 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q20
         (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 8) false q135 (Classical.byContradiction q139) :); (q130 q140 :) :); have q142 := (OAI.NumberTheory.RankCircuits.Tropic.Op.orElim _ _ (World.loss_cases w 8) q141 :);
         have q143 := (@Iff.mp (q20 = 1) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q20 q21)) q131
         (And.left q142) :); have q144 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ false q143 :); have q149 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q20 q21 false q144 (Classical.byContradiction q148) :);
         (q130 q149 :)
       have q151 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q20 C
       have q152 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q20 C)) q151 (eight h)
       have q154 := fun (q129 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false C) => OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q20 C true q152 q129 (Classical.byContradiction q150)
       have q155 := @Finite.of_fintype (Fin (AV.g X)) (Fin.fintype (AV.g X))
       have q156 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl _ false (Iff.mpr q128 (Classical.byContradiction q154)) (@World.sup_nonneg w _ q155 (u - t))
       have q166 := OAI.NumberTheory.RankCircuits.Tropic.Op.divRow OAI.NumberTheory.RankCircuits.Mist.kit q4 q5
       have q170 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_even OAI.NumberTheory.RankCircuits.Mist.kit C q7 1 rfl
       have q173 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit C q7 1 rfl
       have q174 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit C q15 8 rfl
       have q175 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_odd OAI.NumberTheory.RankCircuits.Mist.kit C q15 4 rfl true
       have q176 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_odd OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5) 2 rfl true
       have q177 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))
       have q178 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ q177 true true
       have q179 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ true (solveRadius_eq C)
       have q180 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q5 q10 rfl true true
       have q234 := Iff.refl (¬OAI.NumberTheory.RankCircuits.Mist.Ultra (World.v w))
       have q236 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q92 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ q24 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q24 _ _ q99 _ _
         (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 29 _ 9612042967 rfl rfl) 1 2 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_power 0 2)) 50000)
       have q237 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q24 _ q102) 50000
       have q238 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q24 24 (Real.log q21) 9612042967 rfl rfl
       have q239 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q21)
       have q240 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 23 _ 9612042967 rfl rfl) _ _ q238 _ _ q100 q239
       have q241 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q240 50000
       have q242 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q237 _ q241
       have q243 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q236 _ q242
       have q244 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ q24 _ q75 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ q24 _ q87 _ q88)) _ q243
       have q245 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q22 _ q244
       have q246 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q22 true _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 34 _ 9612042967 rfl rfl)
         (@OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ OAI.NumberTheory.RankCircuits.Mist.Rule.log_two_upper)
       have q247 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 34))) q246 69314
       have q248 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q245 _ q247
       have q249 := OAI.NumberTheory.RankCircuits.Tropic.Op.eqSub OAI.NumberTheory.RankCircuits.Mist.kit q3 (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 4)
       have q252 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q35 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q24 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q24 _ _
         (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 6 _ 9612042967 rfl rfl) _ _ q106 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 8 _ 9612042967 rfl rfl) (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q5)))
       have q253 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ q24 _ q28 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q24 _ _ q100 _ _ q25 _ _ q32 rfl)) _ q252
       have q254 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q24 q9 _ q30 q12 _ q40 _ _ q52 rfl) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ q24 _ q55 _
         (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q24 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 16 _ 9612042967 rfl rfl) _ _ q26 1 9 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 9)))
       have q255 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ q24 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q24 _ _
         (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 9 _ 9612042967 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 6 _ 9612042967 rfl rfl) _ _ q42 rfl) _ q45) _ q254
       have q256 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q253 _ q255
       have q257 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q24 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q24 _ _
         (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 16 _ 9612042967 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 9 _ 9612042967 rfl rfl) _ _ q67 rfl)) _ q69
       have q258 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q257 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ q24 _ q64 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ q24 _ q78 2))
       have q259 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q240 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q24 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q24 _ _
         (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 25 _ 9612042967 rfl rfl) _ _ q26 1 5 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 5)))
       have q260 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q24 25 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) 9612042967 rfl rfl
       have q261 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q24 8 (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) 9612042967 rfl rfl
       have q262 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)
       have q263 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q107 _ _ q260 _ _ q261 q262
       have q264 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q20) (Real.log q21)
       have q265 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 27 _ 9612042967 rfl rfl) _ _ q238 _ _ q76 q264
       have q266 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q265
       have q267 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q266 2
       have q268 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q109 _ q267
       have q269 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q263 _ q268
       have q270 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q259 _ q269
       have q271 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q258 _ q270
       have q272 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q256 _ q271
       have q273 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q18 _ q272
       have q278 := OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one OAI.NumberTheory.RankCircuits.Mist.kit
       have q284 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q21) false Real.log_one
       have q285 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q18 _ _ _ q238 q284
       have q286 := OAI.NumberTheory.RankCircuits.Tropic.Op.eqSub OAI.NumberTheory.RankCircuits.Mist.kit q3 q21
       have q292 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q5 q10 rfl true false
       have q293 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ false (solveRadius_eq C)
       have q294 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ q177 true false
       have q295 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_odd OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5) 2 rfl false
       have q296 := Iff.mpr q295 (@Iff.mp _ _ q128 (Iff.mpr q128 (Classical.byContradiction q154)))
       have q297 := @Iff.mpr (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q5) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false
         (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))) q293 (Iff.mpr q294 q296)
       have q298 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q4 q10 q11 q166 false false (@World.sup_nonneg w _ q155 (u - t)) (Iff.mpr q292 q297)
       have q327 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q21) true Real.log_one
       have q328 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q22 _ _ _ q238 q327
       have q329 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 24))) q328 50000
       have q342 := OAI.NumberTheory.RankCircuits.Mist.Rule.pos_nat 6
       have q350 := fun (q347 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q22) => have q348 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q347 :);
         (OAI.NumberTheory.RankCircuits.Mist.Rule.log_two_lower q348 :)
       have q351 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q18 _ _ _ q81 (Classical.byContradiction q350)
       have q352 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 32)) q351 69315
       have q354 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q18 true _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 34 _ 9612042967 rfl rfl)
         (@OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ OAI.NumberTheory.RankCircuits.Mist.Rule.log_two_upper)
       have q355 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 34))) q354 69314
       have q360 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q24 38 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q20) (Real.log
         (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 8))) 9612042967 rfl rfl
       have q370 := fun (q1 : (¬q3 * C ^ 2 * (q4 / q5) ≤ C ^ 9 * q4 :)) => have q127 := (fun (q124 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
         (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q13 q16)) => have q126 := (@Iff.mpr _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
         (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q13 q16)) q125 q124 :); (q1 q126 :) :); have q160 := (fun
         (q123 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q8) => have q157 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_left OAI.NumberTheory.RankCircuits.Mist.kit q8 q11 q13
         (@Eq.refl ℝ q13) q123 :); have q158 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q13 true q157 :);
         (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q13 q16 false q127 q156 q158 :) :); have q161 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q160 :);
         have q162 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
         (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q7)) q9) false q161 :); have q163 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q18 _ _ _ q31 q162 :);
         have q164 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 4)) q163 25000 :);
         have q165 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q122 _ q164 :); have q190 := (fun (q172 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q10) =>
         have q181 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q172 :); have q182 := (@Iff.mp (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q5)
         (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))) q179 (Iff.mp q180 q181) :); have q183 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ (Iff.mpr q128
         (Classical.byContradiction q154)) (Iff.mpr q175 (Iff.mp q176 (Iff.mp q178 q182))) :); have q184 := (@Iff.mp (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q15)
         (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q174 q183 :); have q185 := (@Iff.mpr (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q7)
         (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q173 q184 :);
         have q186 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_right OAI.NumberTheory.RankCircuits.Mist.kit q3 q7 q8 rfl q185 :);
         have q187 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_left OAI.NumberTheory.RankCircuits.Mist.kit q8 q11 q13 (@Eq.refl ℝ q13) q186 :);
         have q188 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q13 true q187 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q13 q16 false q127 q156 q188 :) :);
         have q191 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q4 q10 q11 q166 false false (@World.sup_nonneg w _ q155 (u - t)) (Classical.byContradiction q190) :); have q194 := (fun
         (q168 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q3) => have q169 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q168 :);
         have q171 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q3 q7 q8 rfl true false q169 q170 :);
         have q192 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl true false q171 q191 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q13 q16 false q127 q156 q192 :) :);
         have q195 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q3 q7 q8 (@Eq.refl ℝ q8) false false (Classical.byContradiction q194) q170 :); have q199 := (fun
         (q167 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q11) => have q196 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q11 true q167 :);
         have q197 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl false _ q195 q196 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q13 q16 false q127 q156 q197 :) :);
         have q200 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ q166 q199 :); have q201 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit
         (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) (Real.log q10)) q12) false q200 :);
         have q202 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q18 _ _ _ q41 q201 :); have q203 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
         (Nat.pow 9612042967 11)) q202 25000 :); have q207 := (fun (q204 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q13) =>
         have q205 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q13 true q204 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q13 q16 false q127 q156 q205 :) :);
         have q208 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q207 :); have q209 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit
         (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 q12) q14) false q208 :);
         have q210 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q18 _ _ _ q51 q209 :); have q211 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
         (Nat.pow 9612042967 14)) q210 25000 :); have q218 := (fun (q212 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q15) => have q213 := (@Iff.mpr
         (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q7) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q173 (@Iff.mp _ _ q174 q212) :);
         have q214 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_right OAI.NumberTheory.RankCircuits.Mist.kit q3 q7 q8 (@Eq.refl ℝ q8) q213 :);
         have q215 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_left OAI.NumberTheory.RankCircuits.Mist.kit q8 q11 q13 (@Eq.refl ℝ q13) q214 :);
         have q216 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q13 true q215 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q13 q16 false q127 q156 q216 :) :); have q224 := (fun
         (q219 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q4) => have q220 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q4 true q219 :);
         have q221 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q11 q166 _ _ q220 (Classical.byContradiction q190) :); have q222 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl false true q195 q221 :);
         (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q13 q16 false q127 q156 q222 :) :); have q225 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q15 q4 q16 (@Eq.refl ℝ q16) q218 q224 :);
         have q226 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q225 :); have q227 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit
         (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q15) (Real.log q4)) q17) true q226 :);
         have q228 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q18 _ _ _ q66 q227 :); have q229 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 18))) q228 25000 :); have q230 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q211 _ q229 :);
         have q231 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q203 _ q230 :); have q232 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q165 _ q231 :);
         have q274 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q273 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 4)) q163 :); have q275 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 11)) q202 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 14)) q210 :);
         have q276 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q274 _ q275 :); have q301 := (fun (q290 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q3) =>
         have q291 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q3 q7 q8 (@Eq.refl ℝ q8) true false q290 q170 :);
         have q299 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl true false q291 q298 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q13 q16 false q127 q156 q299 :) :); have q315 := (fun
         (q312 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q16) => have q313 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q156 q312 :);
         (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q15 q4 q16 (@Eq.refl ℝ q16) q218 q224 q313 :) :); have q316 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q13 q16 false q127 q315 :);
         have q336 := (fun (q235 : ¬(q3 = 4 ∧ ¬OAI.NumberTheory.RankCircuits.Mist.Ultra (World.v w))) => have q287 := (And.left (@OAI.NumberTheory.RankCircuits.Tropic.Op.orElim _ _ (@World.loss_cases w _) q235) :); have q288 := (@Iff.mp
         (q3 = 1) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q3 q21)) q286 q287 :);
         have q289 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ true q288 :); have q302 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q3 q21 false q289 q301 :);
         have q303 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q18 true _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 23 _ 9612042967 rfl rfl) q302 :); have q318 := (fun
         (q251 : ¬(q20 = 8 ∧ ¬OAI.NumberTheory.RankCircuits.Mist.Ultra (World.v w))) => have q277 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ false (@Iff.mp _ _ q131 (@And.left _ _
         (@OAI.NumberTheory.RankCircuits.Tropic.Op.orElim _ _ (World.loss_cases w 8) q251))) :); have q279 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q20 q21 false q277 q278 :);
         have q280 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q20 C false q152 q279 :); have q281 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q18 true _ _
         (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 21 _ 9612042967 rfl rfl) q280 :); have q282 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 21))) q281 2 :); have q283 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 18))) q228 _ q282 :); have q304 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_eq _ _ (@Iff.mp _ _ q131 (@And.left _ _
         (@OAI.NumberTheory.RankCircuits.Tropic.Op.orElim _ _ (World.loss_cases w 8) q251))) :); have q305 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit
         (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q20) (Real.log q21)) false q304 :); have q306 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q18 _ _ _
         (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 27 _ 9612042967 rfl rfl) q305 :); have q307 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
         (Nat.pow 9612042967 27)) q306 2 :); have q308 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
         (Nat.pow 9612042967 23))) q303 _ q307 :); have q309 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 24)) q285 _ q308 :);
         have q310 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q283 _ q309 :); have q311 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q276 _ q310 :);
         (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q24 true q18 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 20)) q60 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 0)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 1)) 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
         (Nat.pow 9612042967 2)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 0))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 3)))))
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 4)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 5))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 3))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 6)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 7))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 8))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 9)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 6)))
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 10)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 11)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 12)))
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 10)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 5)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 12)))
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 13)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 14)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
         (Nat.pow 9612042967 15))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 13))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 16)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 1)) 9))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 16))
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 9))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 17)))))
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 18)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
         (Nat.pow 9612042967 19))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 17))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 20))
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 19))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 15)))))
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 21))
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 22)))) 2)))
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 23)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 24))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 25)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
         (Nat.pow 9612042967 1)) 5))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
         (Nat.pow 9612042967 26)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 25))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 8))))
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 7)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 26)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 27)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 24)))
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 22))))) 2)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 4)))
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 11)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 14))))
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 18)))
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 21))) 2)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 24)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
         (Nat.pow 9612042967 23))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 27)) 2))))) q311 0
         (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q24 _ 9612042967 rfl rfl) q316 :) :); have q321 := (fun (q250 : ¬(q3 = 4 ∧ ¬OAI.NumberTheory.RankCircuits.Mist.Ultra (World.v w))) => have q319 := (And.right
         (@OAI.NumberTheory.RankCircuits.Tropic.Op.orElim _ _ (@World.loss_cases w _) q250) :); (Iff.mp q234 (And.right (Classical.byContradiction q318)) q319 :) :); have q322 := (@Iff.mp (q3 = 4)
         (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q3
         (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 4))) q249 (And.left (Classical.byContradiction q321)) :); have q323 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_eq _ _ q322 :);
         have q324 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q23 false q323 :); have q325 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q22 _ _ _ q98 q324 :);
         have q326 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 36)) q325 50000 :);
         have q330 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q22 true _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 23 _ 9612042967 rfl rfl) q302 :);
         have q331 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 23))) q330 50000 :);
         have q332 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q329 _ q331 :); have q333 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q326 _ q332 :);
         have q334 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q248 _ q333 :); (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q24 true q22 true
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 32)) q81 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 28)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 29)) 100000)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 30)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
         (Nat.pow 9612042967 31)) 69314))) 69315)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 32)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
         (Nat.pow 9612042967 30))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 28))))) 69315) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 33)) 1)
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 31)) 69315)))) 69314)))
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 34)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 33)))
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 28)))) 69314) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 35)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 29)) 2))) 50000)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 36)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
         (Nat.pow 9612042967 35))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 2))))) 50000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 23)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
         (Nat.pow 9612042967 24))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 2)))) 50000)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 34))) 69314)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 36)) 50000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 24))) 50000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
         (Nat.pow 9612042967 23))) 50000)))) q334 69314 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q24 _ 9612042967 rfl rfl) OAI.NumberTheory.RankCircuits.Mist.Rule.log_two_lower :) :); have q339 := (fun
         (q233 : ¬(q20 = 8 ∧ ¬OAI.NumberTheory.RankCircuits.Mist.Ultra (World.v w))) => have q337 := (And.right (@OAI.NumberTheory.RankCircuits.Tropic.Op.orElim _ _ (World.loss_cases w 8) q233) :); (Iff.mp q234 (And.right
         (Classical.byContradiction q336)) q337 :) :); have q340 := (@Iff.mp (q20 = 8) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false
         (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q20 (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 8))) q133 (And.left (Classical.byContradiction q339)) :);
         have q341 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ false q340 :); have q343 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q20 (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 8) false q341 q342 :);
         have q344 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q20 C false q152 q343 :); have q345 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q18 true _ _
         (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q24 21 _ 9612042967 rfl rfl) q344 :); have q346 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
         (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 21))) q345 50000 :); have q353 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q346 _ q352 :);
         have q356 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_eq _ _ (@Iff.mp _ _ q249 (@And.left _ _ (Classical.byContradiction q336))) :);
         have q357 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q23 true q356 :); have q358 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q18 _ _ _ q98 q357 :);
         have q359 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 36))) q358 25000 :);
         have q361 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_eq _ _ q340 :); have q362 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit
         (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q20) (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 8))) false q361 :);
         have q363 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q18 _ _ _ q360 q362 :); have q364 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
         (Nat.pow 9612042967 38)) q363 50000 :); have q365 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q359 _ q364 :); have q366 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q355 _ q365 :);
         have q367 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q353 _ q366 :); have q368 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q232 _ q367 :);
         (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q24 true q18 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 20))
            (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 20 _ 9612042967 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 0)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
            (Nat.pow 9612042967 1)) 2)))) 25000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 2)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 0)))
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 3)))) 25000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 4)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
            (Nat.pow 9612042967 5))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 3))))) 25000))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 6)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 7))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 8))))) 25000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 9)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 6)))
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 10)))) 25000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 11)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
            (Nat.pow 9612042967 12))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 10))))) 25000)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 5)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 12))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 13)))) 25000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 14)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
            (Nat.pow 9612042967 15))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 13))))) 25000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 16)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 1)) 9))) 25000))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 16)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 9))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 17))))) 25000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 18)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 19)))
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 17)))) 25000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 20)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
            (Nat.pow 9612042967 19))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 15))))) 25000))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 21)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 1)))
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 22)))) 50000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 28)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 29)) 100000)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 30)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 31)) 69314))) 69315))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 32)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 30))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 28))))) 69315) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 33)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 31)) 69315)))) 69314) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 34)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
            (Nat.pow 9612042967 33))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 28)))) 69314)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 35)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 29)) 2)))) 25000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 36)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
            (Nat.pow 9612042967 35))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 2)))) 25000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 25)) 1)
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 1)) 5)))) 25000)))
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 26)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 25)))
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 8)))) 25000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 7)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 26)))) 25000))
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 37)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
            (Nat.pow 9612042967 29)) 3))) 50000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 38)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 37)))
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 22))))) 50000)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 4)) 25000)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
            (Nat.pow 9612042967 11)) 25000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 14)) 25000)
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 18))) 25000)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 21))) 50000)
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 32)) 69315)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 34))) 69314) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
            (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9612042967 36))) 25000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
            (Nat.pow 9612042967 38)) 50000))))) q368 24999 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q24 _ 9612042967 rfl rfl) q316 :)
       exact Classical.byContradiction q370)

end Budget

end SAV.AV.Params
