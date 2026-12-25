-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Rebase.Spread
public import OAI.NumberTheory.RankCircuits.HX.BarSaturation
public import OAI.NumberTheory.RankCircuits.HX.BarProduct

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open OAI.NumberTheory.RankCircuits.HX.Obj VF

section
variable {G : Scale} {κ : Sig G} {C : HX G κ} [C.Rolls]
variable {X Y : C.Obj} {U D : X.Sub} {V : Y.Sub} {B k m : G.R}

theorem free_projected {p : X ⟶ₕ X} (h : p.Projector)
    (fu : U.Free B k) (i : p.image U ≤ U) (d : (p.image U).dim = B*m) :
    (p.image U).Free B m := by
  have e : U = p.image U ⊔ (Hom.id X - p).image U := by
    refine le_antisymm (h.le_sup_compl U) (sup_le i ?_)
    rw [Hom.image_le]; intro _ x hx
    rw [Hom.mem_preimage,Hom.sub_apply,Hom.id_apply]
    exact U.sub_mem hx (i (p.mem_image_of_mem hx))
  rw [e] at fu
  exact Sub.free_of_summand fu (h.inf_compl ..) d

theorem sub_saturation (f : X ⟶ₕ Y)
    (fd : D.Free B k) (fy : Y.Free B k)
    (fu : U.Free B m) (fv : V.Free B m) (ud : U ≤ D)
    {c} (cb : c < B) (j : Y.rollIm c ≤ f.image D)
    (i : f.image U ≤ V) :
    f.image U = V ⊓ f.image D := by
  have h : D.inc.image (D.inc.preimage U) = U := by
    rw [Hom.image_preimage,D.inc_range]; simp [inf_eq_right.mpr ud]
  have g : (f.comp D.inc).range = f.image D := by
    rw [Hom.range,Hom.image_comp,Hom.image_top,D.inc_range]
  rw [← h] at fu i ⊢
  rw [← Hom.image_comp] at i ⊢
  rw [← g] at j ⊢
  exact Hom.saturation (Sub.free_obj.mpr fd) fy
    ((Sub.free_image_iff D.inc_injective).mp fu) fv cb j i

end

namespace Params.Pairing
variable {z : Params} {s t p k} (h : z.Pairing s t p k)
include h

theorem ratioBands : t.b/t.a = s.b/s.a := by
  have p0 : 0 < p.num ^ k := by
    have i := p.num_pos
    (suffices q0 : ∀ {x8 : Nat.Primes}, (@LT.lt ℝ _ 0 (Nat.cast x8.val)) → ∀ {x10 : ℕ}, @LT.lt ℝ _ 0 (Nat.cast x8.val ^ x10) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q5 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat p)
        have q16 := @instPowHy._proof_1 ℝ ℕ NPow.toPow (HPrime.num p) k
        have q30 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q28 := (fun
          (q2 : ShelfModel.Sample → Nat.Primes) (q3 : Rep q1 p q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _
          (HPrime.nat._proof_1 p) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q2 i).val) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ (HPrime.num p) _ (fun i => Nat.cast (q2 i).val) q4 (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q8) :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q9 :); have q27 := (fun (q11 : Reidx q1)
          (q12 : ∀ (x20 : ShelfModel.Sample), @LT.lt ℝ _ 0 (Nat.cast (q2 (q11.run x20)).val)) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q11.stage)
          (@Transfer.tr_std q11.stage ℝ 0) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q2 (q11.run i)).val) (@Transfer.Prog.models_empty q11.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
          (HPrime.nat._proof_1 p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q11.stage) (@Rep.reidx q1 _ _ p q2 q3 q11))) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
          (HPrime.num p) _ (fun i => Nat.cast (q2 (q11.run i)).val) (@Transfer.Prog.models_empty q11.stage) (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q17) :); have q25 := (fun (q13 : ShelfModel.Sample → ℕ) (q14 : Rep q11.stage k q13) =>
          have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q13 q18 q14 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (HPrime.num p ^ k :) _ ((fun i => Nat.cast (q2
          (q11.run i)).val ^ q13 i : (ShelfModel.Sample → ℝ)) :) q15 (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q19) :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q20 :); have q23 := (fun (q22 : ShelfModel.Sample) =>
          @q0 _ (q12 q22) (q13 q22) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q21 q23) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage Type ℕ) q25 :) :); (Transfer.dischargeProof _ _ _ i _ q10 q27 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q28 :)
        exact Transfer.doneClose _ _ q30); clear p k h i; intro p i k); positivity
  rw [h.left,h.right,mul_div_mul_left _ _ p0.ne']

theorem bands : s.ell = t.ell := by
  have w (s : Slot) : s.ell = hlog (s.b/s.a) := by (suffices q0 : ∀ (s : Stamp), Band.ell s.toBand = Real.log (s.b / s.a) from (by
                                                       set_option backward.isDefEq.respectTransparency false in
                                                       have q8 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (Slot.b s) (Slot.a s)
                                                       have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stamp)
                                                         (fixed Stamp) _ s _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 s) _ q4 :); have q6 := (Transfer.Prog.models_push _
                                                         (fun ρ => Band) (fixed Band) _ (Slot.I s) _ (fun i => (q2 i).toBand) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.ell._proof_1
                                                         (Slot.I s)) _ q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I s)) _ q6 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.b s) _
                                                         (fun i => (q2 i).b) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I s)) _ q6 :); have q12 := (Transfer.Prog.models_push _
                                                         (fun ρ => ℝ) (fixed ℝ) _ (Slot.a s) _ (fun i => (q2 i).a) q10 q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.b s / Slot.a s) _ (fun i =>
                                                         (q2 i).b / (q2 i).a) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q12) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1
                                                         (Slot.b s / Slot.a s)) _ q13 :); have q15 := (Transfer.tr_eq _ _ (Slot.ell s) (hlog (Slot.b s / Slot.a s)) _ _ q7 q14 :); have q17 := (Transfer.finish _ _ q15 (fun
                                                         (q16 : ShelfModel.Sample) => q0 (q2 q16)) :); (Transfer.doneBase q1 _ q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q18 :)
                                                       exact Transfer.doneClose _ _ q20); clear s; intro s); rfl
  rw [w,w,h.ratioBands]

end Params.Pairing

namespace Plates
variable (z : Plates true) [Rooted z]
variable {s t p k} (h : z.Pairing s t p k)
include h

set_option maxHeartbeats 4000000 in
theorem half_joint :
    ((z.Y s p .canon) ×ₕ (z.Y t p .canon)).rollIm (z.B/2) ≤
      ((z.lo s t p).copair (-(z.hi s t p))).ker := by
  have l := h.low
  have r := h.high
  have hp := h.has
  have nil : (z.Lens s t p).rollIm (z.B/2) = ⊥ := by
    rw [rollIm, ← (z.lo_surj h).range, ← Hom.image_rollIm]
    apply bot_unique
    rw [Hom.image_le]
    refine le_trans ?_ (z.le_lo_ker h)
    exact Sub.roll_anti _ (by unfold Params.B; (set_option backward.isDefEq.respectTransparency false in
                                                let q2 := z.toParams
                                                let q3 := q2.toSettings
                                                let q4 := q3.G
                                                let q5 := Slot.t t + Slot.t s
                                                let q6 := q5 * HPrime.log p
                                                let q7 := q6 / Slot.a t
                                                let q8 := Scale.res q4 q7
                                                let q9 := q3.bar
                                                let q10 := Scale.res q4 q9
                                                have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                have q13 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q14 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 }
                                                let q15 := Scale.v q4
                                                let q16 := Tropic.Step.one q14
                                                let q17 := Scale.v (Params.d q2)
                                                have q18 := @Iff.mp _ (¬Tropic.Cmp q14 q17 q9 q16) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))
                                                let q19 := Scale.v q3.r
                                                have q20 := Tropic.Step.cmp_link q14 q19 q9 q16 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q18)
                                                let q21 := Scale.R.val q10
                                                let q22 := q9 - q21
                                                let q23 := Scale.v q3.h
                                                let q24 := Scale.R.val q8
                                                let q25 := (Slot.a t)⁻¹
                                                let q26 := Params.slotCap q2
                                                let q27 := Params.floorWide q2
                                                let q28 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                                                let q29 := Tropic.Op.inv q14 2
                                                let q30 := Tropic.Op.sub q14 q28 (HPrime.log p)
                                                let q31 := Tropic.Op.sub q14 q25 q26
                                                let q32 := Tropic.Op.sub q14 (Slot.t s) q26
                                                let q33 := Tropic.Op.sub q14 (Slot.t t) q26
                                                let q34 := q7 - q24
                                                let q35 := @Tropic.Basis.mk q14 (nat_lit 25) (@Tropic.fork q14 (nat_lit 14) (@Tropic.fork q14 (nat_lit 6) (Tropic.fork q14 2 (Tropic.fork q14 0 (fun h => q22) (Tropic.fork q14 1 (fun h => q16)
                                                  fun h => q9)) (Tropic.fork q14 4 (Tropic.fork q14 3 (fun h => q23) fun h => Tropic.Step.cost q14 q23) (Tropic.fork q14 5 (fun h => q15) fun h => Tropic.Step.cost q14 q15))) (@Tropic.fork q14
                                                  (nat_lit 10) (@Tropic.fork q14 (nat_lit 8) (@Tropic.fork q14 (nat_lit 7) (fun (x43 : ℕ) => @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q21
                                                  (@Scale.R.val q4 2)) (fun h => q21)) (@Tropic.fork q14 (nat_lit 9) (fun (x43 : ℕ) => @Tropic.Op.sub q14 q24 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
                                                  (fixed ℝ)) _ q21 (@Scale.R.val q4 2))) (fun h => q24))) (Tropic.fork q14 12 (Tropic.fork q14 11 (fun h => q5) fun h => HPrime.log p) (Tropic.fork q14 13 (fun h => q6) fun h => q25))))
                                                  (Tropic.fork q14 22 (Tropic.fork q14 18 (Tropic.fork q14 16 (Tropic.fork q14 15 (fun h => q7) fun h => Tropic.Step.cost q14 q26) (Tropic.fork q14 17 (fun h => q26) fun h => q27))
                                                  (Tropic.fork q14 20 (Tropic.fork q14 19 (fun h => Tropic.Step.cost q14 q27) fun h => q17) (Tropic.fork q14 21 (fun h => Tropic.Step.cost q14 q17) fun h => Slot.t t))) (Tropic.fork q14 26
                                                  (Tropic.fork q14 24 (Tropic.fork q14 23 (fun h => Slot.t s) fun h => q28) (Tropic.fork q14 25 (fun h => q29) fun h => q30)) (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q31) fun h =>
                                                  q32) (Tropic.fork q14 29 (fun h => q33) fun h => q34)))))
                                                have q36 := Tropic.spot_intro q14 q35 4 (Tropic.Step.cost q14 q23) 25 rfl rfl
                                                let q37 := Tropic.Mag.join q14 (Tropic.Mag.join q14 q19 q23) q15
                                                have q38 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q14 q37)
                                                have q39 := Tropic.Mag.marked _ _ _ _ _ q36 (Tropic.Mag.rightMark _ _ _ _ q38)
                                                have q40 := @Iff.mp _ (¬Tropic.Cmp q14 q19 q23 q16) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))
                                                let q41 := Tropic.Step.two q14
                                                have q42 := Tropic.Mag.weak q14 q35 q37 q41 q23 (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.spot_intro q14 q35 3 q23 25 rfl rfl) (Tropic.Step.cost q14 q23) (Tropic.Pack.spot (Nat.pow 25 4)) q36
                                                  (Tropic.Step.cost_lb q14 q23) (Tropic.Step.cmp_z _ _ _ _ q40) (Tropic.Mag.twoMark q14 q37)
                                                have q43 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 _ _ _ (@Tropic.Mag.ofOne q14 _ _ (@Tropic.spot_intro q14 _ 1 q16 25 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q39 _ q42)
                                                have q44 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q14 _ 1 q16 25 rfl rfl) _ _ (@Tropic.spot_intro q14 _ 3 _ 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                  (@Settings.on_h q3))) q20 _ q43 (@Tropic.checked q14 q35 _ 25 rfl rfl)
                                                have q45 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q14 q35 1 q16 25 rfl rfl)
                                                have q46 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q14 q35 6 _ 25 rfl rfl) (@Tropic.Mag.rightMark q14 q37 _ q15 (Tropic.Mag.rootMark q14 q37))
                                                have q47 := @Iff.mp _ (¬Tropic.Cmp q14 q23 q15 q16) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
                                                have q48 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q14 q35 5 q15 25 rfl rfl) _ _ (@Tropic.spot_intro q14 q35 6 _ 25 rfl rfl) (Tropic.Step.cost_lb q14 q15)
                                                  (Tropic.Step.cmp_z _ _ _ _ q47) (Tropic.Mag.twoMark q14 q37)
                                                have q49 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q37 _ q45) _ (Tropic.Mag.plus _ _ _ _ q46 _ q48)
                                                have q50 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q35 1 q16 25 rfl rfl) _ _ (Tropic.spot_intro q14 q35 5 q15 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                  (@Settings.on_h q3))) q20 _ q49 (@Tropic.checked q14 q35 _ 25 rfl rfl)
                                                have q51 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q35 2 q9 25 rfl rfl) _ _ (Tropic.spot_intro q14 q35 1 q16 25 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                                  (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Mag.leftMark _ _ _ _ q38)
                                                have q54 := fun (q12 : ¬Tropic.Cmp q14 q15 q9 q16) => have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q35 1 q16 25 rfl rfl) _ _
                                                  (Tropic.spot_intro q14 q35 2 q9 25 rfl rfl) q12 q20 _ q51 (@Tropic.checked q14 q35 _ 25 rfl rfl) :); have q53 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q44 q50) q52 :);
                                                  (Tropic.Mag.finish _ _ q53 :)
                                                have q55 := Tropic.Op.impApp _ _ (@Scale.res_approx q4 q9) (Classical.byContradiction q54)
                                                have q56 := @Iff.mp _ (¬Tropic.Cmp q14 q15 q16 q22) (@Iff.refl _) q55
                                                have q58 := Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro q14 q35 7 _ 25 rfl rfl) _ _ (Tropic.spot_intro q14 q35 8 q21 25 rfl rfl) _ _ (@Tropic.Op.scaleMul q14 q29 q21 _ 2 1
                                                  (@Tropic.Op.flipMul q14 q21 q29 _ (@Tropic.Op.divRow q14 q21 _)) (@Tropic.Op.scaleInv q14 _ 0 1 (@Tropic.Op.castRow q14 2)))
                                                have q59 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q14 q35 _ (@Tropic.Lin.radd q14 q35 _ _ (@Tropic.spot_intro q14 q35 9 _ 25 rfl rfl) _ _
                                                  (@Tropic.spot_intro q14 q35 7 _ 25 rfl rfl) q24 _ (@Tropic.spot_intro q14 q35 10 q24 25 rfl rfl) (@Tropic.Op.subRow q14 q24 _))) 2
                                                have q60 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q14 q35 0 q22 25 rfl rfl) _ _ (Tropic.spot_intro q14 q35 8 q21 25 rfl rfl) _ _ (Tropic.spot_intro q14 q35 2 q9 25 rfl rfl)
                                                  (Tropic.Op.subRow q14 q9 q21)
                                                have q61 := Tropic.Lin.rzPlus _ _ _ q58 _ (Tropic.Lin.rzPlus _ _ _ q59 _ q60)
                                                have q67 := Tropic.spot_intro q14 q35 12 (HPrime.log p) 25 rfl rfl
                                                have q69 := Tropic.spot_intro q14 q35 23 (Slot.t s) 25 rfl rfl
                                                have q70 := Tropic.Lin.ofZero _ _ true (Slot.t s) _ (@Tropic.Lin.rzNeg q14 q35 _ (@Tropic.Lin.radd q14 q35 _ _ (@Tropic.spot_intro q14 q35 22 _ 25 rfl rfl) _ _ q69 q5 _
                                                  (Tropic.spot_intro q14 q35 11 q5 25 rfl rfl) rfl))
                                                have q71 := Tropic.spot_intro q14 q35 22 (Slot.t t) 25 rfl rfl
                                                let q73 := Tropic.Step.zero q14
                                                have q75 := fun (q72 : ¬Tropic.Good q14 true false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q14 true true (Slot.t t)) (Tropic.Op.ltNot q14 q73 (Slot.t t)) (Slot.t_pos t)
                                                  (Tropic.Step.sign_cover _ _ q72)
                                                have q76 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q71 (Classical.byContradiction q75)
                                                have q80 := fun (q68 : ¬Tropic.Promo q14 true (Slot.t s) q5) => have q77 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q35 11 q5 25 rfl rfl) q68 :);
                                                  have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 22)) q76 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) q77 :);
                                                  (Tropic.Lin.finish q14 q35 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 25 23)) q69 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 25 22)) (Tropic.Pack.spot (Nat.pow 25 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 22)) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 25 11))))) (Tropic.Lin.plus _ _ _ _ _ q70 _ q78) 0 (@Tropic.checked q14 q35 _ 25 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q14 q73 _) (@Slot.t_pos s)) :)
                                                have q81 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q80)
                                                have q84 := fun (q82 : Tropic.Good q14 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q14 true true (Slot.t s)) (Tropic.Op.ltNot q14 q73 (Slot.t s)) (Slot.t_pos s)
                                                  (Tropic.Step.of_zero q14 (Slot.t s) true q82)
                                                have q86 := Tropic.Op.scaleMul _ _ _ q28 _ _ (Tropic.Op.divRow q14 q16 2) (Tropic.Op.oneRow q14)
                                                have q87 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q14 q35 24 q28 25 rfl rfl) _ _ (Tropic.spot_intro q14 q35 25 q29 25 rfl rfl) _ _ q86
                                                have q88 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q14 q35 26 q30 25 rfl rfl) _ _ q67 _ _ (Tropic.spot_intro q14 q35 24 q28 25 rfl rfl) (Tropic.Op.subRow q14 q28 (HPrime.log p))
                                                have q89 := Tropic.Lin.ofZero _ _ true q29 _ (Tropic.Lin.rzPlus _ _ _ q87 _ q88)
                                                have q90 := @Iff.mp _ (Tropic.Good q14 true true q30) (Tropic.Op.leSub q14 q28 (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                                have q91 := Tropic.Lin.ofGood _ _ _ q29 _ _ _ (Tropic.spot_intro q14 q35 26 q30 25 rfl rfl) q90
                                                have q93 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q14 2)
                                                have q95 := fun (q85 : ¬Tropic.Promo q14 true q29 (HPrime.log p)) => have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12)))
                                                  (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q67 q85) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 26))) q91 :);
                                                  (Tropic.Lin.finish q14 q35 true q29 true (Tropic.Pack.spot (Nat.pow 25 25)) (Tropic.spot_intro q14 q35 25 q29 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 25)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 25 26)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 24))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12)))
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 26))))) (Tropic.Lin.plus _ _ _ _ _ q89 _ q92) 0 (@Tropic.checked q14 q35 _ 25 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q93) :)
                                                have q96 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q95)
                                                have q99 := fun (q97 : Tropic.Good q14 false false q29) => Tropic.Op.scalePos _ _ _ _ q93 (Tropic.Step.of_zero _ _ true q97)
                                                have q100 := Tropic.Step.prod_nz q14 q5 (HPrime.log p) q6 rfl (Tropic.Step.cmp_link _ q41 _ _ q81 q84) (Tropic.Step.cmp_link _ q41 _ _ q96 q99)
                                                have q101 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q14 q35 11 q5 25 rfl rfl) _ _ q67 _ _ (Tropic.spot_intro q14 q35 13 q6 25 rfl rfl) rfl q100
                                                let q102 := Scale.v q3.u
                                                let q103 := Tropic.Mag.join q14 (Tropic.Mag.join q14 (Tropic.Mag.join q14 q17 q26) q27) q102
                                                have q106 := fun (q104 : Tropic.Good q14 false false q25) => @Iff.mp (0 < HB.a (Slot.I t)) (¬Tropic.Good q14 true true (HB.a (Slot.I t))) (Tropic.Op.ltNot q14 q73 (HB.a (Slot.I t))) (HB.a_pos
                                                  (Slot.I t)) (@Iff.mp _ _ (@Tropic.Step.inv_good q14 _ q25 rfl _ _) (@Tropic.Step.of_zero q14 q25 _ q104))
                                                have q107 := Tropic.Step.prod_nz q14 q6 q25 q7 (Tropic.Op.divRow q14 q6 (HB.a (Slot.I t))) q100 q106
                                                have q108 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q14 q35 13 q6 25 rfl rfl) _ _ (Tropic.spot_intro q14 q35 14 q25 25 rfl rfl) _ _ (Tropic.spot_intro q14 q35 15 q7 25 rfl rfl)
                                                  (Tropic.Op.divRow q14 q6 (HB.a (Slot.I t))) q107
                                                have q109 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q103 _ q101) _ (Tropic.Mag.ofUnit _ _ q103 _ q108)
                                                have q110 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q14 q103 _ q27 (@Tropic.Mag.leftMark q14 q103 _ q102 (@Tropic.Mag.rootMark q14 q103)))
                                                have q111 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q14 q35 16 _ 25 rfl rfl) q110
                                                have q112 := @Iff.mp _ (¬Tropic.Cmp q14 q102 q26 q16) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                have q113 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q14 q35 17 q26 25 rfl rfl) _ _ (@Tropic.spot_intro q14 q35 16 _ 25 rfl rfl) (Tropic.Step.cost_lb q14 q26)
                                                  (Tropic.Step.cmp_z _ _ _ _ q112) (Tropic.Mag.twoMark q14 q103)
                                                have q114 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q111 2) _ (Tropic.Mag.times _ _ _ _ q113 2)
                                                have q115 := Tropic.Mag.weak _ _ _ _ _ _ q67 _ _ (Tropic.spot_intro q14 q35 1 q16 25 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) (Tropic.Step.cmp_link _ q41 _ _ q96 q99)
                                                  (@Tropic.Mag.rightMark q14 q103 _ q102 (@Tropic.Mag.rootMark q14 q103))
                                                have q119 := @Iff.mp _ (Tropic.Good q14 true true q31) (Tropic.Op.leSub q14 q25 q26) (@And.left _ _ (@And.right _ _ r))
                                                have q120 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q14 q35 27 q31 25 rfl rfl) q119
                                                have q125 := fun (q123 : Tropic.Good q14 true true q25) => @Iff.mp (0 < HB.a (Slot.I t)) (¬Tropic.Good q14 true true (HB.a (Slot.I t))) (Tropic.Op.ltNot q14 q73 (HB.a (Slot.I t))) (HB.a_pos
                                                  (Slot.I t)) (@Iff.mp _ _ (@Tropic.Step.inv_good q14 _ q25 rfl _ _) q123)
                                                have q127 := fun (q117 : ¬Tropic.Promo q14 true q25 q26) => have q118 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q35 17 q26 25 rfl rfl) q117 :);
                                                  have q121 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 17))) q118 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 27))) q120 :);
                                                  have q122 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 q35 _ q25 _ (@Tropic.Lin.radd q14 q35 q31 _ (@Tropic.spot_intro q14 q35 27 q31 25 rfl rfl) q26 _
                                                  (Tropic.spot_intro q14 q35 17 q26 25 rfl rfl) q25 _ (Tropic.spot_intro q14 q35 14 q25 25 rfl rfl) (@Tropic.Op.subRow q14 q25 q26))) _ q121 :);
                                                  (Tropic.Lin.finish q14 q35 true q25 true (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.spot_intro q14 q35 14 q25 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 25 27)) (Tropic.Pack.spot (Nat.pow 25 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 25 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 27))))) q122 0 (@Tropic.checked q14 q35 _ 25 rfl rfl) q125 :)
                                                have q128 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q127)
                                                have q129 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q14 q35 14 q25 25 rfl rfl) _ _ (Tropic.spot_intro q14 q35 17 q26 25 rfl rfl) q128 q106 (Tropic.Mag.twoMark q14 q103)
                                                have q131 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q14 q35 28 q32 25 rfl rfl) _ _ (Tropic.spot_intro q14 q35 17 q26 25 rfl rfl) _ _ q69 (Tropic.Op.subRow q14 (Slot.t s) q26)
                                                have q132 := Tropic.Lin.rzPlus _ _ _ q131 _ (@Tropic.Lin.rzPlus q14 q35 _ (@Tropic.Lin.radd q14 q35 q33 _ (@Tropic.spot_intro q14 q35 29 q33 25 rfl rfl) q26 _
                                                  (Tropic.spot_intro q14 q35 17 q26 25 rfl rfl) _ _ q71 (@Tropic.Op.subRow q14 _ q26)) _ (@Tropic.Lin.radd q14 q35 _ _ q71 _ _ q69 q5 _ (Tropic.spot_intro q14 q35 11 q5 25 rfl rfl) rfl))
                                                have q136 := @Iff.mp _ (Tropic.Good q14 true true q32) (Tropic.Op.leSub q14 (Slot.t s) q26) (@And.right _ _ (@And.right _ _ l))
                                                have q137 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q14 q35 28 q32 25 rfl rfl) q136
                                                have q138 := @Iff.mp _ (Tropic.Good q14 true true q33) (Tropic.Op.leSub q14 (Slot.t t) q26) (@And.right _ _ (@And.right _ _ r))
                                                have q139 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q14 q35 29 q33 25 rfl rfl) q138
                                                have q140 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 28))) q137 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 29))) q139
                                                have q141 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q80)
                                                have q143 := fun (q130 : ¬Tropic.Cmp q14 q41 q5 q26) => have q133 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q35 17 q26 25 rfl rfl) q130 :);
                                                  have q134 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 17))) q133 2 :); have q135 := (Tropic.Lin.plus _ _ _ _ _
                                                  (Tropic.Lin.ofZero _ _ true q5 _ q132) _ q134 :); (Tropic.Lin.finish q14 q35 true q5 true (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.spot_intro q14 q35 11 q5 25 rfl rfl) (Tropic.Pack.plus
                                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 28)) (Tropic.Pack.spot
                                                                                                       (Nat.pow 25 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 23)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                       (Tropic.Pack.spot (Nat.pow 25 29)) (Tropic.Pack.spot (Nat.pow 25 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 22))))
                                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 22)) (Tropic.Pack.spot (Nat.pow 25 23))) (Tropic.Pack.swap
                                                                                                       (Tropic.Pack.spot (Nat.pow 25 11)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 17))) 2)) (Tropic.Pack.plus
                                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 29)))))
                                                                                                       (Tropic.Lin.plus _ _ _ _ _ q135 _ q140) 0 (@Tropic.checked q14 q35 _ 25 rfl rfl) q141 :)
                                                have q144 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q35 11 q5 25 rfl rfl) _ _ (Tropic.spot_intro q14 q35 17 q26 25 rfl rfl) (Classical.byContradiction q143)
                                                  (Tropic.Step.cmp_link _ q41 _ _ q81 q84) (Tropic.Mag.twoMark q14 q103)
                                                have q150 := @Iff.mp _ (¬Tropic.Cmp q14 q26 q27 q16) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                have q151 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q14 q35 19 _ 25 rfl rfl) (@Tropic.Mag.rightMark q14 q103 _ q27 (@Tropic.Mag.leftMark q14 q103 _ q102
                                                  (@Tropic.Mag.rootMark q14 q103)))
                                                have q152 := @Iff.mp _ (¬Tropic.Cmp q14 q102 q27 q16) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                have q153 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q14 q35 18 q27 25 rfl rfl) _ _ (@Tropic.spot_intro q14 q35 19 _ 25 rfl rfl) (Tropic.Step.cost_lb q14 q27)
                                                  (Tropic.Step.cmp_z _ _ _ _ q152) (Tropic.Mag.twoMark q14 q103)
                                                have q154 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q103 _ q45) _ (Tropic.Mag.plus _ _ _ _ q151 _ q153)
                                                have q155 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q35 1 q16 25 rfl rfl) _ _ (Tropic.spot_intro q14 q35 18 q27 25 rfl rfl) q150 q20 _ q154
                                                  (@Tropic.checked q14 q35 _ 25 rfl rfl)
                                                have q156 := @Iff.mp _ (¬Tropic.Cmp q14 q27 q17 q16) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                have q157 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q14 q103 _ q27 (@Tropic.Mag.leftMark q14 q103 _ q102 (@Tropic.Mag.rootMark q14 q103)))
                                                have q158 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q14 q35 21 _ 25 rfl rfl) q157
                                                have q159 := @Iff.mp _ (¬Tropic.Cmp q14 q102 q17 q16) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
                                                have q160 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q14 q35 20 q17 25 rfl rfl) _ _ (@Tropic.spot_intro q14 q35 21 _ 25 rfl rfl) (Tropic.Step.cost_lb q14 q17)
                                                  (Tropic.Step.cmp_z _ _ _ _ q159) (Tropic.Mag.twoMark q14 q103)
                                                have q161 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q103 _ q45) _ (Tropic.Mag.plus _ _ _ _ q158 _ q160)
                                                have q162 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q35 1 q16 25 rfl rfl) _ _ (Tropic.spot_intro q14 q35 20 q17 25 rfl rfl) q156 q20 _ q161
                                                  (@Tropic.checked q14 q35 _ 25 rfl rfl)
                                                have q172 := Tropic.Lin.ofZero _ _ true q24 _ (@Tropic.Lin.rzNeg q14 q35 _ (@Tropic.Lin.radd q14 q35 q34 _ (Tropic.spot_intro q14 q35 30 q34 25 rfl rfl) q24 _
                                                  (Tropic.spot_intro q14 q35 10 q24 25 rfl rfl) q7 _ (Tropic.spot_intro q14 q35 15 q7 25 rfl rfl) (@Tropic.Op.subRow q14 q7 q24)))
                                                have q179 := Tropic.Mag.strong _ _ q15 _ _ _ (Tropic.spot_intro q14 q35 1 q16 25 rfl rfl) _ _ (Tropic.spot_intro q14 q35 2 q9 25 rfl rfl) q18 q20
                                                have q182 := fun (q62 : Tropic.Promo q14 true q9 q24) => have q64 := (Tropic.Step.cmp_link _ q41 _ _ (Tropic.Step.promo_cmp _ _ _ _ q62) (Tropic.Step.cmp_z _ _ _ _ q18) :);
                                                  have q65 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q35 10 q24 25 rfl rfl) _ _ (Tropic.spot_intro q14 q35 1 q16 25 rfl rfl) (@Scale.R.mod q4 q8) q64
                                                  (Tropic.Mag.rootMark q14 q15) :); have q116 := (Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q14 q35 2 q9 25 rfl rfl) _ _ (Tropic.spot_intro q14 q35 10 q24 25 rfl rfl)
                                                  (Tropic.Step.promo_cmp _ _ _ _ q62) (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Mag.twoMark q14 q103) :); have q165 := (fun (q66 : Tropic.Cmp q14 q41 q24 q7) =>
                                                  have q145 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q35 10 q24 25 rfl rfl) _ _ (Tropic.spot_intro q14 q35 15 q7 25 rfl rfl) q66 q64 (Tropic.Mag.twoMark q14 q103) :);
                                                  have q146 := (Tropic.Mag.plus _ _ _ _ q129 _ (Tropic.Mag.plus _ _ _ _ q144 _ q145) :); have q147 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q115 _ q116) _ q146 :);
                                                  have q148 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q109 _ q114) _ q147 :); have q149 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q35 1 q16 25 rfl rfl) _ _
                                                  (Tropic.spot_intro q14 q35 2 q9 25 rfl rfl) q18 q20 _ q148 (@Tropic.checked q14 q35 _ 25 rfl rfl) :); have q163 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q149 q155) q162 :);
                                                  have q164 := (Tropic.Mag.joinOut _ _ _ _ q163 (@Tropic.Mag.forceOut q14 q35 q103 q102 q16 _ (Tropic.spot_intro q14 q35 1 q16 25 rfl rfl) q26 _
                                                  (Tropic.spot_intro q14 q35 17 q26 25 rfl rfl) q112 q20 _ (@Tropic.Mag.plus q14 q35 q103 _ (Tropic.Mag.ofUnit _ _ q103 _ q45) _ (@Tropic.Mag.plus q14 q35 q103 _ q111 _ q113))
                                                  (@Tropic.checked q14 q35 _ 25 rfl rfl)) :); (Tropic.Mag.finish _ _ q164 :) :); have q166 := (Tropic.Mag.strong _ _ q15 _ _ _ (Tropic.spot_intro q14 q35 15 q7 25 rfl rfl) _ _
                                                  (Tropic.spot_intro q14 q35 10 q24 25 rfl rfl) q165 q107 :); have q168 := (fun (q63 : ¬Tropic.Cmp q14 q15 q7 q16) => have q167 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                  (Tropic.spot_intro q14 q35 1 q16 25 rfl rfl) _ _ (Tropic.spot_intro q14 q35 15 q7 25 rfl rfl) q63 q20 _ (Tropic.Mag.plus _ _ _ _ q65 _ q166) (@Tropic.checked q14 q35 _ 25 rfl rfl) :);
                                                  (Tropic.Mag.finish _ _ q167 :) :); have q169 := (Tropic.Op.impApp _ _ (@Scale.res_approx q4 q7) (Classical.byContradiction q168) :); have q170 := (@Iff.mp _ (¬Tropic.Cmp q14 q15 q16 q34)
                                                  (@Iff.refl _) q169 :); have q173 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q35 15 q7 25 rfl rfl) q165 :); have q177 := (fun
                                                  (q171 : ¬Tropic.Promo q14 false q24 q34) => have q174 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q35 30 q34 25 rfl rfl) q171 :); have q175 := (Tropic.Lin.plus _ _ _ _
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 15))) q173 (Tropic.Pack.spot (Nat.pow 25 30)) q174 :); (Tropic.Lin.finish q14 q35 true q24 true (Tropic.Pack.spot (Nat.pow 25 10))
                                                  (Tropic.spot_intro q14 q35 10 q24 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 30)) (Tropic.Pack.spot (Nat.pow 25 10)))
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 15))) (Tropic.Pack.spot (Nat.pow 25 30))))
                                                  (Tropic.Lin.plus _ _ _ _ _ q172 _ q175) 0 (@Tropic.checked q14 q35 _ 25 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q62) :) :); have q178 := (Tropic.Step.promo_cmp _ _ _ _
                                                  (Classical.byContradiction q177) :); have q180 := (Tropic.Mag.plus _ _ _ _ q179 _ (@Tropic.Mag.plus q14 q35 q15 _ (@Tropic.Mag.weak q14 q35 q15 q41 q9 _
                                                  (Tropic.spot_intro q14 q35 2 q9 25 rfl rfl) q24 _ (Tropic.spot_intro q14 q35 10 q24 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q62) (Tropic.Step.cmp_z _ _ _ _ q18)
                                                  (@Tropic.Mag.twoMark q14 q15)) _ (@Tropic.Mag.weak q14 q35 q15 q41 q24 _ (Tropic.spot_intro q14 q35 10 q24 25 rfl rfl) q34 _ (Tropic.spot_intro q14 q35 30 q34 25 rfl rfl) q178 q64
                                                  (@Tropic.Mag.twoMark q14 q15))) :); have q181 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q35 30 q34 25 rfl rfl) _ _ (Tropic.spot_intro q14 q35 1 q16 25 rfl rfl) q170
                                                  (Tropic.Step.cmp_link _ q41 _ _ q178 q64) _ q180 (@Tropic.checked q14 q35 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q181 :)
                                                have q183 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q35 10 q24 25 rfl rfl) q182
                                                have q184 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) q183 2
                                                have q185 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q61) _ q184
                                                have q193 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                have q194 := @Iff.mp (0 < q9) (¬Tropic.Good q14 true true q9) (Tropic.Op.ltNot q14 q73 q9) q193
                                                have q199 := Tropic.Mag.strong _ _ q15 _ _ _ (Tropic.spot_intro q14 q35 1 q16 25 rfl rfl) _ _ (Tropic.spot_intro q14 q35 2 q9 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                  (@Settings.on_u q3))) q20
                                                have q202 := fun (q1 : ¬q8 ≤ q10 / 2) => have q188 := (fun (q186 : @Not (@Tropic.Good q14 true false (@Tropic.Op.sub q14 q24 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
                                                  (NSA.Obj.El (fixed ℝ)) _ q21 (@Scale.R.val q4 2))))) => q1 (@Iff.mpr _ _ (@RTrop.le q4 q8 _) (@Iff.mpr _ _ (@Tropic.Op.leSub q14 q24 _) (@Tropic.Step.sign_cover q14 _ q186))) :);
                                                  have q189 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q14 q35 9 _ 25 rfl rfl) (Classical.byContradiction q188) :); have q190 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
                                                  (Nat.pow 25 9)) q189 2 :); have q196 := (fun (q57 : ¬Tropic.Promo q14 true q9 q22) => have q191 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q35 0 q22 25 rfl rfl) q57 :);
                                                  have q192 := (Tropic.Lin.plus _ _ _ _ _ q190 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) q191 :); (Tropic.Lin.finish q14 q35 true q9 true (Tropic.Pack.spot (Nat.pow 25 2))
                                                  (Tropic.spot_intro q14 q35 2 q9 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 7)) 2) (Tropic.Pack.swap
                                                  (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 8)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9))
                                                  (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot
                                                  (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) 2)) (Tropic.Pack.plus (Tropic.Pack.times
                                                  (Tropic.Pack.spot (Nat.pow 25 9)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))))) (Tropic.Lin.plus _ _ _ _ _ q185 _ q192) 0 (@Tropic.checked q14 q35 _ 25 rfl rfl) q194 :) :);
                                                  have q197 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q196) :); have q198 := (Tropic.Step.cmp_link _ q41 _ _ q197 (Tropic.Step.cmp_z _ _ _ _ q18) :);
                                                  have q200 := (Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q14 q35 2 q9 25 rfl rfl) _ _ (Tropic.spot_intro q14 q35 0 q22 25 rfl rfl) q197 (Tropic.Step.cmp_z _ _ _ _ q18)
                                                  (Tropic.Mag.twoMark q14 q15) :); have q201 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 25 rfl rfl) q56 q198 _
                                                  (Tropic.Mag.plus _ _ _ _ q199 _ q200) (@Tropic.checked q14 q35 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q201 :)
                                                exact Classical.byContradiction q202))
  rw [Hom.ker,← Hom.image_le,Hom.image_rollIm]
  exact le_trans (Sub.roll_le_rollIm ..) nil.le

end Plates

namespace Sync
variable {z : Plates true} [Rooted z] {U} (u : Sync z U)
include u

theorem arc_free {x p a b} (hp : z.Has p) (hx : z.Slim x) (r : SliceOK p a b) :
    ((z.arc p x a b).image (z.bind U p x)).Free z.B
      (z.mass U * z.G.res (x * share p a b)) := by
  have w := z.slim_width hx
  refine free_projected ((z.arc_on hp w r.1).proj b)
    (u.free_bind hp w) (u.arc hp hx r.1 b) ?_
  rw [← Plates.heat,u.heat_eq hp hx r,
    Scale.res_mul (by (set_option backward.isDefEq.respectTransparency false in
                       let q2 := z.toParams
                       let q3 := q2.toSettings
                       let q4 := q3.G
                       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                       let q7 := q3.bar
                       let q8 := Tropic.Step.one q6
                       have q9 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (Params.bigger q2)) q7 q8) (@Iff.refl _) (@And.right _ _ (@Params.gaps_bigger q2))
                       let q10 := Scale.v q3.r
                       have q11 := Tropic.Step.cmp_link q6 q10 q7 q8 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q9)
                       let q12 := Scale.v q3.h
                       let q13 := Scale.v q4
                       let q14 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v (Params.d q2)) q10) q12) q13
                       have q15 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q14)
                       have q16 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15)
                       let q17 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q7) fun h => q12)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => Tropic.Step.cost q6 q12)
                         fun h => q13) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q13) fun h => x)) }
                       have q18 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q7 7 rfl rfl) _ _ (Tropic.spot_intro q6 q17 0 q8 7 rfl rfl) (And.right (Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q9) q16
                       have q19 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q11 _ q18
                         (@Tropic.checked q6 q17 _ 7 rfl rfl)
                       have q20 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                       have q21 := @Iff.mp _ (¬Tropic.Cmp q6 q10 q12 q8) (@Iff.refl _) (And.left (And.right q20))
                       have q22 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q17 0 q8 7 rfl rfl)
                       have q23 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q22) _ (@Tropic.Mag.plus q6 q17 q14 _ (@Tropic.Mag.marked q6 q17 q14 q12 _ (@Tropic.spot_intro q6 q17 3 _ 7 rfl rfl)
                         (@Tropic.Mag.rightMark q6 q14 _ q12 q15)) _ (@Tropic.Mag.weak q6 q17 q14 _ q12 _ (Tropic.spot_intro q6 q17 2 q12 7 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 3 _ 7 rfl rfl) (@Tropic.Step.cost_lb q6 q12)
                         (@Tropic.Step.cmp_z q6 q10 q12 q8 q21) (@Tropic.Mag.twoMark q6 q14)))
                       have q24 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q8 7 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 q12 7 rfl rfl) q21 q11 _ q23 (@Tropic.checked q6 q17 _ 7 rfl rfl)
                       have q25 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q17 5 _ 7 rfl rfl) (@Tropic.Mag.rightMark q6 q14 _ q13 (Tropic.Mag.rootMark q6 q14))
                       have q26 := @Iff.mp _ (¬Tropic.Cmp q6 q12 q13 q8) (@Iff.refl _) (@And.right _ _ (And.right q20))
                       have q27 := Tropic.spot_intro q6 q17 5 (Tropic.Step.cost q6 q13) 7 rfl rfl
                       have q28 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q6) _ _ (Tropic.spot_intro q6 q17 4 q13 7 rfl rfl) _ _ q27 (Tropic.Step.cost_lb q6 q13) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.twoMark q6 q14)
                       have q29 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q22) _ (Tropic.Mag.plus _ _ _ _ q25 _ q28)
                       have q30 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q8 7 rfl rfl) _ _ (Tropic.spot_intro q6 q17 4 q13 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q20))) q11 _ q29
                         (@Tropic.checked q6 q17 _ 7 rfl rfl)
                       have q31 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q19 q24) q30
                       have q33 := fun (q1 : ¬Scale.Mod q4 x) => have q32 := (Tropic.Mag.joinOut _ _ _ _ q31 (@Tropic.Mag.forceOut q6 q17 q14 q13 q8 _ (Tropic.spot_intro q6 q17 0 q8 7 rfl rfl) x _
                         (@Tropic.spot_intro q6 q17 6 x 7 rfl rfl) q1 q11 _ (@Tropic.Mag.weak q6 q17 q14 _ x _ (@Tropic.spot_intro q6 q17 6 x 7 rfl rfl) q8 _ (Tropic.spot_intro q6 q17 0 q8 7 rfl rfl) (@And.right _ _ w)
                         (@Tropic.Step.cmp_z q6 q13 x q8 q1) (@Tropic.Mag.leftMark q6 q14 _ q10 (Tropic.Mag.leftMark _ _ _ _ q15))) (@Tropic.checked q6 q17 _ 7 rfl rfl)) :); (Tropic.Mag.finish _ _ q32 :)
                       exact Classical.byContradiction q33)) (r.share_mod _)]
  ring

variable {s t p k} (h : z.Pairing s t p k)
include h

set_option maxHeartbeats 4000000 in
/-- Joint image on binding: all pairs in bindings matching over lens. -/
theorem joint {x} (e : (s.t + t.t) * p.log = x) :
    ((z.ey s p x).pair (z.ey t p x)).image
        ((z.arc p x s.a s.b).image (z.bind U p x)) =
      (z.knot U s p .canon).prod (z.knot U t p .canon) ⊓
        ((z.lo s t p).copair (-(z.hi s t p))).ker := by
  have l := h.low
  have r := h.high
  have hp := h.has
  have hx : z.Slim x := by (set_option backward.isDefEq.respectTransparency false in
                            let q2 := z.toParams
                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                            let q5 := Slot.t s + Slot.t t
                            have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                            let q7 := Tropic.Op.inv q4 2
                            let q8 := q5 * HPrime.log p
                            let q9 := Params.ledge q2
                            let q10 := Tropic.Op.sub q4 x q9
                            let q11 := Tropic.Step.one q4
                            let q12 := Tropic.Op.sub q4 q9 q11
                            let q13 := Params.slotCap q2
                            let q14 := Params.floorWide q2
                            let q15 := Scale.v (Params.basic q2)
                            let q16 : (Tropic.Basis q4) := { base := 19, env := Tropic.fork q4 10 (Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Slot.t s) fun h => Slot.t t) (Tropic.fork q4 2 (fun h => q5) (Tropic.fork q4 3
                                                               (fun h => 1 / 2) fun h => q7))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Op.sub q4 (1 / 2) (HPrime.log p)) (Tropic.fork q4 6 (fun h => HPrime.log p) fun h =>
                                                               Tropic.Op.sub q4 q8 x)) (Tropic.fork q4 8 (fun h => x) (Tropic.fork q4 9 (fun h => q8) fun h => q10)))) (Tropic.fork q4 15 (Tropic.fork q4 12 (Tropic.fork q4 11 (fun h => q9)
                              fun h => q12) (Tropic.fork q4 13 (fun h => q11) (Tropic.fork q4 14 (fun h => Tropic.Step.cost q4 q13) fun h => q13))) (Tropic.fork q4 18 (Tropic.fork q4 16 (fun h => q14) (Tropic.fork q4 17 (fun h =>
                              Tropic.Step.cost q4 q14) fun h => q15)) (Tropic.fork q4 19 (fun h => Tropic.Step.cost q4 q15) (Tropic.fork q4 20 (fun h => Tropic.Op.sub q4 (Slot.t s) q13) fun h => Tropic.Op.sub q4 (Slot.t t) q13)))) }
                            have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q16 0 (Slot.t s) 19 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1 (Slot.t t) 19 rfl rfl) _ _ (Tropic.spot_intro q4 q16 2 q5 19 rfl rfl) (@Eq.refl (NSA.Obj.El
                              (fixed ℝ)) q5)
                            have q18 := Tropic.Lin.ofZero _ _ true (Slot.t s) _ (Tropic.Lin.rzNeg _ _ _ q17)
                            have q20 := Tropic.Op.ltNot q4 (Tropic.Step.zero q4) (Slot.t t)
                            have q22 := fun (q19 : ¬Tropic.Good q4 true false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q4 true true (Slot.t t)) q20 (Slot.t_pos t) (Tropic.Step.sign_cover _ _ q19)
                            have q23 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q4 q16 1 (Slot.t t) 19 rfl rfl) (Classical.byContradiction q22)
                            have q27 := Tropic.spot_intro q4 q16 7 (Tropic.Op.sub q4 q8 x) 19 rfl rfl
                            have q28 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q8 x) e)
                            have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q16 _ (@Tropic.Lin.radd q4 q16 q10 _ (@Tropic.spot_intro q4 q16 10 q10 19 rfl rfl) q9 _ (@Tropic.spot_intro q4 q16 11 q9 19 rfl rfl) x _
                              (Tropic.spot_intro q4 q16 8 x 19 rfl rfl) (@Tropic.Op.subRow q4 x q9))) _ (@Tropic.Lin.rzNeg q4 q16 _ (@Tropic.Lin.radd q4 q16 _ _ q27 x _ (Tropic.spot_intro q4 q16 8 x 19 rfl rfl) q8 _
                              (Tropic.spot_intro q4 q16 9 q8 19 rfl rfl) (@Tropic.Op.subRow q4 q8 x)))
                            have q34 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q4 2)
                            have q35 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q16 4 q7 19 rfl rfl) _ _ (Tropic.spot_intro q4 q16 13 q11 19 rfl rfl) _ _ q34
                            have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q16 _ (@Tropic.Lin.radd q4 q16 q12 _ (Tropic.spot_intro q4 q16 12 q12 19 rfl rfl) q11 _ (@Tropic.spot_intro q4 q16 13 q11 19 rfl rfl) q9 _
                              (@Tropic.spot_intro q4 q16 11 q9 19 rfl rfl) (@Tropic.Op.subRow q4 q9 q11))) _ (Tropic.Lin.rzNeg _ _ _ q35)
                            have q37 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q33 _ q36)
                            have q42 := Tropic.Lin.rzPlus _ _ _ q17 _ (@Tropic.Lin.rzPlus q4 q16 _ (@Tropic.Lin.radd q4 q16 _ _ (@Tropic.spot_intro q4 q16 20 _ 19 rfl rfl) q13 _ (@Tropic.spot_intro q4 q16 15 q13 19 rfl rfl) _ _
                              (Tropic.spot_intro q4 q16 0 (Slot.t s) 19 rfl rfl) (@Tropic.Op.subRow q4 _ q13)) _ (@Tropic.Lin.radd q4 q16 _ _ (@Tropic.spot_intro q4 q16 21 _ 19 rfl rfl) q13 _
                              (@Tropic.spot_intro q4 q16 15 q13 19 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1 (Slot.t t) 19 rfl rfl) (@Tropic.Op.subRow q4 _ q13)))
                            have q44 := And.left (@And.right _ _ (@And.right _ _ (@Params.ledge_gaps q2)))
                            have q45 := @Iff.mp _ (¬Tropic.Cmp q4 q15 q9 q11) (@Iff.refl _) q44
                            let q46 := Tropic.Step.two q4
                            let q47 := q2.toSettings
                            have q48 := @Iff.mp _ (¬Tropic.Cmp q4 q46 (Scale.v q47.G) q11) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                            have q49 := Tropic.Step.cmp_link q4 (Scale.v q47.sharp) (Scale.v q47.G) q11 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q48)
                            have q50 := Tropic.spot_intro q4 q16 6 (HPrime.log p) 19 rfl rfl
                            have q54 := fun (q51 : Tropic.Good q4 false false q12) => have q52 := (@Iff.mpr _ (Tropic.Good q4 true true q12) (Tropic.Op.leSub q4 q9 q11) (Tropic.Step.of_zero _ _ true q51) :);
                              (@Iff.mp (1 < q9) _ (Tropic.Op.ltNot q4 q11 q9) (And.left (Params.ledge_gaps q2)) q52 :)
                            let q57 := Scale.v q47.u
                            have q59 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q15 q13) q14) q57)
                            have q60 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q59)
                            have q61 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q16 14 _ 19 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q60)
                            have q62 := @Iff.mp _ (¬Tropic.Cmp q4 q57 q13 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                            have q63 := Tropic.spot_intro q4 q16 14 (Tropic.Step.cost q4 q13) 19 rfl rfl
                            have q64 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q15 q13) q14) q57)
                            have q65 := Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q4 q16 15 q13 19 rfl rfl) _ _ q63 (Tropic.Step.cost_lb q4 q13) (Tropic.Step.cmp_z _ _ _ _ q62) q64
                            have q68 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q4 q11 2) (Tropic.Op.oneRow q4)
                            have q69 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q16 3 (1 / 2) 19 rfl rfl) _ _ (Tropic.spot_intro q4 q16 4 q7 19 rfl rfl) _ _ q68
                            have q70 := Tropic.Lin.rzPlus _ _ _ q69 _ (@Tropic.Lin.radd q4 q16 _ _ (@Tropic.spot_intro q4 q16 5 _ 19 rfl rfl) _ _ q50 _ _ (Tropic.spot_intro q4 q16 3 (1 / 2) 19 rfl rfl) (@Tropic.Op.subRow q4 _ _))
                            have q71 := Tropic.spot_intro q4 q16 5 (Tropic.Op.sub q4 (1 / 2) (HPrime.log p)) 19 rfl rfl
                            have q72 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q4 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                            have q76 := fun (q67 : ¬Tropic.Promo q4 true q7 (HPrime.log p)) => have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q50 q67)
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q71 q72) :); have q74 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q70) _ q73 :);
                              (Tropic.Lin.finish q4 q16 true q7 true (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.spot_intro q4 q16 4 q7 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                 (Nat.pow 19 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 4)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6)))
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) q74 0
                                 (@Tropic.checked q4 q16 _ 19 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q34) :)
                            have q77 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q76)
                            have q80 := fun (q78 : Tropic.Good q4 false false q7) => Tropic.Op.scalePos _ _ _ _ q34 (Tropic.Step.of_zero _ _ true q78)
                            have q81 := Tropic.Mag.weak _ _ _ _ _ _ q50 _ _ (Tropic.spot_intro q4 q16 13 q11 19 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q47 p) hp) (Tropic.Step.cmp_link _ q46 _ _ q77 q80)
                              (@Tropic.Mag.rightMark q4 _ _ q57 q59)
                            have q85 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q16 13 q11 19 rfl rfl)
                            have q86 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q16 19 _ 19 rfl rfl) (Tropic.Mag.rootMark q4 q15)
                            have q87 := Tropic.Mag.ofUnit _ _ q15 _ q85
                            have q88 := @Iff.mp _ (¬Tropic.Cmp q4 q57 q15 q11) (@Iff.refl _) (@And.left _ _ (@Params.gaps_basic q2))
                            have q89 := Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q4 q16 18 q15 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q16 19 _ 19 rfl rfl) (Tropic.Step.cost_lb q4 q15) (Tropic.Step.cmp_z _ _ _ _ q88)
                              (Tropic.Mag.twoMark q4 q15)
                            have q92 := Tropic.Mag.weak _ _ _ _ _ _ q50 _ _ (Tropic.spot_intro q4 q16 13 q11 19 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q47 p) hp) (Tropic.Step.cmp_link _ q46 _ _ q77 q80)
                              (@Tropic.Mag.rightMark q4 _ q14 q57 (@Tropic.Mag.leftMark q4 _ _ q13 (@Tropic.Mag.rootMark q4 _)))
                            have q95 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q14 q57) q13)
                            have q96 := Tropic.Mag.marked _ _ _ _ _ q63 (Tropic.Mag.rightMark _ _ _ _ q95)
                            have q97 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q14 q57) q13)
                            have q98 := Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q4 q16 15 q13 19 rfl rfl) _ _ q63 (Tropic.Step.cost_lb q4 q13) (Tropic.Step.cmp_z _ _ _ _ q62) q97
                            have q99 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q16 _ _ q85) _ (Tropic.Mag.plus _ _ _ _ q96 _ q98)
                            have q100 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 13 q11 19 rfl rfl) _ _ (Tropic.spot_intro q4 q16 15 q13 19 rfl rfl) q62 q49 _ q99 (@Tropic.checked q4 q16 _ 19 rfl rfl)
                            have q101 := @Iff.mp _ (¬Tropic.Cmp q4 q13 q14 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                            have q102 := @Iff.mp _ (¬Tropic.Cmp q4 q57 q14 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                            have q103 := Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q4 q16 16 q14 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q16 17 _ 19 rfl rfl) (Tropic.Step.cost_lb q4 q14) (Tropic.Step.cmp_z _ _ _ _ q102) q97
                            have q104 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 q16 _ q14 _ (@Tropic.spot_intro q4 q16 17 _ 19 rfl rfl) (@Tropic.Mag.leftMark q4 _ q14 q57 (@Tropic.Mag.leftMark q4 _ _ q13 q95))) _ q103
                            have q105 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q16 _ _ q85) _ q104
                            have q106 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 13 q11 19 rfl rfl) _ _ (Tropic.spot_intro q4 q16 16 q14 19 rfl rfl) q101 q49 _ q105 (@Tropic.checked q4 q16 _ 19 rfl rfl)
                            have q108 := fun (q91 : Tropic.Cmp q4 q46 q15 q7) => have q93 := (Tropic.Mag.plus _ _ _ _ q92 _ (@Tropic.Mag.plus q4 q16 _ _ (@Tropic.Mag.weak q4 q16 _ q46 q7 _
                              (Tropic.spot_intro q4 q16 4 q7 19 rfl rfl) _ _ q50 q77 q80 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q16 _ q46 q15 _ (Tropic.spot_intro q4 q16 18 q15 19 rfl rfl) q7 _
                              (Tropic.spot_intro q4 q16 4 q7 19 rfl rfl) q91 (Tropic.Step.cmp_z _ _ _ _ q88) (@Tropic.Mag.twoMark q4 _))) :); have q94 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 13 q11 19 rfl rfl) _ _
                              (Tropic.spot_intro q4 q16 18 q15 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ (Params.ledge_gaps q2)))) q49 _ q93 (@Tropic.checked q4 q16 _ 19 rfl rfl) :);
                              have q107 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q94 q100) q106 :); (Tropic.Mag.finish _ _ q107 :)
                            have q109 := Tropic.Mag.strong _ _ q15 _ _ _ (Tropic.spot_intro q4 q16 4 q7 19 rfl rfl) _ _ (Tropic.spot_intro q4 q16 18 q15 19 rfl rfl) q108 q80
                            have q113 := fun (q84 : Tropic.Cmp q4 q46 q9 q7) => have q90 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 11 q9 19 rfl rfl) _ _ (Tropic.spot_intro q4 q16 4 q7 19 rfl rfl) q84
                              (Tropic.Step.cmp_z _ _ _ _ q45) (Tropic.Mag.twoMark q4 q15) :); have q110 := (Tropic.Mag.plus _ _ _ _ q89 _ (Tropic.Mag.plus _ _ _ _ q90 _ q109) :); have q111 := (Tropic.Mag.plus _ _ _ _
                              (Tropic.Mag.plus _ _ _ _ q87 _ q86) _ q110 :); have q112 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 13 q11 19 rfl rfl) _ _ (Tropic.spot_intro q4 q16 11 q9 19 rfl rfl) q45 q49 _ q111
                              (@Tropic.checked q4 q16 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q112 :)
                            have q114 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q16 4 q7 19 rfl rfl) q113
                            have q115 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 4)) q114 2
                            have q119 := fun (q82 : ¬Tropic.Cmp q4 q46 q9 q12) => have q83 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q16 12 q12 19 rfl rfl) q82 :); have q116 := (Tropic.Lin.plus _ _ _ _
                              (Tropic.Pack.spot (Nat.pow 19 12)) q83 _ q115 :); have q117 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q16 _ q9 _ q36) _ q116 :);
                              (Tropic.Lin.finish q4 q16 false q9 false (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.spot_intro q4 q16 11 q9 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                 (Nat.pow 19 4)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 13)) 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.times (Tropic.Pack.spot
                                 (Nat.pow 19 4)) 2))) q117 0 (@Tropic.checked q4 q16 _ 19 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q45) :)
                            have q120 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 11 q9 19 rfl rfl) _ _ (Tropic.spot_intro q4 q16 12 q12 19 rfl rfl) (Classical.byContradiction q119) (Tropic.Step.cmp_z _ _ _ _ q45) q64
                            have q129 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q16 _ _ q85) _ (@Tropic.Mag.plus q4 q16 _ _ (@Tropic.Mag.marked q4 q16 _ q14 _ (@Tropic.spot_intro q4 q16 17 _ 19 rfl rfl)
                              (@Tropic.Mag.rightMark q4 _ _ q14 (Tropic.Mag.leftMark _ _ _ _ q59))) _ (@Tropic.Mag.weak q4 q16 _ q46 q14 _ (Tropic.spot_intro q4 q16 16 q14 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q16 17 _ 19 rfl rfl)
                              (Tropic.Step.cost_lb q4 q14) (Tropic.Step.cmp_z _ _ _ _ q102) q64))
                            have q130 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 13 q11 19 rfl rfl) _ _ (Tropic.spot_intro q4 q16 16 q14 19 rfl rfl) q101 q49 _ q129 (@Tropic.checked q4 q16 _ 19 rfl rfl)
                            have q131 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q16 _ _ q85) _ (@Tropic.Mag.plus q4 q16 _ _ (@Tropic.Mag.marked q4 q16 _ q15 _ (@Tropic.spot_intro q4 q16 19 _ 19 rfl rfl)
                              (@Tropic.Mag.leftMark q4 _ q15 q13 q60)) _ (@Tropic.Mag.weak q4 q16 _ q46 q15 _ (Tropic.spot_intro q4 q16 18 q15 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q16 19 _ 19 rfl rfl) (Tropic.Step.cost_lb q4 q15)
                              (Tropic.Step.cmp_z _ _ _ _ q88) q64))
                            have q132 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 13 q11 19 rfl rfl) _ _ (Tropic.spot_intro q4 q16 18 q15 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _
                              (Params.ledge_gaps q2)))) q49 _ q131 (@Tropic.checked q4 q16 _ 19 rfl rfl)
                            have q139 := Tropic.spot_intro q4 q16 20 (Tropic.Op.sub q4 (Slot.t s) q13) 19 rfl rfl
                            have q140 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Slot.t s) q13)) (Tropic.Op.leSub q4 (Slot.t s) q13) (@And.right _ _ (@And.right _ _ l))
                            have q141 := Tropic.spot_intro q4 q16 21 (Tropic.Op.sub q4 (Slot.t t) q13) 19 rfl rfl
                            have q142 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Slot.t t) q13)) (Tropic.Op.leSub q4 (Slot.t t) q13) (@And.right _ _ (@And.right _ _ r))
                            have q143 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 20))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q139 q140) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 21)))
                              (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q141 q142)
                            have q148 := fun (q146 : ¬Tropic.Good q4 true false (HPrime.log p)) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q76) (Tropic.Step.sign_cover _ _ q146)
                            have q150 := fun (q40 : Tropic.Promo q4 true q12 q8) => have q55 := (Tropic.Step.cmp_link _ q46 _ _ (Tropic.Step.promo_cmp _ _ _ _ q40) q54 :); have q56 := (Tropic.Mag.ofMul _ _ _ _
                              (Tropic.spot_intro q4 q16 2 q5 19 rfl rfl) _ _ q50 _ _ (Tropic.spot_intro q4 q16 9 q8 19 rfl rfl) rfl q55 :); have q58 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 (Tropic.Mag.join q4
                              (Tropic.Mag.join q4 q15 q13) q14) q57) _ q56 :); have q66 := (Tropic.Mag.plus _ _ _ _ q58 _ (Tropic.Mag.plus _ _ _ _ q61 _ q65) :); have q124 := (fun (q121 : Tropic.Good q4 false false q5) =>
                              have q122 := (Tropic.Step.prod_left q4 q5 (HPrime.log p) q8 rfl q121 :); (Tropic.Step.cmp_link _ q46 _ _ (Tropic.Step.promo_cmp _ _ _ _ q40) q54 q122 :) :); have q135 := (fun
                              (q43 : Tropic.Promo q4 true q5 q13) => have q125 := (Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q4 q16 2 q5 19 rfl rfl) _ _ (Tropic.spot_intro q4 q16 15 q13 19 rfl rfl)
                              (Tropic.Step.promo_cmp _ _ _ _ q43) q124 q64 :); have q126 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q16 _ q46 q12 _ (Tropic.spot_intro q4 q16 12 q12 19 rfl rfl) q8 _
                              (Tropic.spot_intro q4 q16 9 q8 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q40) q54 q64) _ q125 :); have q127 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q81 _ q120) _ q126 :);
                              have q128 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 13 q11 19 rfl rfl) _ _ (Tropic.spot_intro q4 q16 11 q9 19 rfl rfl) q45 q49 _ (Tropic.Mag.plus _ _ _ _ q66 _ q127)
                              (@Tropic.checked q4 q16 _ 19 rfl rfl) :); have q133 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q128 q130) q132 :); have q134 := (Tropic.Mag.joinOut _ _ _ _ q133
                              (@Tropic.Mag.forceOut q4 q16 _ q57 q11 _ (Tropic.spot_intro q4 q16 13 q11 19 rfl rfl) q13 _ (Tropic.spot_intro q4 q16 15 q13 19 rfl rfl) q62 q49 _ (@Tropic.Mag.plus q4 q16 _ _
                              (@Tropic.Mag.ofUnit q4 q16 _ _ q85) _ (Tropic.Mag.plus _ _ _ _ q61 _ q65)) (@Tropic.checked q4 q16 _ 19 rfl rfl)) :); (Tropic.Mag.finish _ _ q134 :) :); have q136 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                              (Tropic.spot_intro q4 q16 15 q13 19 rfl rfl) q135 :); have q137 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15))) q136 2 :); have q138 := (Tropic.Lin.plus _ _ _ _ _
                              (Tropic.Lin.ofZero _ _ true q5 _ q42) _ q137 :); have q145 := (fun (q41 : ¬Tropic.Good q4 true true q5) => Tropic.Lin.finish q4 q16 true q5 true (Tropic.Pack.spot (Nat.pow 19 2))
                              (Tropic.spot_intro q4 q16 2 q5 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1)))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 20)) (Tropic.Pack.spot (Nat.pow 19 15))) (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 21)) (Tropic.Pack.spot (Nat.pow 19 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))))
                              (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 21)))))
                              (Tropic.Lin.plus _ _ _ _ _ q138 _ q143) 0 (@Tropic.checked q4 q16 _ 19 rfl rfl) q41 :); have q149 := (Tropic.Step.prod_sign q4 q5 (HPrime.log p) q8 rfl true false (Classical.byContradiction q145)
                              (Classical.byContradiction q148) :); (Tropic.Step.promo_sign _ _ _ _ q40 q149 :)
                            have q151 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q16 9 q8 19 rfl rfl) q150
                            have q152 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q8 x) e)
                            have q155 := fun (q153 : ¬Tropic.Good q4 true false q7) => Tropic.Op.scalePos _ _ _ _ q34 (Tropic.Step.sign_cover _ _ q153)
                            have q156 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q4 q16 4 q7 19 rfl rfl) (Classical.byContradiction q155)
                            have q157 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 4)) q156 2
                            have q158 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q27 q152) _ q157
                            have q159 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q151 _ q158
                            have q162 := fun (q160 : Tropic.Good q4 true true q12) => @Iff.mp (1 < q9) _ (Tropic.Op.ltNot q4 q11 q9) (And.left (Params.ledge_gaps q2)) (@Iff.mpr _ _ (Tropic.Op.leSub q4 q9 q11) q160)
                            have q164 := fun (q32 : ¬Tropic.Promo q4 false q12 q10) => have q38 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q16 10 q10 19 rfl rfl) q32 :); have q39 := (Tropic.Lin.plus _ _ _ _ _ q37
                              (Tropic.Pack.spot (Nat.pow 19 10)) q38 :); (Tropic.Lin.finish q4 q16 true q12 true (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.spot_intro q4 q16 12 q12 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 11)))
                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot
                                                                            (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                            (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                            (Tropic.Pack.spot (Nat.pow 19 4)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 13)) 1)))))) (Tropic.Pack.spot (Nat.pow 19 10)))
                                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.times (Tropic.Pack.spot
                                                                            (Nat.pow 19 4)) 2)))) (Tropic.Lin.plus _ _ _ _ _ q39 _ q159) 0 (@Tropic.checked q4 q16 _ 19 rfl rfl) q162 :)
                            have q165 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q164)
                            have q166 := @Iff.mpr _ (Tropic.Good q4 true true q10) (Tropic.Op.leSub q4 x q9) (Tropic.Step.sign_cover _ _ q165)
                            have q176 := fun (q1 : ¬Params.Slim q2 x) => have q167 := (fun (q31 : Tropic.Good q4 true false x) => q1 (@And.intro (0 ≤ x) _ q31 q166) :); have q169 := (fun (q25 : ¬Tropic.Promo q4 false x q8) =>
                              have q26 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q16 9 q8 19 rfl rfl) q25 :); have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 9)) q26 (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 19 7))) (Tropic.Lin.ofGood _ _ _ x _ _ _ q27 q28) :); have q30 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q16 _ x _ (@Tropic.Lin.radd q4 q16 _ _ (@Tropic.spot_intro q4 q16 7 _ 19 rfl rfl) x _
                              (Tropic.spot_intro q4 q16 8 x 19 rfl rfl) q8 _ (@Tropic.spot_intro q4 q16 9 q8 19 rfl rfl) (@Tropic.Op.subRow q4 q8 x))) _ q29 :); (Tropic.Lin.finish q4 q16 true x false (Tropic.Pack.spot (Nat.pow 19 8))
                              (Tropic.spot_intro q4 q16 8 x 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) q30 0 (@Tropic.checked q4 q16 _ 19 rfl rfl) q167 :) :); have q172 := (fun
                              (q24 : Tropic.Good q4 true false q5) => have q170 := (Tropic.Step.prod_sign q4 q5 (HPrime.log p) q8 rfl false false q24 (Classical.byContradiction q148) :); (Tropic.Step.promo_sign _ _ _ _
                              (Classical.byContradiction q169) q170 :) :); have q173 := (Tropic.Lin.ofGood _ _ true (Slot.t s) true _ _ (Tropic.spot_intro q4 q16 2 q5 19 rfl rfl) (Tropic.Step.sign_cover _ _ q172) :);
                              have q174 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 1)) q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q173 :);
                              (Tropic.Lin.finish q4 q16 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 19 0)) (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                 (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 19 2))))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q174) 0 (@Tropic.checked q4 q16 _ 19 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ _) (@Slot.t_pos s)) :)
                            exact Classical.byContradiction q176)
  have w := z.slim_width hx
  have arc := slot_slice p s
  have share_eq (m : z.G.R) : m * z.G.res (x * share p s.a s.b) =
      m * z.G.res s.mu + m * z.G.res t.mu := by
    have same : share p t.a t.b = share p s.a s.b := by unfold share; rw [h.ratioBands]
    rw [← mul_add, ← Scale.res_add (by (set_option backward.isDefEq.respectTransparency false in
                                        let q2 := z.toParams
                                        let q3 := q2.toSettings
                                        let q4 := q3.G
                                        have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                        let q7 := Scale.v (Params.bigger q2)
                                        let q8 := q3.bar
                                        let q9 := Tropic.Step.one q6
                                        have q10 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q8 q9) (@Iff.refl _) (@And.right _ _ (@Params.gaps_bigger q2))
                                        let q11 := Scale.v q3.r
                                        have q12 := Tropic.Step.cmp_link q6 q11 q8 q9 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                        let q14 := Tropic.Step.zero q6
                                        have q16 := fun (q13 : Tropic.Good q6 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) (Tropic.Op.ltNot q6 q14 (Slot.t s)) (Slot.t_pos s)
                                          (Tropic.Step.of_zero q6 (Slot.t s) true q13)
                                        let q18 := HB.ell (Slot.I s)
                                        have q20 := fun (q17 : Tropic.Good q6 false false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q6 true true q18) (Tropic.Op.ltNot q6 q14 q18) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q6 q18 true q17)
                                        have q21 := Tropic.Step.prod_nz q6 (Slot.t s) q18 (Slot.t s * Slot.ell s) rfl q16 q20
                                        let q22 := Params.slotCap q2
                                        let q23 := Params.floorWide q2
                                        let q24 := Scale.v (Params.basic q2)
                                        let q25 := Params.ledge q2
                                        let q26 := Params.loft q2
                                        let q27 := Scale.v q3.h
                                        let q28 := Tropic.Op.sub q6 (Slot.t s) q22
                                        let q29 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 10 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => Slot.t s * Slot.ell s) (Tropic.fork q6 2 (fun h =>
                                                                           Slot.t s) (Tropic.fork q6 3 (fun h => q18) fun h => Tropic.Step.cost q6 q22))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q22) (Tropic.fork q6 6 (fun h => q23)
                                                                           fun h => Tropic.Step.cost q6 q23)) (Tropic.fork q6 8 (fun h => q24) (Tropic.fork q6 9 (fun h => Tropic.Step.cost q6 q24) fun h => q25)))) (Tropic.fork q6 16
                                          (Tropic.fork q6 13 (Tropic.fork q6 11 (fun h => Tropic.Step.cost q6 q25) (Tropic.fork q6 12 (fun h => q26) fun h => Tropic.Step.cost q6 q26)) (Tropic.fork q6 14 (fun h => q7) (Tropic.fork q6 15
                                          (fun h => Tropic.Step.cost q6 q7) fun h => q8))) (Tropic.fork q6 19 (Tropic.fork q6 17 (fun h => q27) (Tropic.fork q6 18 (fun h => Tropic.Step.cost q6 q27) fun h => Scale.v q4)) (Tropic.fork q6 20
                                          (fun h => Tropic.Step.cost q6 (Scale.v q4)) (Tropic.fork q6 21 (fun h => q28) fun h => Tropic.Op.sub q6 q9 q18)))) }
                                        have q30 := Tropic.spot_intro q6 q29 1 (Slot.t s * Slot.ell s) 13 rfl rfl
                                        have q31 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Slot.t s * Slot.ell s)
                                        have q32 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q29 2 (Slot.t s) 13 rfl rfl) _ _ (Tropic.spot_intro q6 q29 3 q18 13 rfl rfl) _ _ q30 q31 q21
                                        let q33 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6
                                          (Scale.v q4) q22) q23) q24) q25) q26) q7) q11) q27
                                        have q34 := Tropic.Mag.leftMark q6 q33 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6
                                          (Scale.v q4) q22) q23) q24) q25) q26) q7) q11) q27 (Tropic.Mag.rootMark q6 q33)
                                        have q35 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q34)
                                        have q36 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q35)
                                        have q37 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q36)
                                        have q38 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q29 4 _ 13 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q37)
                                        have q39 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q32) _ q38
                                        let q40 := Scale.v q3.u
                                        have q41 := @Iff.mp _ (¬Tropic.Cmp q6 q40 q22 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                        have q42 := Tropic.spot_intro q6 q29 4 (Tropic.Step.cost q6 q22) 13 rfl rfl
                                        let q43 := Tropic.Step.two q6
                                        have q44 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q6 q29 5 q22 13 rfl rfl) _ _ q42 (Tropic.Step.cost_lb q6 q22) (Tropic.Step.cmp_z _ _ _ _ q41) (Tropic.Mag.twoMark q6 q33)
                                        have q47 := @Iff.mp _ (Tropic.Good q6 true true q28) (Tropic.Op.leSub q6 (Slot.t s) q22) (@And.right _ _ (@And.right _ _ l))
                                        have q48 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q6 q29 21 q28 13 rfl rfl) q47
                                        have q52 := fun (q45 : ¬Tropic.Promo q6 true (Slot.t s) q22) => have q46 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q29 5 q22 13 rfl rfl) q45 :); have q49 := (Tropic.Lin.plus _ _ _ _
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q46 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 21))) q48 :); have q50 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q29 _ _ _
                                          (@Tropic.Lin.radd q6 q29 q28 _ (@Tropic.spot_intro q6 q29 21 q28 13 rfl rfl) q22 _ (Tropic.spot_intro q6 q29 5 q22 13 rfl rfl) _ _ (Tropic.spot_intro q6 q29 2 (Slot.t s) 13 rfl rfl)
                                          (@Tropic.Op.subRow q6 _ q22))) _ q49 :); (Tropic.Lin.finish q6 q29 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q6 q29 2 (Slot.t s) 13 rfl rfl) (Tropic.Pack.plus
                                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 21)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                      (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 21))))) q50 0
                                                                                      (@Tropic.checked q6 q29 _ 13 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q14 (Slot.t s)) (Slot.t_pos s)) :)
                                        have q53 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q52)
                                        have q54 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q6 q29 2 (Slot.t s) 13 rfl rfl) _ _ (Tropic.spot_intro q6 q29 5 q22 13 rfl rfl) q53 q16 (Tropic.Mag.twoMark q6 q33)
                                        have q56 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q6 q29 _ (@Tropic.Lin.radd q6 q29 _ _ (@Tropic.spot_intro q6 q29 22 _ 13 rfl rfl) q18 _ (Tropic.spot_intro q6 q29 3 q18 13 rfl rfl) q9 _
                                          (Tropic.spot_intro q6 q29 0 q9 13 rfl rfl) (@Tropic.Op.subRow q6 q9 q18)))
                                        have q60 := fun (q58 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q9 q18)) => @Iff.mp (q18 < 1) _ (Tropic.Op.ltNot q6 q18 q9) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q9 q18)
                                          (@Tropic.Step.sign_cover q6 _ q58))
                                        have q61 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q6 q29 22 _ 13 rfl rfl) (Classical.byContradiction q60)
                                        have q64 := fun (q55 : ¬Tropic.Cmp q6 q43 q18 q9) => have q57 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q29 0 q9 13 rfl rfl) q55 :); have q62 := (Tropic.Lin.plus _ _ _ _
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q57 (Tropic.Pack.spot (Nat.pow 13 22)) q61 :);
                                          (Tropic.Lin.finish q6 q29 true q18 true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q6 q29 3 q18 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 13 22)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))
                                             (Tropic.Pack.spot (Nat.pow 13 22)))) (Tropic.Lin.plus _ _ _ _ _ q56 _ q62) 0 (@Tropic.checked q6 q29 _ 13 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q14 q18) (HB.ell_pos (Slot.I s))) :)
                                        have q65 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 3 q18 13 rfl rfl) _ _ (Tropic.spot_intro q6 q29 0 q9 13 rfl rfl) (Classical.byContradiction q64) q20 (Tropic.Mag.twoMark q6 q33)
                                        have q66 := Tropic.Mag.plus _ _ _ _ q44 _ (Tropic.Mag.plus _ _ _ _ q54 _ q65)
                                        have q67 := Tropic.checked q6 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                          (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
                                        have q69 := @Iff.mp _ (¬Tropic.Cmp q6 q22 q23 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                        have q70 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q29 0 q9 13 rfl rfl)
                                        have q71 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q29 7 _ 13 rfl rfl) (@Tropic.Mag.rightMark q6 q33 _ q23 (Tropic.Mag.leftMark _ _ _ _ q36))
                                        have q72 := @Iff.mp _ (¬Tropic.Cmp q6 q40 q23 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                        have q73 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q6 q29 6 q23 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 7 _ 13 rfl rfl) (Tropic.Step.cost_lb q6 q23) (Tropic.Step.cmp_z _ _ _ _ q72)
                                          (Tropic.Mag.twoMark q6 q33)
                                        have q74 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q70) _ (Tropic.Mag.plus _ _ _ _ q71 _ q73)
                                        have q75 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q29 6 q23 13 rfl rfl) q69 q12 _ q74 (@Tropic.checked q6 q29 _ 13 rfl rfl)
                                        have q76 := @Iff.mp _ (¬Tropic.Cmp q6 q23 q24 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.ledge_gaps q2)))
                                        have q77 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q29 9 _ 13 rfl rfl) (@Tropic.Mag.rightMark q6 q33 _ q24 q36)
                                        have q78 := @Iff.mp _ (¬Tropic.Cmp q6 q40 q24 q9) (@Iff.refl _) (@And.left _ _ (@Params.gaps_basic q2))
                                        have q79 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q6 q29 8 q24 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 9 _ 13 rfl rfl) (Tropic.Step.cost_lb q6 q24) (Tropic.Step.cmp_z _ _ _ _ q78)
                                          (Tropic.Mag.twoMark q6 q33)
                                        have q80 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q70) _ (Tropic.Mag.plus _ _ _ _ q77 _ q79)
                                        have q81 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q29 8 q24 13 rfl rfl) q76 q12 _ q80 (@Tropic.checked q6 q29 _ 13 rfl rfl)
                                        have q83 := And.left (@And.right _ _ (@And.right _ _ (@Params.ledge_gaps q2)))
                                        have q84 := @Iff.mp _ (¬Tropic.Cmp q6 q24 q25 q9) (@Iff.refl _) q83
                                        have q85 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q70) _ (@Tropic.Mag.plus q6 q29 q33 _ (@Tropic.Mag.marked q6 q29 q33 q25 _ (@Tropic.spot_intro q6 q29 11 _ 13 rfl rfl)
                                          (@Tropic.Mag.rightMark q6 q33 _ q25 (Tropic.Mag.leftMark _ _ _ _ q35))) _ (@Tropic.Mag.weak q6 q29 q33 q43 q25 _ (Tropic.spot_intro q6 q29 10 q25 13 rfl rfl) _ _
                                          (@Tropic.spot_intro q6 q29 11 _ 13 rfl rfl) (@Tropic.Step.cost_lb q6 q25) (@Tropic.Step.cmp_z q6 q24 q25 q9 q84) (Tropic.Mag.twoMark q6 q33)))
                                        have q86 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q29 10 q25 13 rfl rfl) q84 q12 _ q85 (@Tropic.checked q6 q29 _ 13 rfl rfl)
                                        have q87 := And.right (@And.right _ _ (@And.right _ _ (@Params.ledge_gaps q2)))
                                        have q88 := @Iff.mp _ (¬Tropic.Cmp q6 q25 q26 q9) (@Iff.refl _) q87
                                        have q89 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q29 13 _ 13 rfl rfl) (@Tropic.Mag.rightMark q6 q33 _ q26 q35)
                                        have q90 := @Iff.mp _ (¬Tropic.Cmp q6 q24 q26 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.loft_gaps q2)))
                                        have q91 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q6 q29 12 q26 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 13 _ 13 rfl rfl) (Tropic.Step.cost_lb q6 q26) (Tropic.Step.cmp_z _ _ _ _ q90)
                                          (Tropic.Mag.twoMark q6 q33)
                                        have q92 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q70) _ (Tropic.Mag.plus _ _ _ _ q89 _ q91)
                                        have q93 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q29 12 q26 13 rfl rfl) q88 q12 _ q92 (@Tropic.checked q6 q29 _ 13 rfl rfl)
                                        have q95 := @Iff.mp _ (¬Tropic.Cmp q6 q26 q7 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.loft_gaps q2)))
                                        have q96 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q29 15 _ 13 rfl rfl) (@Tropic.Mag.rightMark q6 q33 _ q7 (Tropic.Mag.leftMark _ _ _ _ q34))
                                        have q97 := @Iff.mp _ (¬Tropic.Cmp q6 q24 q7 q9) (@Iff.refl _) (@And.left _ _ (@Params.gaps_bigger q2))
                                        have q98 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q6 q29 14 q7 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 15 _ 13 rfl rfl) (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q97)
                                          (Tropic.Mag.twoMark q6 q33)
                                        have q99 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q70) _ (Tropic.Mag.plus _ _ _ _ q96 _ q98)
                                        have q100 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q29 14 q7 13 rfl rfl) q95 q12 _ q99 (@Tropic.checked q6 q29 _ 13 rfl rfl)
                                        have q101 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 16 q8 13 rfl rfl) _ _ (Tropic.spot_intro q6 q29 0 q9 13 rfl rfl) (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                          (@Tropic.Mag.rightMark q6 q33 _ q11 q34)
                                        have q102 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q29 16 q8 13 rfl rfl) q10 q12 _ q101 (@Tropic.checked q6 q29 _ 13 rfl rfl)
                                        have q104 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                        have q105 := @Iff.mp _ (¬Tropic.Cmp q6 q11 q27 q9) (@Iff.refl _) (And.left (And.right q104))
                                        have q106 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q70) _ (@Tropic.Mag.plus q6 q29 q33 _ (@Tropic.Mag.marked q6 q29 q33 q27 _ (@Tropic.spot_intro q6 q29 18 _ 13 rfl rfl)
                                          (@Tropic.Mag.rightMark q6 q33 _ q27 (Tropic.Mag.rootMark q6 q33))) _ (@Tropic.Mag.weak q6 q29 q33 q43 q27 _ (Tropic.spot_intro q6 q29 17 q27 13 rfl rfl) _ _
                                          (@Tropic.spot_intro q6 q29 18 _ 13 rfl rfl) (@Tropic.Step.cost_lb q6 q27) (@Tropic.Step.cmp_z q6 q11 q27 q9 q105) (Tropic.Mag.twoMark q6 q33)))
                                        have q107 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q29 17 q27 13 rfl rfl) q105 q12 _ q106 (@Tropic.checked q6 q29 _ 13 rfl rfl)
                                        have q108 := Tropic.Mag.weak _ _ _ q43 _ _ (@Tropic.spot_intro q6 q29 19 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 20 _ 13 rfl rfl) (@Tropic.Step.cost_lb q6 _) (@Tropic.Step.cmp_z q6 q27 _ q9
                                          (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q104)))) (Tropic.Mag.twoMark q6 q33)
                                        have q109 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q29 q33 _ _ (@Tropic.spot_intro q6 q29 20 _ 13 rfl rfl) (@Tropic.Mag.leftMark q6 q33 _ q22 q37)) _ q108
                                        have q110 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q70) _ q109
                                        have q111 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 0 q9 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 19 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                          (And.right q104))) q12 _ q110 (@Tropic.checked q6 q29 _ 13 rfl rfl)
                                        have q113 := fun (q1 : ¬Scale.Mod q4 (Slot.mu s)) => have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 0 q9 13 rfl rfl) _ _ q30 q1 q12 _
                                          (Tropic.Mag.plus _ _ _ _ q39 _ q66) q67 :); have q82 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q68 q75) q81 :); have q94 := (Tropic.Mag.joinOut _ _ _ _
                                          (Tropic.Mag.joinOut _ _ _ _ q82 q86) q93 :); have q103 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q94 q100) q102 :); have q112 := (Tropic.Mag.joinOut _ _ _ _
                                          (Tropic.Mag.joinOut _ _ _ _ q103 q107) q111 :); (Tropic.Mag.finish _ _ q112 :)
                                        exact Classical.byContradiction q113)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                    let q2 := z.toParams
                                                                                    let q3 := q2.toSettings
                                                                                    let q4 := q3.G
                                                                                    have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                    let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                    let q7 := Scale.v (Params.bigger q2)
                                                                                    let q8 := q3.bar
                                                                                    let q9 := Tropic.Step.one q6
                                                                                    have q10 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q8 q9) (@Iff.refl _) (@And.right _ _ (@Params.gaps_bigger q2))
                                                                                    let q11 := Scale.v q3.r
                                                                                    have q12 := Tropic.Step.cmp_link q6 q11 q8 q9 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                                                    let q14 := Tropic.Step.zero q6
                                                                                    have q16 := fun (q13 : Tropic.Good q6 false false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q6 true true (Slot.t t)) (Tropic.Op.ltNot q6 q14
                                                                                      (Slot.t t)) (Slot.t_pos t) (Tropic.Step.of_zero q6 (Slot.t t) true q13)
                                                                                    let q18 := HB.ell (Slot.I t)
                                                                                    have q20 := fun (q17 : Tropic.Good q6 false false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q6 true true q18) (Tropic.Op.ltNot q6 q14 q18) (HB.ell_pos
                                                                                      (Slot.I t)) (Tropic.Step.of_zero q6 q18 true q17)
                                                                                    have q21 := Tropic.Step.prod_nz q6 (Slot.t t) q18 (Slot.t t * Slot.ell t) rfl q16 q20
                                                                                    let q22 := Params.slotCap q2
                                                                                    let q23 := Params.floorWide q2
                                                                                    let q24 := Scale.v (Params.basic q2)
                                                                                    let q25 := Params.ledge q2
                                                                                    let q26 := Params.loft q2
                                                                                    let q27 := Scale.v q3.h
                                                                                    let q28 := Tropic.Op.sub q6 (Slot.t t) q22
                                                                                    let q29 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 10 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h =>
                                                                                                                       Slot.t t * Slot.ell t) (Tropic.fork q6 2 (fun h => Slot.t t) (Tropic.fork q6 3 (fun h => q18) fun h =>
                                                                                                                       Tropic.Step.cost q6 q22))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q22) (Tropic.fork q6 6 (fun h => q23) fun h =>
                                                                                                                       Tropic.Step.cost q6 q23)) (Tropic.fork q6 8 (fun h => q24) (Tropic.fork q6 9 (fun h => Tropic.Step.cost q6 q24) fun h =>
                                                                                                                       q25)))) (Tropic.fork q6 16 (Tropic.fork q6 13 (Tropic.fork q6 11 (fun h => Tropic.Step.cost q6 q25) (Tropic.fork q6 12
                                                                                      (fun h => q26) fun h => Tropic.Step.cost q6 q26)) (Tropic.fork q6 14 (fun h => q7) (Tropic.fork q6 15 (fun h => Tropic.Step.cost q6 q7) fun h => q8)))
                                                                                      (Tropic.fork q6 19 (Tropic.fork q6 17 (fun h => q27) (Tropic.fork q6 18 (fun h => Tropic.Step.cost q6 q27) fun h => Scale.v q4)) (Tropic.fork q6 20
                                                                                      (fun h => Tropic.Step.cost q6 (Scale.v q4)) (Tropic.fork q6 21 (fun h => q28) fun h => Tropic.Op.sub q6 q9 q18)))) }
                                                                                    have q30 := Tropic.spot_intro q6 q29 1 (Slot.t t * Slot.ell t) 13 rfl rfl
                                                                                    have q31 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Slot.t t * Slot.ell t)
                                                                                    have q32 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q29 2 (Slot.t t) 13 rfl rfl) _ _ (Tropic.spot_intro q6 q29 3 q18 13 rfl rfl) _ _ q30 q31 q21
                                                                                    let q33 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6
                                                                                      (Tropic.Mag.join q6 (Scale.v q4) q22) q23) q24) q25) q26) q7) q11) q27
                                                                                    have q34 := Tropic.Mag.leftMark q6 q33 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6
                                                                                      (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q4) q22) q23) q24) q25) q26) q7) q11) q27 (Tropic.Mag.rootMark q6 q33)
                                                                                    have q35 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q34)
                                                                                    have q36 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q35)
                                                                                    have q37 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q36)
                                                                                    have q38 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q29 4 _ 13 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q37)
                                                                                    have q39 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q32) _ q38
                                                                                    let q40 := Scale.v q3.u
                                                                                    have q41 := @Iff.mp _ (¬Tropic.Cmp q6 q40 q22 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                                    have q42 := Tropic.spot_intro q6 q29 4 (Tropic.Step.cost q6 q22) 13 rfl rfl
                                                                                    let q43 := Tropic.Step.two q6
                                                                                    have q44 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q6 q29 5 q22 13 rfl rfl) _ _ q42 (Tropic.Step.cost_lb q6 q22) (Tropic.Step.cmp_z _ _ _ _ q41)
                                                                                      (Tropic.Mag.twoMark q6 q33)
                                                                                    have q47 := @Iff.mp _ (Tropic.Good q6 true true q28) (Tropic.Op.leSub q6 (Slot.t t) q22) (@And.right _ _ (@And.right _ _ r))
                                                                                    have q48 := Tropic.Lin.ofGood _ _ _ (Slot.t t) _ _ _ (Tropic.spot_intro q6 q29 21 q28 13 rfl rfl) q47
                                                                                    have q52 := fun (q45 : ¬Tropic.Promo q6 true (Slot.t t) q22) => have q46 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                      (Tropic.spot_intro q6 q29 5 q22 13 rfl rfl) q45 :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q46
                                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 21))) q48 :); have q50 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q29 _ _ _
                                                                                      (@Tropic.Lin.radd q6 q29 q28 _ (@Tropic.spot_intro q6 q29 21 q28 13 rfl rfl) q22 _ (Tropic.spot_intro q6 q29 5 q22 13 rfl rfl) _ _
                                                                                      (Tropic.spot_intro q6 q29 2 (Slot.t t) 13 rfl rfl) (@Tropic.Op.subRow q6 _ q22))) _ q49 :);
                                                                                      (Tropic.Lin.finish q6 q29 true (Slot.t t) true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q6 q29 2 (Slot.t t) 13 rfl rfl) (Tropic.Pack.plus
                                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 21)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                         (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 21))))) q50 0
                                                                                         (@Tropic.checked q6 q29 _ 13 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q14 (Slot.t t)) (Slot.t_pos t)) :)
                                                                                    have q53 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q52)
                                                                                    have q54 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q6 q29 2 (Slot.t t) 13 rfl rfl) _ _ (Tropic.spot_intro q6 q29 5 q22 13 rfl rfl) q53 q16
                                                                                      (Tropic.Mag.twoMark q6 q33)
                                                                                    have q56 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q6 q29 _ (@Tropic.Lin.radd q6 q29 _ _ (@Tropic.spot_intro q6 q29 22 _ 13 rfl rfl) q18 _
                                                                                      (Tropic.spot_intro q6 q29 3 q18 13 rfl rfl) q9 _ (Tropic.spot_intro q6 q29 0 q9 13 rfl rfl) (@Tropic.Op.subRow q6 q9 q18)))
                                                                                    have q60 := fun (q58 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q9 q18)) => @Iff.mp (q18 < 1) _ (Tropic.Op.ltNot q6 q18 q9) (Slot.ell_lt t)
                                                                                      (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q9 q18) (@Tropic.Step.sign_cover q6 _ q58))
                                                                                    have q61 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q6 q29 22 _ 13 rfl rfl) (Classical.byContradiction q60)
                                                                                    have q64 := fun (q55 : ¬Tropic.Cmp q6 q43 q18 q9) => have q57 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q29 0 q9 13 rfl rfl) q55 :);
                                                                                      have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q57 (Tropic.Pack.spot (Nat.pow 13 22)) q61 :);
                                                                                      (Tropic.Lin.finish q6 q29 true q18 true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q6 q29 3 q18 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 22)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                         (Nat.pow 13 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.spot (Nat.pow 13 22))))
                                                                                         (Tropic.Lin.plus _ _ _ _ _ q56 _ q62) 0 (@Tropic.checked q6 q29 _ 13 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q14 q18) (HB.ell_pos (Slot.I t))) :)
                                                                                    have q65 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 3 q18 13 rfl rfl) _ _ (Tropic.spot_intro q6 q29 0 q9 13 rfl rfl)
                                                                                      (Classical.byContradiction q64) q20 (Tropic.Mag.twoMark q6 q33)
                                                                                    have q66 := Tropic.Mag.plus _ _ _ _ q44 _ (Tropic.Mag.plus _ _ _ _ q54 _ q65)
                                                                                    have q67 := Tropic.checked q6 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                      (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot
                                                                                      (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus
                                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                      (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
                                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
                                                                                    have q69 := @Iff.mp _ (¬Tropic.Cmp q6 q22 q23 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                                    have q70 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q29 0 q9 13 rfl rfl)
                                                                                    have q71 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q29 7 _ 13 rfl rfl) (@Tropic.Mag.rightMark q6 q33 _ q23 (Tropic.Mag.leftMark _ _ _ _ q36))
                                                                                    have q72 := @Iff.mp _ (¬Tropic.Cmp q6 q40 q23 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                                    have q73 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q6 q29 6 q23 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 7 _ 13 rfl rfl)
                                                                                      (Tropic.Step.cost_lb q6 q23) (Tropic.Step.cmp_z _ _ _ _ q72) (Tropic.Mag.twoMark q6 q33)
                                                                                    have q74 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q70) _ (Tropic.Mag.plus _ _ _ _ q71 _ q73)
                                                                                    have q75 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q29 6 q23 13 rfl rfl) q69 q12 _ q74
                                                                                      (@Tropic.checked q6 q29 _ 13 rfl rfl)
                                                                                    have q76 := @Iff.mp _ (¬Tropic.Cmp q6 q23 q24 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.ledge_gaps q2)))
                                                                                    have q77 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q29 9 _ 13 rfl rfl) (@Tropic.Mag.rightMark q6 q33 _ q24 q36)
                                                                                    have q78 := @Iff.mp _ (¬Tropic.Cmp q6 q40 q24 q9) (@Iff.refl _) (@And.left _ _ (@Params.gaps_basic q2))
                                                                                    have q79 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q6 q29 8 q24 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 9 _ 13 rfl rfl)
                                                                                      (Tropic.Step.cost_lb q6 q24) (Tropic.Step.cmp_z _ _ _ _ q78) (Tropic.Mag.twoMark q6 q33)
                                                                                    have q80 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q70) _ (Tropic.Mag.plus _ _ _ _ q77 _ q79)
                                                                                    have q81 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q29 8 q24 13 rfl rfl) q76 q12 _ q80
                                                                                      (@Tropic.checked q6 q29 _ 13 rfl rfl)
                                                                                    have q83 := And.left (@And.right _ _ (@And.right _ _ (@Params.ledge_gaps q2)))
                                                                                    have q84 := @Iff.mp _ (¬Tropic.Cmp q6 q24 q25 q9) (@Iff.refl _) q83
                                                                                    have q85 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q70) _ (@Tropic.Mag.plus q6 q29 q33 _ (@Tropic.Mag.marked q6 q29 q33 q25 _
                                                                                      (@Tropic.spot_intro q6 q29 11 _ 13 rfl rfl) (@Tropic.Mag.rightMark q6 q33 _ q25 (Tropic.Mag.leftMark _ _ _ _ q35))) _
                                                                                      (@Tropic.Mag.weak q6 q29 q33 q43 q25 _ (Tropic.spot_intro q6 q29 10 q25 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 11 _ 13 rfl rfl)
                                                                                      (@Tropic.Step.cost_lb q6 q25) (@Tropic.Step.cmp_z q6 q24 q25 q9 q84) (Tropic.Mag.twoMark q6 q33)))
                                                                                    have q86 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q29 10 q25 13 rfl rfl) q84 q12 _ q85
                                                                                      (@Tropic.checked q6 q29 _ 13 rfl rfl)
                                                                                    have q87 := And.right (@And.right _ _ (@And.right _ _ (@Params.ledge_gaps q2)))
                                                                                    have q88 := @Iff.mp _ (¬Tropic.Cmp q6 q25 q26 q9) (@Iff.refl _) q87
                                                                                    have q89 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q29 13 _ 13 rfl rfl) (@Tropic.Mag.rightMark q6 q33 _ q26 q35)
                                                                                    have q90 := @Iff.mp _ (¬Tropic.Cmp q6 q24 q26 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.loft_gaps q2)))
                                                                                    have q91 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q6 q29 12 q26 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 13 _ 13 rfl rfl)
                                                                                      (Tropic.Step.cost_lb q6 q26) (Tropic.Step.cmp_z _ _ _ _ q90) (Tropic.Mag.twoMark q6 q33)
                                                                                    have q92 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q70) _ (Tropic.Mag.plus _ _ _ _ q89 _ q91)
                                                                                    have q93 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q29 12 q26 13 rfl rfl) q88 q12 _ q92
                                                                                      (@Tropic.checked q6 q29 _ 13 rfl rfl)
                                                                                    have q95 := @Iff.mp _ (¬Tropic.Cmp q6 q26 q7 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.loft_gaps q2)))
                                                                                    have q96 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q29 15 _ 13 rfl rfl) (@Tropic.Mag.rightMark q6 q33 _ q7 (Tropic.Mag.leftMark _ _ _ _ q34))
                                                                                    have q97 := @Iff.mp _ (¬Tropic.Cmp q6 q24 q7 q9) (@Iff.refl _) (@And.left _ _ (@Params.gaps_bigger q2))
                                                                                    have q98 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q6 q29 14 q7 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 15 _ 13 rfl rfl)
                                                                                      (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q97) (Tropic.Mag.twoMark q6 q33)
                                                                                    have q99 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q70) _ (Tropic.Mag.plus _ _ _ _ q96 _ q98)
                                                                                    have q100 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q29 14 q7 13 rfl rfl) q95 q12 _ q99
                                                                                      (@Tropic.checked q6 q29 _ 13 rfl rfl)
                                                                                    have q101 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 16 q8 13 rfl rfl) _ _ (Tropic.spot_intro q6 q29 0 q9 13 rfl rfl) (@And.right _ _
                                                                                      (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.rightMark q6 q33 _ q11 q34)
                                                                                    have q102 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q29 16 q8 13 rfl rfl) q10 q12 _ q101
                                                                                      (@Tropic.checked q6 q29 _ 13 rfl rfl)
                                                                                    have q104 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                                    have q105 := @Iff.mp _ (¬Tropic.Cmp q6 q11 q27 q9) (@Iff.refl _) (And.left (And.right q104))
                                                                                    have q106 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q70) _ (@Tropic.Mag.plus q6 q29 q33 _ (@Tropic.Mag.marked q6 q29 q33 q27 _
                                                                                      (@Tropic.spot_intro q6 q29 18 _ 13 rfl rfl) (@Tropic.Mag.rightMark q6 q33 _ q27 (Tropic.Mag.rootMark q6 q33))) _ (@Tropic.Mag.weak q6 q29 q33 q43 q27 _
                                                                                      (Tropic.spot_intro q6 q29 17 q27 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 18 _ 13 rfl rfl) (@Tropic.Step.cost_lb q6 q27)
                                                                                      (@Tropic.Step.cmp_z q6 q11 q27 q9 q105) (Tropic.Mag.twoMark q6 q33)))
                                                                                    have q107 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q29 17 q27 13 rfl rfl) q105 q12 _ q106
                                                                                      (@Tropic.checked q6 q29 _ 13 rfl rfl)
                                                                                    have q108 := Tropic.Mag.weak _ _ _ q43 _ _ (@Tropic.spot_intro q6 q29 19 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 20 _ 13 rfl rfl)
                                                                                      (@Tropic.Step.cost_lb q6 _) (@Tropic.Step.cmp_z q6 q27 _ q9 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q104)))) (Tropic.Mag.twoMark q6 q33)
                                                                                    have q109 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q29 q33 _ _ (@Tropic.spot_intro q6 q29 20 _ 13 rfl rfl)
                                                                                      (@Tropic.Mag.leftMark q6 q33 _ q22 q37)) _ q108
                                                                                    have q110 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q70) _ q109
                                                                                    have q111 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 0 q9 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 19 _ 13 rfl rfl) (@Iff.mp _ _
                                                                                      (@Iff.refl _) (@And.right _ _ (And.right q104))) q12 _ q110 (@Tropic.checked q6 q29 _ 13 rfl rfl)
                                                                                    have q113 := fun (q1 : ¬Scale.Mod q4 (Slot.mu t)) => have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                      (Tropic.spot_intro q6 q29 0 q9 13 rfl rfl) _ _ q30 q1 q12 _ (Tropic.Mag.plus _ _ _ _ q39 _ q66) q67 :); have q82 := (Tropic.Mag.joinOut _ _ _ _
                                                                                      (Tropic.Mag.joinOut _ _ _ _ q68 q75) q81 :); have q94 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q82 q86) q93 :);
                                                                                      have q103 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q94 q100) q102 :); have q112 := (Tropic.Mag.joinOut _ _ _ _
                                                                                      (Tropic.Mag.joinOut _ _ _ _ q103 q107) q111 :); (Tropic.Mag.finish _ _ q112 :)
                                                                                    exact Classical.byContradiction q113)),← slot_share p s,← slot_share p t,
      same, ← e, add_mul, add_mul]
  rw [← z.ey_joint h w e]
  refine sub_saturation _ (z.arc_free_mass hp w s.a_pos s.lt.le arc.2.2) ?_
    (u.arc_free hp hx arc) ?_ (Hom.image_le_range ..)
    (half_lt_self z.B_pos) ?_ ?_
  · change Obj.Free _ _ (_ * z.G.res (x * share p s.a s.b))
    rw [share_eq]
    exact Free.prod (z.free_Y_mass l hp z.valid_canon) (z.free_Y_mass r hp z.valid_canon)
  · rw [share_eq]
    exact (u.free_knot l hp _).prod (u.free_knot r hp _)
  · rw [z.ey_joint h w e]; exact z.half_joint h
  apply le_trans (Hom.image_mono _ (u.arc hp hx s.a_pos s.b))
  rw [Hom.image_le]; intro _ y hy
  rw [Hom.mem_preimage,Hom.pair_apply,Sub.mem_prod]
  simp
  exact ⟨u.ey l hp w (Hom.mem_image_of_mem _ hy),u.ey r hp w (Hom.mem_image_of_mem _ hy)⟩

end Sync

end OAI.NumberTheory.RankCircuits.Square
