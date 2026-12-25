-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Gauge.Basic
public import OAI.NumberTheory.ShaFiniteness.Op.Space
public import OAI.NumberTheory.ShaFiniteness.Op.Block

/-!
# Padding ports
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Gauge
open Filter OAI.NumberTheory.RankCircuits NSA Growth

set_option synthInstance.maxSize 4096

open Pas
variable {D : Script} {g : Gauge D}

structure Pad (g : Gauge D) where
  R : ℕ
  enough : Module.finrank ℚ D.K < R
  port : HP D.S (fixed (Fin R))
  orth : hpOrth port g.port

theorem smallPort (g : Gauge D) (h : Room D.S D.n) : SmallPort (HFin g.J) D.n := by
  constructor <;> rw [hcard_hFin]
  · have d := h.dyadic
    have hs : Nonempty D.S := inferInstance
    suffices ∀ _ : HP D.S (HFin g.J), PowTwo g.J from this g.port
    (suffices q0 : ∀ (capture : Type), Nonempty capture → (∃ (k : ℕ), Nat.card capture = Nat.cast (nat_lit 2) ^ k) → ∀ (capture_1 : ℕ) (x : Port capture (Fin capture_1)), ∃ (k : ℕ), capture_1 = Nat.cast (nat_lit 2) ^ k from (by
        set_option backward.isDefEq.respectTransparency false in
        have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q44 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q4.run i))) => have q13 := (fun
          (q6 : Obj.El (fixed ℕ)) (q7 : Reidx q4.stage) (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q7.stage q6 q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q4.run (q7.run i)))
          (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 D.S) _ q10 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q6) _ (@Transfer.Prog.models_push _ _ _ _ _ q6 _ q8 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q7.stage) (@Transfer.tr_std _ ℕ _)) q9) :);
          (Transfer.tr_eq _ _ (hcard D.S) _ _ _ q11 q12 :) :); have q14 := (@Transfer.tr_ex q4.stage (fixed ℕ) (fun i => ℕ) ((fun k => hcard D.S = 2 ^ k : (Obj.El (fixed ℕ) → Prop)) :) (fun i k => Nat.card (q2
          (q4.run i)) = Nat.cast 2 ^ k :) (@Transfer.tr_std q4.stage Type ℕ) q13 :); have q43 := (fun (q15 : Reidx q4.stage) (q16 : (∀ (i : ShelfModel.Sample), ∃ k, Nat.card (q2 (q4.run (q15.run i))) = Nat.cast 2 ^ k :)) =>
          have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q4.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q4) q15) :); have q41 := (fun
          (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q15.stage g.J q17) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q17 (@Transfer.Prog.models_empty q15.stage) q18 :); have q21 := (Transfer.Prog.rep_readType _
          (fun ρ => Fin ρ.2) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin g.J) _ (fun i => Fin (q17 i)) q19 q21 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Port ρ.1.2 ρ.2) _ _ q22 :); have q36 := (fun (q24 : Obj.El (HP D.S (HFin g.J))) (q25 : Reidx q15.stage) (q26 : (i : ShelfModel.Sample) → Port (q2 (q4.run (q15.run (q25.run i)))) (Fin (q17 (q25.run i))))
          (q27 : Rep q25.stage q24 q26) => have q34 := (fun (q28 : Obj.El (fixed ℕ)) (q29 : Reidx q25.stage) (q30 : ShelfModel.Sample → ℕ) (q31 : Rep q29.stage q28 q30) => have q32 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q28) _ (@Transfer.Prog.models_push _ _ _ _ _ q28 _ q30 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Transfer.tr_std _ ℕ _)) q31) :);
          (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx (Rep.reidx q18 q25) q29) q32 :) :); (@Transfer.tr_ex q25.stage (fixed ℕ) (fun i => ℕ) ((fun k => g.J = 2 ^ k : (Obj.El (fixed ℕ) → Prop)) :) (fun i k => q17 (q25.run i) = Nat.cast 2 ^ k :)
          (@Transfer.tr_std q25.stage Type ℕ) q34 :) :); have q37 := (Transfer.tr_all (HP D.S (HFin g.J)) _ (fun x => PowTwo g.J) ((fun i x => ∃ k, q17 i = Nat.cast 2 ^ k : ((i : ShelfModel.Sample) → Port (q2 (q4.run (q15.run i))) (Fin
          (q17 i)) → Prop)) :) q23 q36 :); have q39 := (fun (q38 : ShelfModel.Sample) => q0 _ (q5 (q15.run q38)) (q16 q38) (q17 q38) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q37 q39) :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q15.stage Type ℕ) q41 :) :); (Transfer.dischargeProof _ _ _ d _ q14 q43 :) :); (Transfer.dischargeProof _ _ _ hs _ (Transfer.tr_nonempty _ _ q3) q44 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q46 :)
        exact Transfer.doneClose _ _ q48); clear d hs; intro capture hs d capture)
    obtain ⟨k,e⟩ := d
    intro x
    rw [Nat.card_congr (x.split (x.get hs.some)),Nat.card_prod,Nat.card_fin] at e
    obtain ⟨l,-,a⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (dvd_of_mul_right_eq _ e)
    exact ⟨l,a⟩
  · refine ⟨2, ?_⟩
    have : (g.J : ℝˢ) ≤ (D.n : ℝˢ)^2 := by (set_option backward.isDefEq.respectTransparency false in
                                            let q2 : (Hy ℝ) := hnatCast D.n ^ 2
                                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                            have q7 := fun (q3 : Tropic.Good q5 false false (Tropic.Step.one q5)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                            let q8 := Tropic.Step.two q5
                                            have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q8 (hnatCast D.n) (Tropic.Step.one q5)) (@Iff.refl _) (@Fits.large _ _ (Script.fits D))
                                            have q10 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => hnatCast D.n) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3
                                              (fun h => hnatCast g.J) fun h => Tropic.Op.sub q5 (hnatCast g.J) q2)) }) 1 (hnatCast D.n) 11 rfl rfl
                                            have q11 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => hnatCast D.n) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3
                                              (fun h => hnatCast g.J) fun h => Tropic.Op.sub q5 (hnatCast g.J) q2)) }) 2 q2 11 rfl rfl
                                            have q12 := Tropic.Mag.ofPow _ _ _ _ q10 _ _ q11 _ (@Eq.refl (Hy ℝ) q2) (Tropic.Step.cmp_z _ _ _ _ q9)
                                            have q13 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q12)
                                            have q14 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 _ 11 rfl rfl))) _ q13
                                            have q16 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 4 _ 11 rfl rfl) q2 _ q11 _ _ (@Tropic.spot_intro q5 _ 3 _ 11 rfl rfl)
                                              (@Tropic.Op.subRow q5 _ q2)))
                                            have q20 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => hnatCast D.n) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3
                                              (fun h => hnatCast g.J) fun h => Tropic.Op.sub q5 (hnatCast g.J) q2)) }) 4 (Tropic.Op.sub q5 (hnatCast g.J) q2) 11 rfl rfl
                                            have q22 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => hnatCast D.n) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3
                                              (fun h => hnatCast g.J) fun h => Tropic.Op.sub q5 (hnatCast g.J) q2)) }) 3 (hnatCast g.J) 11 rfl rfl
                                            have q26 := fun (q24 : Tropic.Good q5 true true q2) => Tropic.Step.cmp_z _ _ _ _ q9 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 _ q2 1 (@Eq.refl (Hy ℝ) q2)) (@Tropic.Step.sign_zero q5 q2
                                              (@Tropic.Step.pow_even q5 _ q2 1 (@Eq.refl (Hy ℝ) q2)) q24))
                                            have q31 := fun (q29 : Tropic.Good q5 false false q2) => Tropic.Step.cmp_z _ _ _ _ q9 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 _ q2 1 (@Eq.refl (Hy ℝ) q2)) q29)
                                            have q35 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => hnatCast D.n) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3
                                              (fun h => hnatCast g.J) fun h => Tropic.Op.sub q5 (hnatCast g.J) q2)) }) 0 (Tropic.Step.one q5) 11 rfl rfl
                                            have q36 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => hnatCast D.n) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3
                                              (fun h => hnatCast g.J) fun h => Tropic.Op.sub q5 (hnatCast g.J) q2)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2)
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))))) 11 rfl rfl
                                            have q38 := fun (q1 : ¬hnatCast g.J ≤ q2) => have q19 := (fun (q17 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 (hnatCast g.J) q2)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q2)
                                              (@Tropic.Step.sign_cover q5 _ q17)) :); have q21 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q20 (Classical.byContradiction q19) :); have q28 := (fun (q15 : ¬Tropic.Cmp q5 q8 q2 (hnatCast g.J)) =>
                                              have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q22 q15) (Tropic.Pack.spot (Nat.pow 11 4)) q21 :);
                                              (Tropic.Lin.finish q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => hnatCast D.n) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3 (fun h =>
                                              hnatCast g.J) fun h => Tropic.Op.sub q5 (hnatCast g.J) q2)) }) true q2 true (Tropic.Pack.spot (Nat.pow 11 2)) q11 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))
                                              (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Lin.plus _ _ _ _ _ q16 _ q23) 0 (@Tropic.checked q5 _ _ 11 rfl rfl) q26 :) :); have q32 := (Tropic.Step.cmp_link _ _ _ _
                                              (Classical.byContradiction q28) q31 :); have q33 := (Tropic.Mag.weak _ _ _ q8 _ _ (@Tropic.spot_intro q5 _ 3 _ 11 rfl rfl) _ _ q10 (@fits D g) q32 (Tropic.Mag.rootMark q5 q8) :);
                                              have q34 := (Tropic.Mag.plus _ _ _ _ q33 _ (@Tropic.Mag.weak q5 _ q8 q8 q2 _ q11 _ _ q22 (Classical.byContradiction q28) q31 (Tropic.Mag.rootMark q5 q8)) :);
                                              have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ q35 _ _ q10 q9 q7 _ (Tropic.Mag.plus _ _ _ _ q14 _ q34) q36 :); (Tropic.Mag.finish _ _ q37 :)
                                            exact Classical.byContradiction q38)
    exact_mod_cast this

theorem pad (g : Gauge D) (h : Room D.S D.n) : Nonempty g.Pad := by
  let k := Module.finrank ℚ D.K
  let R := 2^k
  have hp : SmallPort (fixed (Fin R)) D.n := by
    have : hcard (fixed (Fin R)) = std R := by (suffices q0 : Nat.card (Fin R) = R from (by
                                                   set_option backward.isDefEq.respectTransparency false in
                                                   have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                   have q2 := @Transfer.tr_std ShelfModel.Stage.first Type (Fin R)
                                                   have q3 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Fin R)) _ (fun i => Fin R) q1 q2
                                                   have q4 := Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (fixed (Fin R))) _ q3
                                                   have q5 := Transfer.tr_eq _ _ (hcard (fixed (Fin R))) _ _ _ q4 (@Transfer.tr_std ShelfModel.Stage.first ℕ R)
                                                   exact Transfer.finish _ _ q5 (fun (q6 : ShelfModel.Sample) => q0))); simp
    constructor <;> rw [this]
    · exact .std ⟨_,rfl⟩
    refine ⟨1, ?_⟩
    have : ((std R : ℕˢ) : ℝˢ) ≤ (D.n : ℝˢ)^1 := by
      rw [show ((std R : ℕˢ) : ℝˢ) = std (R:ℝ) from by (suffices q0 : Eq (α := ℝ) (Nat.cast R) (Nat.cast R) from (by
                                                           set_option backward.isDefEq.respectTransparency false in
                                                           have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                           have q2 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std R) _ (fun i => R) q1 (@Transfer.tr_std ShelfModel.Stage.first ℕ R)
                                                           have q3 := Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (std R)) _ q2
                                                           have q4 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Nat.cast R)
                                                           have q5 := Transfer.tr_eq _ _ (hnatCast (std R)) _ _ _ q3 q4
                                                           exact Transfer.finish _ _ q5 (fun (q6 : ShelfModel.Sample) => q0))); rfl]
      (set_option backward.isDefEq.respectTransparency false in
       let q2 : (Hy ℝ) := hnatCast D.n
       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
       have q7 := fun (q3 : Tropic.Good q5 false false (Tropic.Step.one q5)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
       have q9 := Tropic.spot_intro q5 (({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => std (Nat.cast R)) (Tropic.fork q5 3 (fun h => q2 ^ 1) fun h =>
         Tropic.Op.sub q5 (std (Nat.cast R)) (q2 ^ 1))) } : (Tropic.Basis q5)) :) 3 (q2 ^ 1 :) 9 rfl rfl
       have q10 := Tropic.spot_intro q5 (({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => std (Nat.cast R)) (Tropic.fork q5 3 (fun h => q2 ^ 1) fun h =>
         Tropic.Op.sub q5 (std (Nat.cast R)) (q2 ^ 1))) } : (Tropic.Basis q5)) :) 1 q2 9 rfl rfl
       have q11 := Tropic.Lin.rscale _ _ _ _ q9 _ _ q10 _ _ (Tropic.Op.aliasEq _ _ _ (Tropic.Op.powOne q5 q2))
       have q12 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 4 _ 9 rfl rfl) _ _ q9 _ _ (@Tropic.spot_intro q5 _ 2 _ 9 rfl rfl) (@Tropic.Op.subRow q5 _ _))
       have q13 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzPlus _ _ _ q11 _ q12)
       have q17 := Tropic.spot_intro q5 (({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => std (Nat.cast R)) (Tropic.fork q5 3 (fun h => q2 ^ 1) fun h =>
         Tropic.Op.sub q5 (std (Nat.cast R)) (q2 ^ 1))) } : (Tropic.Basis q5)) :) 4 (Tropic.Op.sub q5 (std (Nat.cast R)) (q2 ^ 1) :) 9 rfl rfl
       have q19 := Tropic.spot_intro q5 (({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => std (Nat.cast R)) (Tropic.fork q5 3 (fun h => q2 ^ 1) fun h =>
         Tropic.Op.sub q5 (std (Nat.cast R)) (q2 ^ 1))) } : (Tropic.Basis q5)) :) 2 (std (Nat.cast R)) 9 rfl rfl
       let q23 := Tropic.Step.two q5
       have q24 := @Iff.mp _ (¬Tropic.Cmp q5 q23 q2 (Tropic.Step.one q5)) (@Iff.refl _) (@Fits.large _ _ (Script.fits D))
       have q25 := fun (q21 : Tropic.Good q5 true true q2) => have q22 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast D.n) q21 :); (Tropic.Step.cmp_z _ _ _ _ q24 q22 :)
       have q30 := Tropic.spot_intro q5 (({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => std (Nat.cast R)) (Tropic.fork q5 3 (fun h => q2 ^ 1) fun h =>
         Tropic.Op.sub q5 (std (Nat.cast R)) (q2 ^ 1))) } : (Tropic.Basis q5)) :) 0 (Tropic.Step.one q5) 9 rfl rfl
       have q33 := Tropic.checked q5 (({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => std (Nat.cast R)) (Tropic.fork q5 3 (fun h => q2 ^ 1) fun h =>
         Tropic.Op.sub q5 (std (Nat.cast R)) (q2 ^ 1))) } : (Tropic.Basis q5)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))))) 9 rfl rfl
       have q35 := fun (q1 : (¬std (Nat.cast R) ≤ q2 ^ 1 :)) => have q16 := (fun (q14 : (¬Tropic.Good q5 true false (Tropic.Op.sub q5 (std (Nat.cast R)) (q2 ^ 1)) :)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ _)
         (@Tropic.Step.sign_cover q5 _ q14)) :); have q18 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q17 (Classical.byContradiction q16) :); have q27 := (fun (q8 : ¬Tropic.Promo q5 true q2 (std (Nat.cast R))) =>
         have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q19 q8) (Tropic.Pack.spot (Nat.pow 9 4)) q18 :); (Tropic.Lin.finish q5
         (({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => std (Nat.cast R)) (Tropic.fork q5 3 (fun h => q2 ^ 1) fun h => Tropic.Op.sub q5 (std (Nat.cast R))
         (q2 ^ 1))) } : (Tropic.Basis q5)) :) true q2 true (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
         (Nat.pow 9 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 1)) 1))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 9 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q20) 0 (@Tropic.checked q5 _ _ 9 rfl rfl) q25 :) :);
         have q28 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q27) :); have q29 := (Tropic.Step.cmp_link _ q23 _ _ q28 (Tropic.Step.cmp_z _ _ _ _ q24) :); have q31 := (Tropic.Mag.weak _ _ _ q23 _ _ q19 _ _ q30 (And.left
         (trop_std (Nat.cast R))) q29 (Tropic.Mag.rootMark q5 q23) :); have q32 := (Tropic.Mag.plus _ _ _ _ q31 _ (@Tropic.Mag.weak q5 _ q23 q23 q2 _ q10 _ _ q19 q28 (Tropic.Step.cmp_z _ _ _ _ q24) (Tropic.Mag.rootMark q5 q23)) :);
         have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ q10 q24 q7 _ q32 q33 :); (Tropic.Mag.finish _ _ q34 :)
       exact Classical.byContradiction q35)
    exact_mod_cast this
  obtain ⟨p,k⟩ := h.fresh (g.smallPort h) hp g.port
  exact ⟨⟨_, Nat.lt_two_pow_self, p,k.symm⟩⟩

namespace Pad
variable (p : g.Pad)

instance : NeZero p.R := ⟨by have := p.enough; omega⟩

def weave {R} [NeZero R] (j : Fin R) (J : ℕ) :
    Fin R × Fin J ≃ Fin (R*J) :=
  ((Equiv.swap j 0).prodCongr (.refl _)).trans finProdFinEquiv

def pair := hpPair p.port g.port p.orth

def big (j : Fin p.R) : Gauge D where
  theta := g.theta
  unit := g.unit
  arch := g.arch
  J := std p.R * g.J
  port := hpSub p.pair (hpFull (@Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin p.R × Fin (delta% ρ.2) ≃ Fin (p.R * (delta% ρ.2))) (fun (ρ : (_ : PUnit.{1}) × ℕ) => @weave p.R (by
                                   (set_option backward.isDefEq.respectTransparency false in
                                    exact @instNeZeroNatR D g p)) j (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (delta% g.4)) (HEquiv (ProdObj (fixed (Fin p.R)) (HFin g.J)) (HFin (std p.R * g.J))) (by
                                   (set_option backward.isDefEq.respectTransparency false in
                                    let q12 := std p.R * g.J
                                    have q17 := @instNeZeroNatR D g p
                                    have q21 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Fin p.R)) _ (fun i => Fin p.R) (@Transfer.Prog.models_empty q1)
                                      (@Transfer.tr_std q1 Type (Fin p.R)) :); have q19 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 g.J q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q2
                                      (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_readType _
                                      (fun ρ => Fin ρ.2) _ _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin g.J) _ (fun i => Fin (q2 i)) q5 q7 :); have q9 := (Transfer.Prog.rep_readType _
                                      (fun ρ => ρ.1.2 × ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (ProdObj (fixed (Fin p.R)) (HFin g.J)) _ (fun i => Fin p.R × Fin (q2 i))
                                      (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat (std p.R) g.J) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2
                                      (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _
                                      (fun i => p.R * q2 i) (@Transfer.Prog.models_empty q1) q11 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                      (GermKit.U.standard Type) _ (HFin q12) _ (fun i => Fin (p.R * q2 i)) q10 q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q15 :); have q18 := (@Transfer.Prog.fits q1
                                      ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin p.R × Fin ρ.2 ≃ Fin (p.R * ρ.2)) (fun ρ => weave j ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty g.J) (HEquiv (ProdObj (fixed
                                      (Fin p.R)) (HFin g.J)) (HFin q12)) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q16 :); (Transfer.doneBase q1 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q19 :)
                                    exact Transfer.doneClose _ _ q21))))
  fits := by
    have h : ((std p.R : ℕˢ) : ℝˢ) = std (p.R:ℝ) := by (suffices q0 : Eq (α := ℝ) (Nat.cast p.R) (Nat.cast p.R) from (by
                                                           set_option backward.isDefEq.respectTransparency false in
                                                           have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                           have q2 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std p.R) _ (fun i => p.R) q1 (@Transfer.tr_std ShelfModel.Stage.first ℕ p.R)
                                                           have q3 := Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (std p.R)) _ q2
                                                           have q4 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Nat.cast p.R)
                                                           have q5 := Transfer.tr_eq _ _ (hnatCast (std p.R)) _ _ _ q3 q4
                                                           exact Transfer.finish _ _ q5 (fun (q6 : ShelfModel.Sample) => q0))); rfl
    push_cast
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 : (Hy ℝ) := hnatCast (std p.R)
     let q4 := q3 * hnatCast g.J
     let q5 : (Hy ℝ) := hnatCast D.n
     have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
     let q10 := Tropic.Step.two q8
     have q13 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q5) (Tropic.fork q8 1 (fun h => q4) fun h => Tropic.Step.one q8)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q3) fun h =>
       hnatCast g.J) (Tropic.fork q8 5 (fun h => std (Nat.cast p.R)) fun h => Tropic.Op.sub q8 q3 (std (Nat.cast p.R)))) }) 2 (Tropic.Step.one q8) 13 rfl rfl
     have q14 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q13)
     have q17 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q5) (Tropic.fork q8 1 (fun h => q4) fun h => Tropic.Step.one q8)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q3) fun h =>
       hnatCast g.J) (Tropic.fork q8 5 (fun h => std (Nat.cast p.R)) fun h => Tropic.Op.sub q8 q3 (std (Nat.cast p.R)))) }) 6 (Tropic.Op.sub q8 q3 (std (Nat.cast p.R))) 13 rfl rfl
     have q18 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q3 _) h)
     have q19 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q5) (Tropic.fork q8 1 (fun h => q4) fun h => Tropic.Step.one q8)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q3) fun h =>
       hnatCast g.J) (Tropic.fork q8 5 (fun h => std (Nat.cast p.R)) fun h => Tropic.Op.sub q8 q3 (std (Nat.cast p.R)))) }) 5 (std (Nat.cast p.R)) 13 rfl rfl
     have q34 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q5) (Tropic.fork q8 1 (fun h => q4) fun h => Tropic.Step.one q8)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q3) fun h =>
       hnatCast g.J) (Tropic.fork q8 5 (fun h => std (Nat.cast p.R)) fun h => Tropic.Op.sub q8 q3 (std (Nat.cast p.R)))) }) 4 (hnatCast g.J) 13 rfl rfl
     have q35 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q5) (Tropic.fork q8 1 (fun h => q4) fun h => Tropic.Step.one q8)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q3) fun h =>
       hnatCast g.J) (Tropic.fork q8 5 (fun h => std (Nat.cast p.R)) fun h => Tropic.Op.sub q8 q3 (std (Nat.cast p.R)))) }) 0 q5 13 rfl rfl
     have q38 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q5) (Tropic.fork q8 1 (fun h => q4) fun h => Tropic.Step.one q8)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q3) fun h =>
       hnatCast g.J) (Tropic.fork q8 5 (fun h => std (Nat.cast p.R)) fun h => Tropic.Op.sub q8 q3 (std (Nat.cast p.R)))) }) 1 q4 13 rfl rfl
     have q39 := Tropic.checked q8 ({ base := 13, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q5) (Tropic.fork q8 1 (fun h => q4) fun h => Tropic.Step.one q8)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q3) fun h => hnatCast g.J)
       (Tropic.fork q8 5 (fun h => std (Nat.cast p.R)) fun h => Tropic.Op.sub q8 q3 (std (Nat.cast p.R)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
     have q41 := fun (q1 : ¬Grow 2 q4 q5) => have q11 := (fun (q6 : Tropic.Good q8 false false (hnatCast g.J)) => have q9 := (Tropic.Step.prod_right q8 q3 (hnatCast g.J) q4 rfl q6 :); (Tropic.Step.cmp_z q8 q10 q4 q5 q1 q9 :) :);
       have q12 := (Tropic.Step.cmp_link q8 q10 (hnatCast g.J) q5 (@fits D g) q11 :); have q15 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q10 _ q14) _ (@Tropic.Mag.ofUnit q8 _ q10 _ (@Tropic.Mag.ofMul q8 _ q3 _
       (@Tropic.spot_intro q8 _ 3 q3 13 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 4 _ 13 rfl rfl) q4 _ (@Tropic.spot_intro q8 _ 1 q4 13 rfl rfl) rfl (@Tropic.Step.cmp_z q8 q10 q4 q5 q1))) :); have q25 := (fun
       (q22 : Tropic.Good q8 true true q3) => have q23 := (Tropic.Step.sign_zero q8 q3 (trop_hnatCast (std p.R)) q22 :); have q24 := (Tropic.Step.prod_left q8 q3 (hnatCast g.J) q4 rfl q23 :); (Tropic.Step.cmp_z q8 q10 q4 q5 q1 q24 :) :);
       have q27 := (fun (q16 : ¬Tropic.Promo q8 true q3 (std (Nat.cast p.R))) => have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q19 q16) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q17 q18) :); have q21 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 _ _ q3 _ (@Tropic.Lin.radd q8 _ _ _ (@Tropic.spot_intro q8 _ 6 _ 13 rfl rfl) _ _
       (@Tropic.spot_intro q8 _ 5 _ 13 rfl rfl) q3 _ (@Tropic.spot_intro q8 _ 3 q3 13 rfl rfl) (@Tropic.Op.subRow q8 q3 _))) _ q20 :); (Tropic.Lin.finish q8
       ({ base := 13, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q5) (Tropic.fork q8 1 (fun h => q4) fun h => Tropic.Step.one q8)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q3) fun h => hnatCast g.J) (Tropic.fork q8 5 (fun h =>
       std (Nat.cast p.R)) fun h => Tropic.Op.sub q8 q3 (std (Nat.cast p.R)))) }) true q3 true (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro q8 _ 3 q3 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 6))))) q21 0 (@Tropic.checked q8 _ _ 13 rfl rfl) q25 :) :); have q28 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q27) :); have q31 := (fun (q29 : Tropic.Good q8 false false q3) =>
       have q30 := (Tropic.Step.prod_left q8 q3 (hnatCast g.J) q4 rfl q29 :); (Tropic.Step.cmp_z q8 q10 q4 q5 q1 q30 :) :); have q32 := (Tropic.Mag.weak _ _ _ q10 _ _ (@Tropic.spot_intro q8 _ 5 _ 13 rfl rfl) _ _ q13 (@And.left _ _
       (@trop_std _)) (Tropic.Step.cmp_link _ q10 _ _ q28 q31) (Tropic.Mag.rootMark q8 q10) :); have q33 := (Tropic.Mag.plus _ _ _ _ q32 _ (@Tropic.Mag.weak q8 _ q10 q10 q3 _ (@Tropic.spot_intro q8 _ 3 q3 13 rfl rfl) _ _ q19 q28 q31
       (Tropic.Mag.rootMark q8 q10)) :); have q36 := (Tropic.Mag.weak _ _ _ q10 _ _ q34 _ _ q35 (@fits D g) q11 (Tropic.Mag.rootMark q8 q10) :); have q37 := (Tropic.Mag.plus _ _ _ _ q15 _ (Tropic.Mag.plus _ _ _ _ q36 _ q33) :);
       have q40 := (Tropic.Mag.forceOut _ _ _ q10 _ _ q35 _ _ q38 q1 q12 _ q37 q39 :); (Tropic.Mag.finish _ _ q40 :)
     exact Classical.byContradiction q41)

abbrev block := hpGet p.port

abbrev proj (j : Fin p.R) : D.R := Op.block p.block j

theorem inflate (j : Fin p.R) :
    p.proj j = Op.inflate p.port (Op.block (iid _) j) := by
  rw [Op.inflate_block,proj]
  congr 1; (suffices q0 : ∀ (capture : Type) (capture_1 : Port capture (Fin p.1)), capture_1.get = id ∘ capture_1.get from (by
               set_option backward.isDefEq.respectTransparency false in
               let q10 := fixed (Fin p.R)
               have q15 := @icomp._proof_1 D.S q10 q10 (iid q10) (hpGet p.port)
               have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q2
                 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Fin p.R)) _ (fun i => Fin p.R) q4 (@Transfer.tr_std q1 Type (Fin p.R)) :);
                 have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q5 :); have q25 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Port (q2 (q7.run i)) (Fin p.R)) (q9 : Rep q7.stage p.port q8) =>
                 have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q12 := (Transfer.Prog.models_push _
                 (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => Fin p.R) q11 (@Transfer.tr_std q7.stage Type (Fin p.R)) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2)
                 (HP D.S q10) _ p.port _ q8 q12 q9 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 D.S q10 p.port) _ q13 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _
                 (fun i => Fin p.R) (@Transfer.Prog.models_empty q7.stage) (@Transfer.tr_std q7.stage Type (Fin p.R)) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (iid._proof_1 q10) _ q16 :); have q18 := (Transfer.Prog.models_push _
                 (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => Fin p.R) q12 (@Transfer.tr_std q7.stage Type (Fin p.R)) :); have q19 := (@Transfer.Prog.models_push q7.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type)
                 (fun ρ => ρ.1.2 → ρ.2) (Arr q10 q10) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) q10) q10) (iid q10) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run i)⟩, Fin p.R⟩, Fin p.R⟩) (fun i => id) q18 q17 :);
                 have q20 := (@Transfer.Prog.models_push q7.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr D.S q10) (Transfer.Prog.push
                 ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q10 q10) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
                 ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) q10) q10) (iid q10)) (hpGet p.port) (fun i =>
                 ⟨⟨⟨⟨PUnit.unit, q2 (q7.run i)⟩, Fin p.R⟩, Fin p.R⟩, id⟩) (fun i => (q8 i).get) q19 q14 :); have q21 := (Transfer.tr_eq _ _ (block p) (icomp (iid q10) (hpGet p.port)) _ _ q14 (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q20) :);
                 have q23 := (fun (q22 : ShelfModel.Sample) => q0 (q2 (q7.run q22)) (q8 q22) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q21 q23) :) :); (Transfer.discharge _ _ (HP D.S (fixed (Fin p.R))) _ _ q6 q25 :) :);
                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q27 :)
               exact Transfer.doneClose _ _ q29); intro capture capture); rfl

theorem proj_G (j r) : Commute (D.lift (p.proj j)) (g.G r) := by
  rw [p.inflate]
  exact funext fun σ => ((Op.pure_block ..).commute_inflate p.orth _).eq

theorem proj_B (j) : Commute (D.lift (p.proj j)) g.B := by
  rw [p.inflate]
  exact funext fun σ => ((Op.pure_block ..).commute_inflate p.orth _).eq

theorem proj_extra (j r) : Commute (D.lift (p.proj j)) (g.extra r) :=
  (p.proj_G j r).mul_right (p.proj_B j)

end Pad

end OAI.NumberTheory.ShaFiniteness.Gauge
