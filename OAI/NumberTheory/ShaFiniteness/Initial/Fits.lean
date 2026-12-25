-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Initial.World
public import OAI.NumberTheory.RankCircuits.Square.STA.Width

/-!
# Bounds passing slot labels at canonical mode
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX Filter OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096
open Play (lip)

open scoped CastFees

def factor (κ : ℝ) : ℝ := 2*(κ + 2)
def ceiling (κ : ℝ) (s : Stamp) : ℝ := factor κ * s.t^2 / s.a

namespace Play
variable (u : Play) (s : Stamp)

theorem factor_pos : 0 < factor u.κ := by
  unfold factor; linarith [u.big]

@[simp] theorem lip_mu : (lip s).mu = std s.width := by (suffices q0 : s.t * Band.ell s.toBand = Stamp.width s from (by
                                                            set_option backward.isDefEq.respectTransparency false in
                                                            have q1 := @instMulHy._proof_1 ℝ Real.instMul (Slot.t (lip s)) (Slot.ell (lip s))
                                                            have q2 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                            have q3 := Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (lip s) _ (fun i => s) q2 (@Transfer.tr_std ShelfModel.Stage.first Stamp s)
                                                            have q4 := Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 (lip s)) _ q3
                                                            have q5 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.t (lip s)) _ (fun i => s.t) q2 q4
                                                            have q6 := Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 (lip s)) _ q3
                                                            have q7 := Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I (lip s)) _ (fun i => s.toBand) q2 q6
                                                            have q8 := Transfer.Prog.rep_read _ _ _ _ _ (HB.ell._proof_1 (Slot.I (lip s))) _ q7
                                                            have q9 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.ell (lip s)) _ (fun i => Band.ell s.toBand) q5 q8
                                                            have q10 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Stamp.width s)
                                                            have q11 := Transfer.tr_eq _ _ (Slot.mu (lip s)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q1 _ q9) q10
                                                            exact Transfer.finish _ _ q11 (fun (q12 : ShelfModel.Sample) => q0))); rfl
@[simp] theorem lip_nu : (lip s).nu = std s.nu := by (suffices q0 : s.t * (s.a⁻¹ - s.b⁻¹) = Stamp.nu s from (by
                                                         set_option backward.isDefEq.respectTransparency false in
                                                         let q1 := (Slot.a (lip s))⁻¹
                                                         let q2 := (Slot.b (lip s))⁻¹
                                                         have q3 := @instMulHy._proof_1 ℝ Real.instMul (Slot.t (lip s)) (q1 - q2)
                                                         have q4 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                         have q5 := Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (lip s) _ (fun i => s) q4 (@Transfer.tr_std ShelfModel.Stage.first Stamp s)
                                                         have q6 := Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 (lip s)) _ q5
                                                         have q7 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.t (lip s)) _ (fun i => s.t) q4 q6
                                                         have q8 := @instInvHy._proof_1 ℝ Real.instInv (Slot.a (lip s))
                                                         have q9 := Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 (lip s)) _ q5
                                                         have q10 := Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I (lip s)) _ (fun i => s.toBand) q4 q9
                                                         have q11 := Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I (lip s))) _ q10
                                                         have q12 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.a (lip s)) _ (fun i => s.a) q4 q11
                                                         have q13 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q1 _ (fun i => s.a⁻¹) q4 (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q12)
                                                         have q14 := @instInvHy._proof_1 ℝ Real.instInv (Slot.b (lip s))
                                                         have q15 := Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I (lip s))) _ q10
                                                         have q16 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.b (lip s)) _ (fun i => s.b) q4 q15
                                                         have q17 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q2 _ (fun i => s.b⁻¹) q13 (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q16)
                                                         have q18 := Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub q1 q2) _ q17
                                                         have q19 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q1 - q2) _ (fun i => s.a⁻¹ - s.b⁻¹) q7 q18
                                                         have q20 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Stamp.nu s)
                                                         have q21 := Transfer.tr_eq _ _ (Slot.nu (lip s)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q3 _ q19) q20
                                                         exact Transfer.finish _ _ q21 (fun (q22 : ShelfModel.Sample) => q0))); rfl

theorem dim_X : (u.z.X (lip s)).dim = u.z.G.ofReal s.width := by
  rw [u.z.dim_X (u.lip_live s),lip_mu,Scale.res_std]

theorem tax_le :
    u.z.tax (lip s) ≤ std (ceiling u.κ s) := by
  have h := mul_le_mul_of_nonneg_left (lip s).self_bounds.2
    (show 0 ≤ u.z.K0 + 2 by (set_option backward.isDefEq.respectTransparency false in
                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                             let q5 := Tropic.Step.one q4
                             have q6 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => q5) (Tropic.fork q4 2 (fun h => (z u).K0) (Tropic.fork q4 3 (fun h => (z u).K0 + 2) fun h =>
                               Tropic.Op.sub q4 q5 (z u).K0)) }) 2 ((z u).K0) 15 rfl rfl
                             have q7 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => q5) (Tropic.fork q4 2 (fun h => (z u).K0) (Tropic.fork q4 3 (fun h => (z u).K0 + 2) fun h =>
                               Tropic.Op.sub q4 q5 (z u).K0)) }) 0 2 15 rfl rfl
                             have q8 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => q5) (Tropic.fork q4 2 (fun h => (z u).K0) (Tropic.fork q4 3 (fun h => (z u).K0 + 2) fun h =>
                               Tropic.Op.sub q4 q5 (z u).K0)) }) 3 ((z u).K0 + 2) 15 rfl rfl
                             have q9 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 (@Eq.refl (NSA.Obj.El (fixed ℝ)) ((z u).K0 + 2))
                             have q10 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 _ 4 _ 15 rfl rfl) _ _ q6 _ _ (@Tropic.spot_intro q4 _ 1 q5 15 rfl rfl) (@Tropic.Op.subRow q4 q5 _)
                             have q11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ q10
                             have q12 := Tropic.Lin.rscale _ _ _ _ q7 _ _ (@Tropic.spot_intro q4 _ 1 q5 15 rfl rfl) _ _ (Tropic.Op.castRow q4 2)
                             have q13 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q12 _ q11)
                             have q14 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => q5) (Tropic.fork q4 2 (fun h => (z u).K0) (Tropic.fork q4 3 (fun h => (z u).K0 + 2) fun h =>
                               Tropic.Op.sub q4 q5 (z u).K0)) }) 4 (Tropic.Op.sub q4 q5 (z u).K0) 15 rfl rfl
                             have q15 := @Iff.mp (1 ≤ (z u).K0) (Tropic.Good q4 true true (Tropic.Op.sub q4 q5 (z u).K0)) (@Tropic.Op.leSub q4 q5 _) (@And.left _ _ (@Ambient.bound_K0 _))
                             have q19 := fun (q1 : ¬0 ≤ (z u).K0 + 2) => have q16 := (Tropic.Lin.ofGood _ _ true q5 true _ _ q8 (@Tropic.Step.sign_cover q4 _ q1) :); have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 15 3))) q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q14 q15) :);
                               (Tropic.Lin.finish q4 ({ base := 15, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => q5) (Tropic.fork q4 2 (fun h => (z u).K0) (Tropic.fork q4 3 (fun h => (z u).K0 + 2) fun h =>
                                  Tropic.Op.sub q4 q5 (z u).K0)) }) true q5 true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                  (Tropic.Pack.spot (Nat.pow 15 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                  (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot
                                  (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))
                                  (Tropic.Lin.plus _ _ _ _ _ q13 _ q17) 2 (@Tropic.checked q4 _ _ 15 rfl rfl) (Tropic.Step.pos_one q4) :)
                             exact Classical.byContradiction q19))
  refine h.trans (le_of_eq ?_)
  rw [lip_a,lip_t]
  change (std u.κ + (2 : ℝˢ)) * _ = _
  (suffices q0 : (u.κ + Nat.cast (nat_lit 2)) * (s.t * (s.t * Nat.cast (nat_lit 2) / s.a)) = ceiling u.κ s from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q2 := std s.t * 2
      let q3 := q2 / std s.a
      let q4 := std s.t * q3
      have q5 := @instMulHy._proof_1 ℝ Real.instMul (std u.κ + 2) q4
      have q6 := @Transfer.Prog.models_empty ShelfModel.Stage.first
      have q7 := Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd (std u.κ) 2) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q6 (@Transfer.tr_std _ ℝ _))
        (@Transfer.tr_std _ ℝ _))
      have q8 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std u.κ + 2) _ (fun i => u.κ + Nat.cast 2) q6 q7
      have q9 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std s.t) _ (fun i => s.t) q6 (@Transfer.tr_std ShelfModel.Stage.first ℝ s.t)
      have q10 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q2 (std s.a)
      have q11 := Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul (std s.t) 2) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q9 (@Transfer.tr_std _ ℝ _))
      have q12 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q2 _ (fun i => s.t * Nat.cast 2) q6 q11
      have q13 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std s.a) _ (fun i => s.a) q12 (@Transfer.tr_std ShelfModel.Stage.first ℝ s.a)
      have q14 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q3 _ (fun i => s.t * Nat.cast 2 / s.a) q9 (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q13)
      have q15 := Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul (std s.t) q3) _ q14
      have q16 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4 _ (fun i => s.t * (s.t * Nat.cast 2 / s.a)) q8 q15
      have q17 := @Transfer.tr_std ShelfModel.Stage.first ℝ (ceiling u.κ s)
      have q18 := Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q16) q17
      exact Transfer.finish _ _ q18 (fun (q19 : ShelfModel.Sample) => q0))); unfold ceiling factor; ring

theorem can_upper (w : ℝ) (X) :
    (u.z.slot (lip s) (std w) .canon).d X ≤ₐ[2]
      u.z.G.ofReal (ceiling u.κ s + max w 0 * s.nu) := by
  have h := u.z.slot_upper_canon (u.lip_mod s) (x := std w) (by (set_option backward.isDefEq.respectTransparency false in
                                                                 let q2 := (z u).toSettings
                                                                 have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                 let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                 let q6 := ScaleSeq.Slack 600000000
                                                                 have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _
                                                                   (@ScaleSeq.Slack_growth _)) (Tropic.Step.of_zero q5 q6 true q3)
                                                                 have q9 := Tropic.Step.cmp_link q5 (Scale.v q2.G) q6 (Tropic.Step.one q5) (@And.right _ _ (@ScaleSeq.SlackS_cmp _)) q8
                                                                 have q10 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => std w }) 0 (Tropic.Step.one q5) 5 rfl rfl
                                                                 have q11 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => std w }) 1 (std w) 5 rfl rfl
                                                                 have q14 := Tropic.checked q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => std w }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                   (Nat.pow 5 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                   (Nat.pow 5 1))))) 5 rfl rfl
                                                                 have q16 := fun (q1 : ¬Scale.Mod q2.u (std w)) => have q12 := (Tropic.Step.cmp_z q5 (Scale.v q2.u) (std w) (Tropic.Step.one q5) q1 :); have q13 := (Tropic.Mag.weak _ _ _
                                                                   (Tropic.Step.two q5) _ _ q11 _ _ q10 (And.left (trop_std w)) q12 (Tropic.Mag.twoMark q5 (Scale.v q2.u)) :);
                                                                   have q15 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q11 q1 q9 _ q13 q14 :); (Tropic.Mag.finish _ _ q15 :)
                                                                 exact Classical.byContradiction q16)) X
  rw [lip_nu] at h
  have e : std (ceiling u.κ s + max w 0 * s.nu) =
      std (ceiling u.κ s) + max (std w) 0 * (std s.nu : ℝˢ) := by (suffices q0 : ceiling u.κ s + max w 0 * Stamp.nu s = ceiling u.κ s + max w 0 * Stamp.nu s from (by
                                                                      set_option backward.isDefEq.respectTransparency false in
                                                                      let q1 := ceiling u.κ s
                                                                      let q2 := max (std w) 0
                                                                      have q3 := @instAddHy._proof_1 ℝ Real.instAdd (std q1) (q2 * std (Stamp.nu s))
                                                                      have q4 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                                      have q5 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std q1) _ (fun i => q1) q4 (@Transfer.tr_std ShelfModel.Stage.first ℝ q1)
                                                                      have q6 := @instMulHy._proof_1 ℝ Real.instMul q2 (std (Stamp.nu s))
                                                                      have q7 := Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax (std w) 0) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _
                                                                        (PUnit.{1}) _ _ _ _ _ _ q4 (@Transfer.tr_std _ ℝ w)) (@Transfer.tr_std _ ℝ _))
                                                                      have q8 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q2 _ (fun i => max w 0) q4 q7
                                                                      have q9 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Stamp.nu s)
                                                                      have q10 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std (Stamp.nu s)) _ (fun i => Stamp.nu s) q8 q9
                                                                      have q11 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q2 * std (Stamp.nu s)) _ (fun i => max w 0 * Stamp.nu s) q5 (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q10)
                                                                      have q12 := @Transfer.tr_std ShelfModel.Stage.first ℝ (q1 + max w 0 * Stamp.nu s)
                                                                      have q13 := Transfer.tr_eq _ _ _ _ _ _ q12 (Transfer.Prog.rep_read _ _ _ _ _ q3 _ q11)
                                                                      exact Transfer.finish _ _ q13 (fun (q14 : ShelfModel.Sample) => q0))); rfl
  have b := add_le_add_left (u.tax_le s) (max (std w) 0 * (std s.nu : ℝˢ))
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := (z u).toSettings
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 := Curve.Bundle.d (Station.slot (z u) (lip s) (std w) Swatch.canon) X
   let q5 := Scale.ofReal q2.G (ceiling u.κ s + max w 0 * Stamp.nu s)
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Scale.R.val q4
   let q9 := q8 - Scale.R.val q5
   let q10 := q4 - q5
   let q11 := @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q10) (@Scale.R.val q2.G 0)
   let q12 := Tropic.Op.sub q7 q11 q9
   let q13 := Tropic.Op.sub q7 q11 (Tropic.Step.zero q7)
   let q14 := Tropic.Step.cost q7 2
   let q15 := Tropic.Step.one q7
   let q16 : (Tropic.Basis q7) := { base := 29, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => std (ceiling u.κ s + max w 0 * Stamp.nu s)) (Tropic.fork q7 2 (fun h => q8) fun h => q12))
                                      (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q11) fun h => q13) (Tropic.fork q7 6 (fun h => Tropic.Step.zero q7) fun h => q8 - (Station.tax (z u) (lip s) + max (std w) 0 * std (Stamp.nu s)))))
                                      (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Station.tax (z u) (lip s) + max (std w) 0 * std (Stamp.nu s)) fun h => Tropic.Op.sub q7 (max (q8 - (Station.tax (z u) (lip s) + max
     (std w) 0 * std (Stamp.nu s))) 0) (q8 - (Station.tax (z u) (lip s) + max (std w) 0 * std (Stamp.nu s)))) (Tropic.fork q7 10 (fun h => max (q8 - (Station.tax (z u) (lip s) + max (std w) 0 * std (Stamp.nu s))) 0) fun h =>
     Tropic.Op.sub q7 (std (ceiling u.κ s + max w 0 * Stamp.nu s)) (std (ceiling u.κ s) + max (std w) 0 * std (Stamp.nu s)))) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => std (ceiling u.κ s) + max (std w) 0 * std (Stamp.nu s)) fun h =>
     Tropic.Op.sub q7 (Station.tax (z u) (lip s) + max (std w) 0 * std (Stamp.nu s)) (std (ceiling u.κ s) + max (std w) 0 * std (Stamp.nu s))) (Tropic.fork q7 14 (fun h => q14) (Tropic.fork q7 15 (fun h => q15) fun h => 2)))) }
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q16 3 q12 29 rfl rfl) _ _ (Tropic.spot_intro q7 q16 0 q9 29 rfl rfl) _ _ (Tropic.spot_intro q7 q16 4 q11 29 rfl rfl) (Tropic.Op.subRow q7 q11 q9)
   have q18 := Tropic.spot_intro q7 q16 6 (Tropic.Step.zero q7) 29 rfl rfl
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q16 5 q13 29 rfl rfl) _ _ q18 _ _ (Tropic.spot_intro q7 q16 4 q11 29 rfl rfl) (Tropic.Op.subRow q7 q11 (Tropic.Step.zero q7))
   have q20 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzNeg _ _ _ q19)
   have q21 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 q16 q9 _ (Tropic.spot_intro q7 q16 0 q9 29 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 1 _ 29 rfl rfl) q8 _ (@Tropic.spot_intro q7 q16 2 q8 29 rfl rfl) (@Tropic.Op.subRow q7 q8 _))
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q16 _ _ (@Tropic.spot_intro q7 q16 7 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 8 _ 29 rfl rfl) q8 _ (@Tropic.spot_intro q7 q16 2 q8 29 rfl rfl) (@Tropic.Op.subRow q7 q8 _)) _
     (@Tropic.Lin.rzNeg q7 q16 _ (@Tropic.Lin.radd q7 q16 _ _ (@Tropic.spot_intro q7 q16 9 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 7 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 10 _ 29 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q16 _ (@Tropic.Lin.radd q7 q16 _ _ (@Tropic.spot_intro q7 q16 11 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 12 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 1 _ 29 rfl rfl)
     (@Tropic.Op.subRow q7 _ _))) _ (@Tropic.Lin.radd q7 q16 _ _ (@Tropic.spot_intro q7 q16 13 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 12 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 8 _ 29 rfl rfl) (@Tropic.Op.subRow q7 _ _))
   have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q21 _ q20) _ (Tropic.Lin.rzPlus _ _ _ q22 _ q23)
   have q25 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q7))
   have q27 := Tropic.Lin.ofGood _ _ false q11 false _ _ q18 rfl
   have q35 := @Nat.le_of_ble_eq_true (Nat.succ 200000000) 300000000 rfl
   have q36 := @Iff.mp _ (¬Tropic.Cmp q7 (ScaleSeq.Q 200000000) (ScaleSeq.Q 300000000) q15) (@Iff.refl _) (ScaleSeq.Q_gap q35)
   have q37 := Tropic.Step.cmp_link q7 q2.bar (ScaleSeq.Q 300000000) q15 (@And.right _ _ (@ScaleSeq.QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q36)
   let q48 := Tropic.Step.two q7
   have q53 := fun (q51 : Tropic.Good q7 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q51)
   have q77 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q16 _ q9 _ q20) (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Lin.ofGood _ _ false q9 false _ _ q18 rfl)
   have q87 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q16 16 2 29 rfl rfl) _ _ (Tropic.spot_intro q7 q16 15 q15 29 rfl rfl) _ _ (Tropic.Op.castRow q7 2)
   have q88 := Tropic.Lin.ofZero q7 q16 true 2 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 15)) 2))))
     (Tropic.Lin.rzNeg _ _ _ q87)
   have q91 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q7 2)
   have q93 := fun (q86 : ¬Tropic.Cmp q7 q48 2 q15) => have q89 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q16 15 q15 29 rfl rfl) q86 :); have q90 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 15))) q89 2 :); (Tropic.Lin.finish q7 q16 true 2 true (Tropic.Pack.spot (Nat.pow 29 16)) (Tropic.spot_intro q7 q16 16 2 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                    (Nat.pow 29 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 15)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15))) 2))
                                    (Tropic.Lin.plus _ _ _ _ _ q88 _ q90) 0 (@Tropic.checked q7 q16 _ 29 rfl rfl) q91 :)
   have q96 := fun (q94 : Tropic.Good q7 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q7 2) (Tropic.Step.of_zero _ _ true q94)
   have q97 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q16 16 2 29 rfl rfl) _ _ (Tropic.spot_intro q7 q16 15 q15 29 rfl rfl) (Classical.byContradiction q93) q96 (Tropic.Mag.twoMark q7 (Scale.v q2.u))
   have q105 := Tropic.Lin.ofGood _ _ true q13 false _ _ (@Tropic.spot_intro q7 q16 9 _ 29 rfl rfl) (@Tropic.Op.maxX q7 _ _)
   have q107 := Tropic.spot_intro q7 q16 11 (Tropic.Op.sub q7 (std (ceiling u.κ s + max w 0 * Stamp.nu s)) (std (ceiling u.κ s) + max (std w) 0 * std (Stamp.nu s))) 29 rfl rfl
   have q108 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ _) e)
   have q109 := Tropic.spot_intro q7 q16 13 (Tropic.Op.sub q7 (Station.tax (z u) (lip s) + max (std w) 0 * std (Stamp.nu s)) (std (ceiling u.κ s) + max (std w) 0 * std (Stamp.nu s))) 29 rfl rfl
   have q110 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (Station.tax (z u) (lip s) + max (std w) 0 * std (Stamp.nu s)) (std (ceiling u.κ s) + max (std w) 0 * std (Stamp.nu s)))) (@Tropic.Op.leSub q7 _ _) b
   have q111 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q107 q108) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q109 q110)
   have q121 := fun (q1 : ¬AlmostLE 2 q4 q5) => have q33 := (fun (q32 : ¬Grow 2 1 (max q10 0)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q32) :); have q34 := (@Iff.mp _ (Tropic.Cmp q7 2 q15 q11) (@RTrop.grow _ _ _ _)
     (Classical.byContradiction q33) :); have q39 := (fun (q26 : ¬Tropic.Good q7 false false q12) => have q28 := (Tropic.Op.maxComp q7 q9 (Tropic.Step.zero q7) q26 :); have q29 := (Tropic.Lin.ofGood _ _ false q11 false _ _
     (Tropic.spot_intro q7 q16 5 q13 29 rfl rfl) q28 :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 6)) q27 (Tropic.Pack.spot (Nat.pow 29 5)) q29 :); have q31 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q7 q16 _ q11 _ (Tropic.Lin.rzNeg _ _ _ q19)) _ q30 :); (Tropic.Lin.finish q7 q16 false q11 false (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.spot_intro q7 q16 4 q11 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot
     (Nat.pow 29 5)))) q31 0 (@Tropic.checked q7 q16 _ 29 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q34 q37) :) :); have q40 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q39) :); have q41 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _
     (Tropic.spot_intro q7 q16 3 q12 29 rfl rfl) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q18 q25) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q41 :);
     have q43 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q24) _ q42 :); have q47 := (fun (q45 : Tropic.Good q7 false false q13) => Tropic.Lin.finish q7 q16 false q11 false (Tropic.Pack.spot (Nat.pow 29 4))
     (Tropic.spot_intro q7 q16 4 q11 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 5)))) (@Tropic.Lin.plus q7 q16 _ q11 _ (@Tropic.Lin.ofZero q7 q16 _ q11 _ (Tropic.Lin.rzNeg _ _ _ q19)) _
     (@Tropic.Lin.plus q7 q16 _ q11 _ q27 _ (@Tropic.Lin.ofGood q7 q16 _ q11 _ q13 _ (Tropic.spot_intro q7 q16 5 q13 29 rfl rfl) q45))) 0 (@Tropic.checked q7 q16 _ 29 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q34 q37) :); have q62 := (fun
     (q60 : Tropic.Cmp q7 q48 q11 q12) => Tropic.Step.cmp_link _ _ _ _ q60 (Tropic.Step.cmp_link _ _ _ _ q34 q37) (Classical.byContradiction q39) :); have q63 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q7 q16 3 q12 29 rfl rfl) q62 :); have q67 := (fun (q58 : ¬Tropic.Cmp q7 q48 q11 q9) => have q59 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q16 0 q9 29 rfl rfl) q58 :);
     have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) q59 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q63 :); have q65 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q7 q16 _ q11 _ q17) _ q64 :); (Tropic.Lin.finish q7 q16 false q11 true (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.spot_intro q7 q16 4 q11 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 3))))) q65 0 (@Tropic.checked q7 q16 _ 29 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q34 q37) :) :); have q68 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q16 4 q11 29 rfl rfl) _ _
     (Tropic.spot_intro q7 q16 0 q9 29 rfl rfl) (Classical.byContradiction q67) (Tropic.Step.cmp_link _ _ _ _ q34 q37) (Tropic.Mag.twoMark q7 (Scale.v q2.u)) :); have q71 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q67)
     (Tropic.Step.cmp_link _ _ _ _ q34 q37) :); have q73 := (fun (q70 : Tropic.Cmp q7 q48 q9 q12) => Tropic.Step.cmp_link _ _ _ _ q70 q71 (Classical.byContradiction q39) :); have q74 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q7 q16 3 q12 29 rfl rfl) q73 :); have q79 := (fun (q69 : ¬Tropic.Cmp q7 q48 q9 q13) => have q75 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q16 5 q13 29 rfl rfl) q69 :);
     have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q74 (Tropic.Pack.spot (Nat.pow 29 5)) q75 :); (Tropic.Lin.finish q7 q16 false q9 false (Tropic.Pack.spot (Nat.pow 29 0))
     (Tropic.spot_intro q7 q16 0 q9 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))))) (Tropic.Pack.spot
     (Nat.pow 29 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.spot (Nat.pow 29 5)))) (Tropic.Lin.plus _ _ _ _ _ q77 _ q76) 0 (@Tropic.checked q7 q16 _ 29 rfl rfl) q71 :) :);
     have q80 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q16 0 q9 29 rfl rfl) _ _ (Tropic.spot_intro q7 q16 5 q13 29 rfl rfl) (Classical.byContradiction q79) q71 (Tropic.Mag.twoMark q7 (Scale.v q2.u)) :); have q103 := (fun
     (q44 : Tropic.Promo q7 true q13 (max (q8 - (Station.tax (z u) (lip s) + max (std w) 0 * std (Stamp.nu s))) 0)) => have q49 := (Tropic.Step.cmp_link _ q48 _ _ (@Tropic.Step.promo_cmp q7 q13 _ _ q44) q47 :);
     have q81 := (Tropic.Mag.plus _ _ _ _ q80 _ (@Tropic.Mag.weak q7 q16 _ q48 q13 _ (Tropic.spot_intro q7 q16 5 q13 29 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 10 _ 29 rfl rfl) (@Tropic.Step.promo_cmp q7 q13 _ _ q44) q47
     (Tropic.Mag.twoMark q7 (Scale.v q2.u))) :); have q84 := (fun (q50 : Tropic.Cmp q7 q48 q14 q15) => have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q16 14 q14 29 rfl rfl) _ _
     (Tropic.spot_intro q7 q16 15 q15 29 rfl rfl) q50 q53 (Tropic.Mag.twoMark q7 (Scale.v q2.u)) :); have q55 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q16 _ _ (@Tropic.Mag.negUnit q7 q16 _ (@Tropic.Mag.ofOne q7 q16 _
     (Tropic.spot_intro q7 q16 15 q15 29 rfl rfl)))) _ q54 :); have q56 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q16 14 q14 29 rfl rfl) _ q55 (@Tropic.checked q7 q16 _ 29 rfl rfl) :); have q57 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q16 15 q15 29 rfl rfl) _ _ (Tropic.spot_intro q7 q16 4 q11 29 rfl rfl) q34 q37 q56 :); have q82 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q57 _ q68) _ q81 :);
     have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 q16 10 _ 29 rfl rfl) _ _ (Tropic.spot_intro q7 q16 15 q15 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q49 _ q82 (@Tropic.checked q7 q16 _ 29 rfl rfl) :);
     (Tropic.Mag.finish _ _ q83 :) :); have q85 := (Tropic.Mag.weak _ _ _ q48 _ _ (Tropic.spot_intro q7 q16 14 q14 29 rfl rfl) _ _ (Tropic.spot_intro q7 q16 16 2 29 rfl rfl) (Tropic.Step.cost_ub _ _ q84) q53 (Tropic.Mag.twoMark q7
     (Scale.v q2.u)) :); have q98 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q16 _ _ (@Tropic.Mag.negUnit q7 q16 _ (@Tropic.Mag.ofOne q7 q16 _ (Tropic.spot_intro q7 q16 15 q15 29 rfl rfl)))) _ (Tropic.Mag.plus _ _ _ _ q85 _ q97) :);
     have q99 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q16 14 q14 29 rfl rfl) _ q98 (@Tropic.checked q7 q16 _ 29 rfl rfl) :); have q100 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q16 15 q15 29 rfl rfl) _ _
     (Tropic.spot_intro q7 q16 4 q11 29 rfl rfl) q34 q37 q99 :); have q101 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q100 _ q68) _ q81 :); have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q7 q16 10 _ 29 rfl rfl) _ _ (Tropic.spot_intro q7 q16 15 q15 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q49 _ q101 (@Tropic.checked q7 q16 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q102 :) :);
     have q104 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q7 q16 10 _ 29 rfl rfl) q103 :); have q106 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) q104 (Tropic.Pack.spot
     (Nat.pow 29 9)) q105 :); have q112 := (Tropic.Lin.plus _ _ _ _ _ q43 _ (Tropic.Lin.plus _ _ _ _ _ q106 _ q111) :); have q119 := (fun (q113 : Tropic.Good q7 true true q13) => have q114 := (Tropic.Step.sign_zero _ q13
     (Tropic.Op.maxY q7 q9 (Tropic.Step.zero q7)) q113 :); have q115 := (Tropic.Lin.ofGood _ _ false q11 false _ _ (Tropic.spot_intro q7 q16 5 q13 29 rfl rfl) q114 :); have q116 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 29 6)) q27 (Tropic.Pack.spot (Nat.pow 29 5)) q115 :); have q117 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q16 _ q11 _ (Tropic.Lin.rzNeg _ _ _ q19)) _ q116 :); (Tropic.Lin.finish q7 q16 false q11 false
     (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.spot_intro q7 q16 4 q11 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 5)))) q117 0 (@Tropic.checked q7 q16 _ 29 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q34 q37) :) :);
     (Tropic.Lin.finish q7 q16 true q13 true (Tropic.Pack.spot (Nat.pow 29 5)) (@Tropic.spot_intro _ _ 5 _ 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3))
        (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 29 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 29 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))))) (Tropic.Pack.plus
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 29 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 29 13)))))) q112 0 (@Tropic.checked q7 q16 _ 29 rfl rfl) q119 :)
   exact Classical.byContradiction q121)

theorem fits_can (w : ℝ) : RC.Fits (u.z.slot (lip s) (std w) .canon) := by
  have hs := u.lip_live s
  have b : (u.z.slot (lip s) (std w) .canon).vol ≤ₐ[2] _ :=
    u.can_upper s w ⊤
  refine ⟨by rw [u.dim_X]; exact (HasSt.ofReal _ _).bdd, ?_,
    ⟨_, (HasSt.ofReal _ _).bdd, u.can_upper s w⟩⟩
  have hv := u.z.slot_vol_canon hs (x := std w) (by (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 := (z u).toSettings
                                                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                     let q6 := ScaleSeq.Slack 600000000
                                                     have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _
                                                       (@ScaleSeq.Slack_growth _)) (Tropic.Step.of_zero q5 q6 true q3)
                                                     have q9 := Tropic.Step.cmp_link q5 (Scale.v q2.G) q6 (Tropic.Step.one q5) (@And.right _ _ (@ScaleSeq.SlackS_cmp _)) q8
                                                     have q10 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => std w }) 0 (Tropic.Step.one q5) 5 rfl rfl
                                                     have q11 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => std w }) 1 (std w) 5 rfl rfl
                                                     have q14 := Tropic.checked q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => std w }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
                                                     have q16 := fun (q1 : ¬Scale.Mod q2.u (std w)) => have q12 := (Tropic.Step.cmp_z q5 (Scale.v q2.u) (std w) (Tropic.Step.one q5) q1 :); have q13 := (Tropic.Mag.weak _ _ _
                                                       (Tropic.Step.two q5) _ _ q11 _ _ q10 (And.left (trop_std w)) q12 (Tropic.Mag.twoMark q5 (Scale.v q2.u)) :); have q15 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q11 q1 q9 _ q13 q14 :);
                                                       (Tropic.Mag.finish _ _ q15 :)
                                                     exact Classical.byContradiction q16))
  have hl := u.z.intercept_lower hs
  rw [lip_mu,lip_nu] at hl
  rw [lip_nu] at hv
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := (z u).toSettings
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 := Curve.Bundle.vol (Station.slot (z u) (lip s) (std w) Swatch.canon)
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Scale.R.val q4
   let q9 := Tropic.Step.one q7
   have q11 := ScaleSeq.Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 54 rfl)
   have q12 := @Iff.mp _ (¬Tropic.Cmp q7 (ScaleSeq.Ej 0) (ScaleSeq.Ej 54) q9) (@Iff.refl _) q11
   have q13 := Tropic.Step.cmp_link q7 (Scale.v q2.sharp) (ScaleSeq.Ej 54) q9 (@And.right _ _ (@ScaleSeq.EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q12)
   let q15 := ceiling u.κ s + max w 0 * Stamp.nu s
   let q16 := Scale.ofReal q2.G q15
   let q17 := @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (q4 - q16)) (@Scale.R.val q2.G 0)
   let q18 := Tropic.Op.sub q7 q17 (q8 - Scale.R.val q16)
   let q19 := Scale.R.val (Station.intercept (z u) (lip s))
   let q20 := std (Stamp.nu s)
   let q21 := std w * q20
   let q22 := std q15
   let q23 := std (Stamp.width s) * q20
   let q24 : (Tropic.Basis q7) := { base := 23, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => q8) (Tropic.fork q7 2 (fun h => q8 - (q19 + q21)) (Tropic.fork q7 3 (fun h => q18) fun h =>
                                      q8 - Scale.R.val q16))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q22) fun h => q17) (Tropic.fork q7 7 (fun h => Tropic.Op.sub q7 q17 (Tropic.Step.zero q7)) (Tropic.fork q7 8 (fun h =>
                                      Tropic.Step.zero q7) fun h => q19)))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => q21) fun h => q19 + q21) (Tropic.fork q7 12 (fun h => std (Stamp.width s)) (Tropic.fork q7 13
     (fun h => q20) fun h => q23))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => -q23) fun h => -q23 - q19) (Tropic.fork q7 17 (fun h => Tropic.Op.sub q7 (max (-q23 - q19) 0) (-q23 - q19)) (Tropic.fork q7 18 (fun h => max (-q23 - q19) 0)
     fun h => std w)))) }
   have q25 := Tropic.spot_intro q7 q24 4 (q8 - Scale.R.val q16) 23 rfl rfl
   have q26 := Tropic.Lin.radd _ _ _ _ q25 _ _ (Tropic.spot_intro q7 q24 5 q22 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) (Tropic.Op.subRow q7 q8 q22)
   have q27 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 q24 q18 _ (@Tropic.spot_intro q7 q24 3 q18 23 rfl rfl) _ _ q25 q17 _ (@Tropic.spot_intro q7 q24 6 q17 23 rfl rfl) (@Tropic.Op.subRow q7 q17 _))
   have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q24 _ (@Tropic.Lin.radd q7 q24 q19 _ (@Tropic.spot_intro q7 q24 9 q19 23 rfl rfl) q21 _ (@Tropic.spot_intro q7 q24 10 q21 23 rfl rfl) _ _
     (@Tropic.spot_intro q7 q24 11 _ 23 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q7 q24 _ (@Tropic.Lin.radd q7 q24 _ _ (@Tropic.spot_intro q7 q24 2 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 11 _ 23 rfl rfl) q8 _
     (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) (@Tropic.Op.subRow q7 q8 _)))
   have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q24 _ _ (@Tropic.spot_intro q7 q24 7 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 8 _ 23 rfl rfl) q17 _ (@Tropic.spot_intro q7 q24 6 q17 23 rfl rfl)
     (@Tropic.Op.subRow q7 q17 _)) _ q28
   have q30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q26 _ q27) _ q29
   have q31 := Tropic.spot_intro q7 q24 8 (Tropic.Step.zero q7) 23 rfl rfl
   have q32 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q7))
   let q35 := Tropic.Step.two q7
   have q36 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.rzPlus q7 q24 _ (@Tropic.Lin.rzNeg q7 q24 _ q26) _ (@Tropic.Lin.radd q7 q24 q18 _ (@Tropic.spot_intro q7 q24 3 q18 23 rfl rfl) _ _ q25 q17 _
     (@Tropic.spot_intro q7 q24 6 q17 23 rfl rfl) (@Tropic.Op.subRow q7 q17 _)))
   have q48 := fun (q46 : Tropic.Cmp q7 2 q9 q17) => Iff.mp (@Iff.refl _) b (@Iff.mpr _ _ (@RTrop.grow _ _ _ _) q46)
   have q70 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q24 _ _ (@Tropic.spot_intro q7 q24 16 _ 23 rfl rfl) q19 _ (Tropic.spot_intro q7 q24 9 q19 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 15 _ 23 rfl rfl)
     (@Tropic.Op.subRow q7 _ q19)) _ (@Tropic.Lin.rzNeg q7 q24 _ (@Tropic.Lin.radd q7 q24 _ _ (@Tropic.spot_intro q7 q24 17 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 16 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 18 _ 23 rfl rfl)
     (@Tropic.Op.subRow q7 _ _)))
   have q71 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q24 _ _ (@Tropic.spot_intro q7 q24 15 _ 23 rfl rfl) q23 _ (@Tropic.spot_intro q7 q24 14 q23 23 rfl rfl) _ _ q31 (@Tropic.Op.negRow q7 q23)) _ q70
   have q72 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q7))
   have q73 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q71) (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q31 q72)
   have q75 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q24 0 q9 23 rfl rfl)
   have q76 := Tropic.Mag.ofUnit q7 q24 2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Mag.negUnit _ _ _ q75)
   have q77 := Tropic.spot_intro q7 q24 12 (std (Stamp.width s)) 23 rfl rfl
   have q99 := Tropic.Lin.ofGood _ _ true q19 false _ _ (@Tropic.spot_intro q7 q24 17 _ 23 rfl rfl) (@Tropic.Op.maxX q7 _ _)
   have q105 := Tropic.spot_intro q7 q24 18 (max (-q23 - q19) 0) 23 rfl rfl
   have q106 := @Iff.mp _ (¬Tropic.Cmp q7 q2.bar q9 (max (-q23 - q19) 0)) (@Iff.refl _) hl
   have q112 := Tropic.spot_intro q7 q24 7 (Tropic.Op.sub q7 q17 (Tropic.Step.zero q7)) 23 rfl rfl
   have q143 := Tropic.spot_intro q7 q24 2 (q8 - (q19 + q21)) 23 rfl rfl
   have q144 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q9 (q8 - (q19 + q21))) (@Iff.refl _) hv
   have q148 := fun (q1 : ¬Grow 2 q4 1) => have q10 := (fun (q5 : Tropic.Cmp q7 2 q8 q9) => q1 (@Iff.mpr _ _ (@RTrop.grow _ _ q4 _) q5) :); have q42 := (fun (q37 : Tropic.Cmp q7 q35 q8 q22) => have q38 := (Tropic.Step.cmp_link _ _ _ _ q37
     (Tropic.Step.cmp_z _ _ _ _ q10) :); have q39 := (Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q7 q24 5 q22 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 0 q9 23 rfl rfl) (@And.left _ _ (@trop_std q15)) q38 (Tropic.Mag.twoMark q7 2) :);
     have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 5 q22 23 rfl rfl) q37 (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.twoMark q7 2) :);
     have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q9 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) q10 q13 _ (Tropic.Mag.plus _ _ _ _ q39 _ q40) (@Tropic.checked q7 q24 _ 23 rfl rfl) :);
     (Tropic.Mag.finish _ _ q41 :) :); have q43 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q24 5 q22 23 rfl rfl) q42 :); have q44 := (Tropic.Lin.plus _ _ _ _ _ q36 (Tropic.Pack.spot (Nat.pow 23 5)) q43 :);
     have q53 := (fun (q45 : Tropic.Cmp q7 q35 q8 q17) => have q49 := (Tropic.Step.cmp_link _ _ _ _ q45 (Tropic.Step.cmp_z _ _ _ _ q10) :); have q50 := (Tropic.Mag.strong q7 q24 2 2 q17 (Tropic.Pack.spot (Nat.pow 23 6))
     (Tropic.spot_intro q7 q24 6 q17 23 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.spot_intro q7 q24 0 q9 23 rfl rfl) q48 q49 :); have q51 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) _ _
     (Tropic.spot_intro q7 q24 6 q17 23 rfl rfl) q45 (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.twoMark q7 2) :); have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q9 23 rfl rfl) _ _
     (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) q10 q13 _ (Tropic.Mag.plus _ _ _ _ q50 _ q51) (@Tropic.checked q7 q24 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q52 :) :); have q54 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q7 q24 6 q17 23 rfl rfl) q53 :); have q58 := (fun (q34 : ¬Tropic.Cmp q7 q35 q8 q18) => have q55 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q24 3 q18 23 rfl rfl) q34 :);
     have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 6)) q54 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q55 :); (Tropic.Lin.finish q7 q24 false q8 false (Tropic.Pack.spot (Nat.pow 23 1))
     (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.spot
     (Nat.pow 23 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q56) 0 (@Tropic.checked q7 q24 _ 23 rfl rfl)
     (Tropic.Step.cmp_z _ _ _ _ q10) :) :); have q59 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q58) (Tropic.Step.cmp_z _ _ _ _ q10) :); have q64 := (fun (q33 : Tropic.Promo q7 true q18 q22) =>
     have q60 := (Tropic.Step.cmp_link _ q35 _ _ (Tropic.Step.promo_cmp _ _ _ _ q33) q59 :); have q61 := (Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q7 q24 5 q22 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 0 q9 23 rfl rfl)
     (@And.left _ _ (@trop_std q15)) q60 (Tropic.Mag.twoMark q7 2) :); have q62 := (Tropic.Mag.plus _ _ _ _ q61 _ (@Tropic.Mag.plus q7 q24 _ _ (@Tropic.Mag.weak q7 q24 _ q35 q8 _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) q18 _
     (Tropic.spot_intro q7 q24 3 q18 23 rfl rfl) (Classical.byContradiction q58) (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.twoMark q7 2)) _ (@Tropic.Mag.weak q7 q24 _ q35 q18 _ (Tropic.spot_intro q7 q24 3 q18 23 rfl rfl) q22 _
     (Tropic.spot_intro q7 q24 5 q22 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q33) q59 (Tropic.Mag.twoMark q7 2))) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q9 23 rfl rfl) _ _
     (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) q10 q13 _ q62 (@Tropic.checked q7 q24 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q63 :) :); have q65 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q24 5 q22 23 rfl rfl) q64 :);
     have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q31 q32) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q65 :); have q67 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q18 _ q30) _ q66 :); have q93 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 3 q18 23 rfl rfl) (Classical.byContradiction q58)
     (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.twoMark q7 2) :); have q110 := (fun (q68 : Tropic.Promo q7 false q18 q19) => have q78 := (Tropic.Step.cmp_link _ q35 _ _ (Tropic.Step.promo_cmp _ _ _ _ q68) q59 :); have q96 := (fun
     (q74 : Tropic.Promo q7 true q19 q23) => have q79 := (Tropic.Step.cmp_link _ q35 _ _ (Tropic.Step.promo_cmp _ _ _ _ q74) q78 :); have q80 := (Tropic.Mag.ofMul _ _ _ _ q77 _ _ (Tropic.spot_intro q7 q24 13 q20 23 rfl rfl) _ _
     (Tropic.spot_intro q7 q24 14 q23 23 rfl rfl) rfl q79 :); have q81 := (Tropic.Mag.ofUnit q7 q24 2 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 14)))) q80 :); have q85 := (fun (q82 : Tropic.Good q7 false false q20) => have q83 := (Tropic.Step.prod_right q7 (std (Stamp.width s)) q20 q23 rfl q82 :); (Tropic.Step.cmp_link _ q35 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q74) q78 q83 :) :); have q86 := (Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q7 q24 13 q20 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 0 q9 23 rfl rfl) (@And.left _ _ (@trop_std _)) q85
     (Tropic.Mag.twoMark q7 2) :); have q87 := (Tropic.Mag.plus _ _ _ _ q76 _ (Tropic.Mag.plus _ _ _ _ q81 _ q86) :); have q91 := (fun (q88 : Tropic.Good q7 false false (std (Stamp.width s))) => have q89 := (Tropic.Step.prod_left q7 (std
     (Stamp.width s)) q20 q23 rfl q88 :); (Tropic.Step.cmp_link _ q35 _ _ (Tropic.Step.promo_cmp _ _ _ _ q74) q78 q89 :) :); have q92 := (Tropic.Mag.weak _ _ _ q35 _ _ q77 _ _ (Tropic.spot_intro q7 q24 0 q9 23 rfl rfl) (@And.left _ _
     (@trop_std _)) q91 (Tropic.Mag.twoMark q7 2) :); have q94 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q92 _ q93) _ (@Tropic.Mag.plus q7 q24 _ _ (@Tropic.Mag.weak q7 q24 _ q35 q18 _
     (Tropic.spot_intro q7 q24 3 q18 23 rfl rfl) q19 _ (Tropic.spot_intro q7 q24 9 q19 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q68) q59 (Tropic.Mag.twoMark q7 2)) _ (@Tropic.Mag.weak q7 q24 _ q35 q19 _
     (Tropic.spot_intro q7 q24 9 q19 23 rfl rfl) q23 _ (Tropic.spot_intro q7 q24 14 q23 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q74) q78 (Tropic.Mag.twoMark q7 2))) :); have q95 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q24 0 q9 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) q10 q13 _ (Tropic.Mag.plus _ _ _ _ q87 _ q94) (@Tropic.checked q7 q24 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q95 :) :);
     have q97 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q24 14 q23 23 rfl rfl) q96 :); have q103 := (fun (q69 : ¬Tropic.Promo q7 true q19 (max (-q23 - q19) 0)) => have q98 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (@Tropic.spot_intro q7 q24 18 _ 23 rfl rfl) q69 :); have q100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))) q98 (Tropic.Pack.spot (Nat.pow 23 17)) q99 :); have q101 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) q97 _ q100 :); (Tropic.Lin.finish q7 q24 true q19 false (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro q7 q24 9 q19 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 17)) (Tropic.Pack.spot
     (Nat.pow 23 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))))))) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 18))) (Tropic.Pack.spot (Nat.pow 23 17))))) (Tropic.Lin.plus _ _ _ _ _ q73 _ q101) 0 (@Tropic.checked q7 q24 _ 23 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q68) :) :);
     have q104 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q103) :); have q107 := (Tropic.Mag.strong q7 q24 2 q2.bar (max (-q23 - q19) 0) (Tropic.Pack.spot (Nat.pow 23 18)) q105 q9 (Tropic.Pack.spot (Nat.pow 23 0))
     (Tropic.spot_intro q7 q24 0 q9 23 rfl rfl) q106 (Tropic.Step.cmp_link _ q35 _ _ q104 q78) :); have q108 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q107 _ q93) _ (@Tropic.Mag.plus q7 q24 _ _
     (@Tropic.Mag.weak q7 q24 _ q35 q18 _ (Tropic.spot_intro q7 q24 3 q18 23 rfl rfl) q19 _ (Tropic.spot_intro q7 q24 9 q19 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q68) q59 (Tropic.Mag.twoMark q7 2)) _
     (@Tropic.Mag.weak q7 q24 _ q35 q19 _ (Tropic.spot_intro q7 q24 9 q19 23 rfl rfl) _ _ q105 q104 q78 (Tropic.Mag.twoMark q7 2))) :); have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q9 23 rfl rfl) _ _
     (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) q10 q13 _ q108 (@Tropic.checked q7 q24 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q109 :) :); have q111 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q24 9 q19 23 rfl rfl) q110 :);
     have q113 := (Tropic.Step.of_zero _ (Tropic.Op.sub q7 q17 (Tropic.Step.zero q7)) true (@Tropic.Op.maxComp q7 _ _ q59) :); have q114 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))
     (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q112 q113) (Tropic.Pack.spot (Nat.pow 23 9)) q111 :); have q132 := (fun (q115 : Tropic.Promo q7 false q18 q21) => have q116 := (Tropic.Step.cmp_link _ q35 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q115) q59 :); have q117 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q24 19 (std w) 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 13 q20 23 rfl rfl) _ _
     (Tropic.spot_intro q7 q24 10 q21 23 rfl rfl) rfl q116 :); have q118 := (Tropic.Mag.ofUnit q7 q24 2 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 10)))) q117 :); have q122 := (fun (q119 : Tropic.Good q7 false false (std w)) => have q120 := (Tropic.Step.prod_left q7 (std w) q20 q21 rfl q119 :); (Tropic.Step.cmp_link _ q35 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q115) q59 q120 :) :); have q123 := (Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q7 q24 19 (std w) 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 0 q9 23 rfl rfl) (@And.left _ _ (@trop_std w)) q122
     (Tropic.Mag.twoMark q7 2) :); have q124 := (Tropic.Mag.plus _ _ _ _ q76 _ (Tropic.Mag.plus _ _ _ _ q118 _ q123) :); have q128 := (fun (q125 : Tropic.Good q7 false false q20) => have q126 := (Tropic.Step.prod_right q7
     (std w) q20 q21 rfl q125 :); (Tropic.Step.cmp_link _ q35 _ _ (Tropic.Step.promo_cmp _ _ _ _ q115) q59 q126 :) :); have q129 := (Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q7 q24 13 q20 23 rfl rfl) _ _
     (Tropic.spot_intro q7 q24 0 q9 23 rfl rfl) (@And.left _ _ (@trop_std _)) q128 (Tropic.Mag.twoMark q7 2) :); have q130 := (Tropic.Mag.plus _ _ _ _ q129 _ (@Tropic.Mag.plus q7 q24 _ _ q93 _ (@Tropic.Mag.weak q7 q24 _ q35 q18 _
     (Tropic.spot_intro q7 q24 3 q18 23 rfl rfl) q21 _ (Tropic.spot_intro q7 q24 10 q21 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q115) q59 (Tropic.Mag.twoMark q7 2))) :); have q131 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q24 0 q9 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) q10 q13 _ (Tropic.Mag.plus _ _ _ _ q124 _ q130) (@Tropic.checked q7 q24 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q131 :) :);
     have q133 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q24 10 q21 23 rfl rfl) q132 :); have q139 := (fun (q136 : Tropic.Good q7 true true q18) => have q137 := (Tropic.Step.sign_zero _ q18
     (@Tropic.Op.maxX q7 _ _) q136 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q58) (Tropic.Step.cmp_z _ _ _ _ q10) q137 :) :); have q141 := (fun (q14 : ¬Tropic.Promo q7 false q18 (q8 - (q19 + q21))) =>
     have q134 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 10)) q133 (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.Lin.ofNotPromo q7 q24 q18 _ _ _ (@Tropic.spot_intro q7 q24 2 _ 23 rfl rfl) q14) :);
     have q135 := (Tropic.Lin.plus _ _ _ _ _ q67 _ (Tropic.Lin.plus _ _ _ _ _ q114 _ q134) :); (Tropic.Lin.finish q7 q24 true q18 true (Tropic.Pack.spot (Nat.pow 23 3)) (@Tropic.spot_intro q7 _ 3 q18 23 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot
     (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 1)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 7))) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 2))))) q135 0 (@Tropic.checked q7 q24 _ 23 rfl rfl) q139 :) :);
     have q142 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q141) :); have q145 := (Tropic.Mag.strong q7 q24 2 (Scale.v q2.u) (q8 - (q19 + q21)) (Tropic.Pack.spot (Nat.pow 23 2)) q143 q9 (Tropic.Pack.spot (Nat.pow 23 0))
     (Tropic.spot_intro q7 q24 0 q9 23 rfl rfl) q144 (Tropic.Step.cmp_link _ q35 _ _ q142 q59) :); have q146 := (Tropic.Mag.plus _ _ _ _ q145 _ (@Tropic.Mag.plus q7 q24 _ _ q93 _ (@Tropic.Mag.weak q7 q24 _ q35 q18 _
     (Tropic.spot_intro q7 q24 3 q18 23 rfl rfl) _ _ q143 q142 q59 (Tropic.Mag.twoMark q7 2))) :); have q147 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _
     (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) q10 q13 _ q146 (@Tropic.checked q7 q24 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q147 :)
   exact Classical.byContradiction q148)

theorem width {w : ℝ} (hw : 0 ≤ w) : u.z.Width (std w) :=
  ⟨by (suffices q0 : 0 ≤ w from (by
          set_option backward.isDefEq.respectTransparency false in
          have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
          have q2 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q1 (@Transfer.tr_std ShelfModel.Stage.first ℝ 0)
          have q3 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std w) _ (fun i => w) q2 (@Transfer.tr_std ShelfModel.Stage.first ℝ w)
          have q4 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q3
          exact Transfer.finish _ _ q4 (fun (q5 : ShelfModel.Sample) => q0))); exact hw, by (set_option backward.isDefEq.respectTransparency false in
                                                                                             let q2 := (z u).toParams
                                                                                             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                             let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                             let q6 := ScaleSeq.Slack 600000000
                                                                                             have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5
                                                                                               (Tropic.Step.zero q5) q6) (@And.left _ _ (@ScaleSeq.Slack_growth _)) (Tropic.Step.of_zero q5 q6 true q3)
                                                                                             have q9 := Tropic.Step.cmp_link q5 (Scale.v q2.G) q6 (Tropic.Step.one q5) (@And.right _ _ (@ScaleSeq.SlackS_cmp _)) q8
                                                                                             have q10 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => std w }) 0
                                                                                               (Tropic.Step.one q5) 5 rfl rfl
                                                                                             have q11 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => std w }) 1 (std w) 5 rfl rfl
                                                                                             have q14 := Tropic.checked q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => std w }) (Tropic.Pack.plus
                                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                               (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
                                                                                             have q16 := fun (q1 : ¬Scale.Mod (Params.d q2) (std w)) => have q12 := (Tropic.Step.cmp_z q5 (Scale.v (Params.d q2)) (std w)
                                                                                               (Tropic.Step.one q5) q1 :); have q13 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q5) _ _ q11 _ _ q10 (And.left (trop_std w)) q12
                                                                                               (Tropic.Mag.twoMark q5 (Scale.v (Params.d q2))) :); have q15 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q11 q1 q9 _ q13 q14 :);
                                                                                               (Tropic.Mag.finish _ _ q15 :)
                                                                                             exact Classical.byContradiction q16)⟩

theorem dim_V {w : ℝ} (hw : 0 ≤ w) : (u.z.V (std w)).dim = u.z.G.ofReal w := by
  rw [u.z.dim_V (u.width hw), Scale.res_std]

theorem fits_sec {w : ℝ} (hw : 0 ≤ w) : RC.Fits (u.z.sec (std w)) := by
  refine ⟨by rw [u.dim_V hw]; exact (HasSt.ofReal _ _).bdd,
    by rw [u.z.sec_vol]; (set_option backward.isDefEq.respectTransparency false in
                          let q2 := (z u).G
                          have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          have q4 := @Scale.instIsStrictOrderedRingR q2
                          let q5 : Tropic.Kit := { K := Scale.R q2, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
                          have q7 := fun (q1 : @Not (@Grow (Scale.R q2) _ _ 2 0 1)) => Tropic.Step.cmp_z _ (Tropic.Step.two q5) (Tropic.Step.zero q5) (Tropic.Step.one q5) q1 rfl
                          exact Classical.byContradiction q7),
    ⟨0, by (set_option backward.isDefEq.respectTransparency false in
            let q2 := (z u).G
            have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
            have q4 := @Scale.instIsStrictOrderedRingR q2
            let q5 : Tropic.Kit := { K := Scale.R q2, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
            have q7 := fun (q1 : @Not (@Grow (Scale.R q2) _ _ 2 0 1)) => Tropic.Step.cmp_z _ (Tropic.Step.two q5) (Tropic.Step.zero q5) (Tropic.Step.one q5) q1 rfl
            exact Classical.byContradiction q7), fun X => .of_le (u.z.sec_upper X)⟩⟩


theorem port [RCPortalTheory] : ∃ v : Port, v.toPlay = u := by
  obtain ⟨W,i,⟨P⟩⟩ := RCPortalTheory.create u.venue u.d.wt (fun _ => rfl)
    (by change 1 ≺ u.z.bar; (set_option backward.isDefEq.respectTransparency false in
                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                             let q3 := (z u).toSettings
                             let q4 := q3.bar
                             have q5 := ScaleSeq.Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 54 rfl)
                             have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                             let q8 := Tropic.Step.one q7
                             have q9 := @Iff.mp _ (¬Tropic.Cmp q7 (ScaleSeq.Ej 0) (ScaleSeq.Ej 54) q8) (@Iff.refl _) q5
                             have q10 := Tropic.Step.cmp_link q7 (Scale.v q3.sharp) (ScaleSeq.Ej 54) q8 (@And.right _ _ (@ScaleSeq.EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
                             have q13 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.u) q4 q8) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q3))
                             have q14 := Tropic.spot_intro q7 ({ base := 5, env := Tropic.fork q7 0 (fun h => q8) fun h => q4 }) 1 q4 5 rfl rfl
                             have q15 := Tropic.spot_intro q7 ({ base := 5, env := Tropic.fork q7 0 (fun h => q8) fun h => q4 }) 0 q8 5 rfl rfl
                             have q18 := fun (q1 : ¬Much 2 1 q4) => have q12 := (fun (q11 : ¬Tropic.Cmp q7 (Tropic.Step.two q7) q4 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q11) :); have q16 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ q15
                               (Classical.byContradiction q12) (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.twoMark q7 (Scale.v q3.u)) :); have q17 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ _
                               (@Tropic.spot_intro _ _ 1 q4 5 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_u q3))) q10 _ q16 (@Tropic.checked q7 _ _ 5 rfl rfl) :); (Tropic.Mag.finish _ _ q17 :)
                             exact Classical.byContradiction q18)) u.has ⟨_,_,_,u.fits_sec (w := 0) le_rfl⟩
  exact ⟨@Port.mk u W i P, rfl⟩

end Play

namespace Tile
variable {u : Port} {s : Stamp} (t : Tile u s)

theorem volume : t.obj.vol = s.width := by
  have h := t.cold.st_vol
  rw [u.dim_X] at h
  exact h.unique (HasSt.ofReal _ _)

theorem upper_zero : (t.can 0).mass ≤ ceiling u.κ s := by
  obtain ⟨U, -, e⟩ := (t.link 0).attain (t.can 0).deg_top
  have h := u.can_upper s 0 U
  rw [max_self, zero_mul, add_zero] at h
  exact le_trans (le_add_of_nonneg_right (t.link 0).bias_nonneg)
    ((e.le (HasSt.ofReal _ _)).mpr h)

end Tile
end OAI.NumberTheory.ShaFiniteness.Init
