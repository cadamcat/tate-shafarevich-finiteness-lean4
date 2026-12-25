-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
-- OAI.NumberTheory.EllipticRank: sparse cardinal estimates.

public import OAI.NumberTheory.RankCircuits.Igneous.Rack
public import OAI.NumberTheory.RankCircuits.Frames.Size

/-!
# Frame ensemble indexing for the marker block.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA Growth ScaleSeq

def Rack.tileCount (r : Rack) := Frames.length (Fintype.card r.Marker)
abbrev Rack.Tile (r : Rack) := Fin r.tileCount

def tileCount : ℕˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Rack) (fun ρ => ℕ) (fun ρ => Rack.tileCount (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (fixed ℕ) (by
                          (set_option backward.isDefEq.respectTransparency false in
                           have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
                             (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Rack.tileCount ρ.2) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q6 :)
                           exact Transfer.doneClose _ _ q8))
abbrev Tile := HFin tileCount

theorem tileCount_pos : 0 < tileCount := by (suffices q0 : ∀ (capture : Rack), @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (Rack.tileCount capture) from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                have q12 := fun (q5 : ShelfModel.Stage) => have q10 := (fun (q6 : ShelfModel.Sample → Rack) (q7 : Rep q5 rack q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Rack)
                                                  (fixed Rack) _ rack _ q6 (@Transfer.Prog.models_empty q5) q7 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Rack.tileCount ρ.2) _ (fixed ℕ) _ q8 (@Transfer.tr_std q5 Type ℕ) :);
                                                  (Transfer.doneBase q5 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type Rack) q10 :)
                                                have q21 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :);
                                                  have q19 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
                                                  (@Transfer.Prog.models_empty q1) q3 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q12) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                  (fixed ℕ) _ tileCount _ (fun i => Rack.tileCount (q2 i)) q4 q14 :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q15 :); have q18 := (Transfer.finish _ _ q16 (fun
                                                  (q17 : ShelfModel.Sample) => q0 (q2 q17)) :); (Transfer.doneBase q1 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q19 :)
                                                exact Transfer.doneClose _ _ q21); intro capture); exact Frames.length_pos _

def frameRadius : ℝˢ :=
  Transfer.Prog.read ((_ : PUnit.{1}) × Rack) (fun ρ => ℝ) (fun ρ => Nat.cast (Frames.radius (delta% ρ.2).markers)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (fixed ℝ) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast (Frames.radius ρ.2.markers)) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q6 :)
       exact Transfer.doneClose _ _ q8))

private def markerBits : ℕˢ := Qbits 500 * 1000

set_option exponentiation.threshold 1024 in
private theorem marker_dyadic : markerCount = 2 ^ markerBits := by
  rw [markerCount_eq]
  unfold markerBits mN powerN
  rw [QN_pow_two]
  (suffices q0 : ∀ (capture : ℕ), HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) capture ^ OfNat.ofNat (nat_lit 1000) = HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (capture * Nat.cast (nat_lit 1000)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := Qbits 500
      have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q6 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 1000 ((2 ^ q4 : (Obj.El (fixed ℕ))) :)
      have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
      have q19 := fun (q1 : ShelfModel.Stage) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q17 := (fun
        (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q4) _ (@Transfer.Prog.models_push q1 _ _ _ _ q4 _ q2 (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ q4 : (Obj.El (fixed ℕ))) :) _ ((fun i =>
        Nat.cast 2 ^ q2 i : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q1) q7 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q4 1000) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3) (@Transfer.tr_std q1 ℕ _)) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q4 * 1000) _ (fun i =>
        q2 i * Nat.cast 1000) q10 q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 (q4 * 1000)) _ q12 :); have q14 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q8) q13 :);
        have q16 := (Transfer.finish _ _ q14 (fun (q15 : ShelfModel.Sample) => q0 (q2 q15)) :); (Transfer.doneBase q1 _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :)
      exact Transfer.doneClose _ _ q19); intro capture)
  simp only [pow_mul,Nat.cast_id]

private theorem bits_bound : (markerBits : ℝˢ) = Qbits 500 * 1000 := by
  unfold markerBits
  (suffices q0 : ∀ (capture : ℕ), Nat.cast (capture * Nat.cast (nat_lit 1000)) = HMul.hMul (α := ℝ) (Nat.cast capture) (Nat.cast (nat_lit 1000)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := Qbits 500
      have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
      let q6 := q4 * 1000
      have q10 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast q4) 1000
      have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q4 1000) _
        (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3) (@Transfer.tr_std q1 ℕ _)) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q6 _ (fun i => q2 i * Nat.cast 1000) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q6) _ q8 :); have q11 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ (hnatCast q4) _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1000 _ (fun i => Nat.cast 1000) q13 (@Transfer.tr_std q1 ℝ
        (Nat.cast 1000)) :); have q15 := (Transfer.tr_eq _ _ (hnatCast q6) _ _ _ q9 (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q14) :); have q17 := (Transfer.finish _ _ q15 (fun (q16 : ShelfModel.Sample) => q0 (q2 q16)) :);
        (Transfer.doneBase q1 _ q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q18 :)
      exact Transfer.doneClose _ _ q20); intro capture)
  norm_cast

private theorem std_radius {d n : ℕ} (h : d = 2 ^ n) :
    Frames.radius d ≤ 2 ^ ((3 + n*4)*n + 14 + n) := by
  rw [Frames.radius,h,Nat.clog_pow _ _ (by decide),add_assoc _ 14]
  rw [pow_add 2 ((3 + _)*_), pow_mul 2 (3 + _), pow_add 2 3,pow_mul 2 n 4]
  apply Nat.mul_le_mul le_rfl
  rw [pow_add]
  have : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
  omega

private theorem std_length {d b : ℕ} (h : Frames.radius d ≤ 2 ^ b) :
    Frames.length d ≤ 2 ^ ((b + 8*d + 2) * (d*d) * 2 + 8*d) := by
  have bin : Frames.bins d ≤ 2 ^ (b + 8*d + 2) := by
    rw [Frames.bins,pow_add,pow_add,pow_mul 2 8]
    change _ ≤ (2 ^ b * 256 ^ d) * 4
    rw [mul_assoc]
    have p : 0 < 2 ^ b * 256 ^ d := by positivity
    have := Nat.mul_le_mul_right (256 ^ d) h
    omega
  rw [Frames.length,pow_add,pow_mul 2,pow_mul 2,pow_mul 2 8]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_left bin _) _) le_rfl

set_option maxHeartbeats 4000000 in
private theorem frame_bits_numeric :
    (3 + markerBits * 4) * markerBits + 14 + markerBits ≤ Qbits 501 := by
  have h : (3 + (markerBits : ℝˢ) * 4) * markerBits + 14 + markerBits ≤ Qbits 501 := by
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
     let q3 : (Hy ℝ) := hnatCast markerBits
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     let q5 := 3 + q3 * 4
     let q6 := q5 * q3
     have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 12)
     let q8 := q6 + 14 + q3
     let q9 : (Hy ℝ) := hnatCast (Qbits 501)
     have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q12 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }
     let q13 := Tropic.Step.one q12
     have q15 := fun (q10 : Tropic.Good q12 false false q13) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q10)
     let q17 := Tropic.Step.two q12
     have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q19 := hlog (Q 501)
     let q20 := Tropic.Op.sub q12 q9 (2 * q19)
     let q21 := chainLog 500
     let q22 := hlog (Q 500)
     have q23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
     let q24 : (Tropic.Basis q12) := { base := 40037, env := Tropic.fork q12 12 (Tropic.fork q12 5 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q13) (Tropic.fork q12 1 (fun h => chainLog 501) fun h => q5)) (Tropic.fork q12 3 (fun h =>
                                         q3) (Tropic.fork q12 4 (fun h => q6) fun h => Tropic.Step.cost q12 q21))) (Tropic.fork q12 8 (Tropic.fork q12 6 (fun h => q21) (Tropic.fork q12 7 (fun h => q19) fun h => q22)) (Tropic.fork q12 10
                                         (Tropic.fork q12 9 (fun h => q20) fun h => 14) (Tropic.fork q12 11 (fun h => q6 + 14) fun h => q8)))) (Tropic.fork q12 18 (Tropic.fork q12 15 (Tropic.fork q12 13 (fun h => Tropic.Op.sub q12 q8 q9)
       (Tropic.fork q12 14 (fun h => q9) fun h => hnatCast (Qbits 500) * 1000)) (Tropic.fork q12 16 (fun h => hnatCast (Qbits 500)) (Tropic.fork q12 17 (fun h => Tropic.Op.sub q12 q3 (hnatCast (Qbits 500) * 1000)) fun h =>
       Tropic.Op.sub q12 q19 q9))) (Tropic.fork q12 21 (Tropic.fork q12 19 (fun h => 2 * q19) (Tropic.fork q12 20 (fun h => 2 * q22) fun h => Tropic.Op.sub q12 (hnatCast (Qbits 500)) (2 * q22))) (Tropic.fork q12 23 (Tropic.fork q12 22
       (fun h => Tropic.Op.sub q12 q19 (chainLog 501)) fun h => Tropic.Op.sub q12 q22 q21) (Tropic.fork q12 24 (fun h => 3) fun h => q3 * 4)))) }
     have q25 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q24 10 14 40037 rfl rfl) _ _ (Tropic.spot_intro q12 q24 0 q13 40037 rfl rfl) _ _ (Tropic.Op.castRow q12 14)
     have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q24 4 q6 40037 rfl rfl) _ _ (Tropic.spot_intro q12 q24 10 14 40037 rfl rfl) _ _ (@Tropic.spot_intro q12 q24 11 _ 40037 rfl rfl) rfl
     have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q25) _ q26
     have q28 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q12 q24 _ _ (@Tropic.spot_intro q12 q24 15 _ 40037 rfl rfl) _ _ (@Tropic.spot_intro q12 q24 16 _ 40037 rfl rfl) 1 1000 (@Tropic.Op.scaleMul q12 _ _ _ 1 1000
       (@Tropic.Op.flipMul q12 _ _ _ rfl) (@Tropic.Op.castRow q12 1000)))
     have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q24 _ (@Tropic.Lin.radd q12 q24 _ _ (@Tropic.spot_intro q12 q24 13 _ 40037 rfl rfl) q9 _ (@Tropic.spot_intro q12 q24 14 q9 40037 rfl rfl) q8 _
       (@Tropic.spot_intro q12 q24 12 q8 40037 rfl rfl) (@Tropic.Op.subRow q12 q8 q9))) _ q28
     have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q24 _ _ (@Tropic.spot_intro q12 q24 11 _ 40037 rfl rfl) q3 _ (@Tropic.spot_intro q12 q24 3 q3 40037 rfl rfl) q8 _ (@Tropic.spot_intro q12 q24 12 q8 40037 rfl rfl) rfl) _ q29
     have q31 := Tropic.spot_intro q12 q24 19 (2 * q19) 40037 rfl rfl
     have q32 := Tropic.Op.scaleMul q12 2 q19 (2 * q19) 1 2 rfl (Tropic.Op.castRow q12 2)
     have q33 := Tropic.Lin.rscale _ _ _ _ q31 _ _ (Tropic.spot_intro q12 q24 7 q19 40037 rfl rfl) _ _ q32
     have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q12 q24 _ (@Tropic.Lin.radd q12 q24 _ _ (@Tropic.spot_intro q12 q24 18 _ 40037 rfl rfl) q9 _ (@Tropic.spot_intro q12 q24 14 q9 40037 rfl rfl) q19 _
       (@Tropic.spot_intro q12 q24 7 q19 40037 rfl rfl) (@Tropic.Op.subRow q12 q19 q9)) 2) _ (Tropic.Lin.rzNeg _ _ _ q33)
     have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q24 _ _ (@Tropic.spot_intro q12 q24 17 _ 40037 rfl rfl) _ _ (@Tropic.spot_intro q12 q24 15 _ 40037 rfl rfl) q3 _ (@Tropic.spot_intro q12 q24 3 q3 40037 rfl rfl)
       (@Tropic.Op.subRow q12 q3 _)) _ q34
     have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q24 9 q20 40037 rfl rfl) _ _ q31 _ _ (Tropic.spot_intro q12 q24 14 q9 40037 rfl rfl) (Tropic.Op.subRow q12 q9 (2 * q19))
     have q37 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q12 q24 _ (@Tropic.Lin.rscale q12 q24 _ _ (@Tropic.spot_intro q12 q24 20 _ 40037 rfl rfl) q22 _ (@Tropic.spot_intro q12 q24 8 q22 40037 rfl rfl) 1 2
       (@Tropic.Op.scaleMul q12 _ q22 _ 1 2 rfl (Tropic.Op.castRow q12 2)))) 1000
     have q38 := Tropic.Lin.rzPlus _ _ _ q37 _ (@Tropic.Lin.rzTimes q12 q24 _ (@Tropic.Lin.radd q12 q24 _ _ (@Tropic.spot_intro q12 q24 21 _ 40037 rfl rfl) _ _ (@Tropic.spot_intro q12 q24 20 _ 40037 rfl rfl) _ _
       (@Tropic.spot_intro q12 q24 16 _ 40037 rfl rfl) (@Tropic.Op.subRow q12 _ _)) 1000)
     have q39 := Tropic.Lin.rzPlus _ _ _ q35 _ (Tropic.Lin.rzPlus _ _ _ q36 _ q38)
     have q40 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q27 _ q30) _ q39
     have q42 := Tropic.spot_intro q12 q24 1 (chainLog 501) 40037 rfl rfl
     have q44 := Tropic.Lin.ofZero _ _ false (chainLog 501) _ (@Tropic.Lin.rzNeg q12 q24 _ (@Tropic.Lin.radd q12 q24 _ _ (@Tropic.spot_intro q12 q24 22 _ 40037 rfl rfl) _ _ q42 q19 _ (Tropic.spot_intro q12 q24 7 q19 40037 rfl rfl)
       (@Tropic.Op.subRow q12 q19 _)))
     have q46 := Tropic.spot_intro q12 q24 22 (Tropic.Op.sub q12 q19 (chainLog 501)) 40037 rfl rfl
     have q47 := @Iff.mp _ (Tropic.Good q12 false false (Tropic.Op.sub q12 q19 (chainLog 501))) (Tropic.Op.eqSub q12 q19 (chainLog 501)) (chainLog_def 501)
     have q48 := Tropic.Lin.ofGood _ _ _ (chainLog 501) _ _ _ q46 q47
     have q50 := chainLog_gap (@Nat.le_of_ble_eq_true (Nat.succ 500) 501 rfl)
     have q51 := @Iff.mp _ (¬Tropic.Cmp q12 q21 (chainLog 501) q13) (@Iff.refl _) q50
     have q53 := fun (q43 : ¬Tropic.Cmp q12 q17 (chainLog 501) q19) => have q45 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q24 7 q19 40037 rfl rfl) q43 :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 40037 7))) q45 (Tropic.Pack.spot (Nat.pow 40037 22)) q48 :);
       (Tropic.Lin.finish q12 q24 false (chainLog 501) true (Tropic.Pack.spot (Nat.pow 40037 1)) q42 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40037 22)) (Tropic.Pack.spot
          (Nat.pow 40037 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 7))) (Tropic.Pack.spot (Nat.pow 40037 22))))
          (Tropic.Lin.plus _ _ _ _ _ q44 _ q49) 0 (@Tropic.checked q12 q24 _ 40037 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q51) :)
     have q54 := Tropic.Mag.weak _ _ _ _ _ _ q42 _ _ (Tropic.spot_intro q12 q24 7 q19 40037 rfl rfl) (Classical.byContradiction q53) (Tropic.Step.cmp_z _ _ _ _ q51) (Tropic.Mag.twoMark q12 q21)
     have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q12 q24 _ (@Tropic.Lin.radd q12 q24 _ _ (@Tropic.spot_intro q12 q24 17 _ 40037 rfl rfl) _ _ (@Tropic.spot_intro q12 q24 15 _ 40037 rfl rfl) q3 _
       (@Tropic.spot_intro q12 q24 3 q3 40037 rfl rfl) (@Tropic.Op.subRow q12 q3 _)) _ q33) _ (@Tropic.Lin.rzPlus q12 q24 _ (@Tropic.Lin.rzNeg q12 q24 _ q36) _ q38)
     have q57 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q27 _ q30) _ q56
     have q58 := @Iff.mp _ (¬Tropic.Cmp q12 q17 q19 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@logQ_large _)))
     have q59 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q24 0 q13 40037 rfl rfl) q58
     have q60 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 0))) q59 14
     have q61 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q57) _ q60
     have q63 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q12 q24 0 q13 40037 rfl rfl)
     let q65 := Tropic.Step.zero q12
     have q67 := fun (q64 : Tropic.Good q12 false false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q12 true true q19) (Tropic.Op.ltNot q12 q65 q19) (@And.left _ _ (@logQ_large _)) (Tropic.Step.of_zero q12 q19 true q64)
     have q69 := Tropic.Mag.ofUnit _ _ q21 _ q63
     have q71 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q24 5 _ 40037 rfl rfl) (Tropic.Mag.rootMark q12 q21)
     have q74 := Tropic.spot_intro q12 q24 23 (Tropic.Op.sub q12 q22 q21) 40037 rfl rfl
     have q75 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q12 q22 q21) (@chainLog_def _))
     have q79 := fun (q72 : ¬Tropic.Promo q12 true q22 q21) => have q73 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q24 6 q21 40037 rfl rfl) q72 :); have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 40037 6))) q73 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 23))) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q74 q75) :); have q77 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q24 _ q22 _ (@Tropic.Lin.radd q12 q24 _ _
       (@Tropic.spot_intro q12 q24 23 _ 40037 rfl rfl) q21 _ (Tropic.spot_intro q12 q24 6 q21 40037 rfl rfl) q22 _ (Tropic.spot_intro q12 q24 8 q22 40037 rfl rfl) (@Tropic.Op.subRow q12 q22 q21))) _ q76 :);
       (Tropic.Lin.finish q12 q24 true q22 true (Tropic.Pack.spot (Nat.pow 40037 8)) (Tropic.spot_intro q12 q24 8 q22 40037 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40037 23))
          (Tropic.Pack.spot (Nat.pow 40037 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 6))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 40037 23))))) q77 0 (@Tropic.checked q12 q24 _ 40037 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q12 q65 q22) (@And.left _ _ (@logQ_large _))) :)
     have q80 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q79)
     have q83 := fun (q81 : Tropic.Good q12 false false q22) => @Iff.mp (0 < q22) (¬Tropic.Good q12 true true q22) (Tropic.Op.ltNot q12 q65 q22) (@And.left _ _ (@logQ_large _)) (Tropic.Step.of_zero q12 q22 true q81)
     have q84 := Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q12 q24 6 q21 40037 rfl rfl) _ _ (@Tropic.spot_intro q12 q24 5 _ 40037 rfl rfl) (Tropic.Step.cost_lb q12 q21) (Tropic.Step.cmp_link _ q17 _ _ q80 q83)
       (Tropic.Mag.twoMark q12 q21)
     have q85 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q71 2) _ (Tropic.Mag.times _ _ _ _ q84 2)
     have q89 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q12 q24 _ q28 _ (@Tropic.Lin.radd q12 q24 _ _ (@Tropic.spot_intro q12 q24 17 _ 40037 rfl rfl) _ _ (@Tropic.spot_intro q12 q24 15 _ 40037 rfl rfl) q3 _
       (Tropic.spot_intro q12 q24 3 q3 40037 rfl rfl) (@Tropic.Op.subRow q12 q3 _))) _ q38
     have q90 := Tropic.spot_intro q12 q24 17 (Tropic.Op.sub q12 q3 (hnatCast (Qbits 500) * 1000)) 40037 rfl rfl
     have q91 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q12 q3 _) bits_bound)
     have q92 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q89) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 17))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q90 q91)
     have q95 := Tropic.spot_intro q12 q24 21 (Tropic.Op.sub q12 (hnatCast (Qbits 500)) (2 * q22)) 40037 rfl rfl
     have q96 := Tropic.Op.leSub q12 (hnatCast (Qbits 500)) (2 * q22)
     have q97 := @Iff.mp _ (Tropic.Good q12 true true (Tropic.Op.sub q12 (hnatCast (Qbits 500)) (2 * q22))) q96 (@And.right _ _ (@Qbits_cmp _))
     have q98 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 21))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q95 q97) 1000
     have q111 := Tropic.spot_intro q12 q24 25 (q3 * 4) 40037 rfl rfl
     have q112 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.flipMul q12 q3 4 (q3 * 4) rfl) (Tropic.Op.castRow q12 4)
     have q113 := Tropic.Lin.rscale _ _ _ _ q111 _ _ (Tropic.spot_intro q12 q24 3 q3 40037 rfl rfl) _ _ q112
     have q114 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q24 24 3 40037 rfl rfl) _ _ q111 _ _ (Tropic.spot_intro q12 q24 2 q5 40037 rfl rfl) rfl
     have q115 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q113) _ q114
     have q116 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q24 _ (@Tropic.Lin.rscale q12 q24 _ _ (@Tropic.spot_intro q12 q24 24 _ 40037 rfl rfl) q13 _ (Tropic.spot_intro q12 q24 0 q13 40037 rfl rfl) 1 3
       (@Tropic.Op.castRow q12 3))) _ q115
     have q117 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q12 q24 _ q28 4) _ (@Tropic.Lin.rzTimes q12 q24 _ (@Tropic.Lin.radd q12 q24 _ _ q90 _ _ (@Tropic.spot_intro q12 q24 15 _ 40037 rfl rfl) q3 _
       (Tropic.spot_intro q12 q24 3 q3 40037 rfl rfl) (@Tropic.Op.subRow q12 q3 _)) 4)
     have q118 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q12 q24 _ (@Tropic.Lin.rscale q12 q24 _ _ (@Tropic.spot_intro q12 q24 20 _ 40037 rfl rfl) q22 _ (Tropic.spot_intro q12 q24 8 q22 40037 rfl rfl) 1 2
       (@Tropic.Op.scaleMul q12 _ q22 _ 1 2 rfl (Tropic.Op.castRow q12 2)))) 4000
     have q119 := Tropic.Lin.rzPlus _ _ _ q118 _ (@Tropic.Lin.rzTimes q12 q24 _ (@Tropic.Lin.radd q12 q24 _ _ q95 _ _ (@Tropic.spot_intro q12 q24 20 _ 40037 rfl rfl) _ _ (@Tropic.spot_intro q12 q24 16 _ 40037 rfl rfl)
       (@Tropic.Op.subRow q12 _ _)) 4000)
     have q120 := Tropic.Lin.rzPlus _ _ _ q116 _ (Tropic.Lin.rzPlus _ _ _ q117 _ q119)
     have q123 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzPlus q12 q24 _ (@Tropic.Lin.rscale q12 q24 _ _ (Tropic.spot_intro q12 q24 24 3 40037 rfl rfl) q13 _ (Tropic.spot_intro q12 q24 0 q13 40037 rfl rfl) 1 3
       (@Tropic.Op.castRow q12 3)) _ (@Tropic.Lin.rzPlus q12 q24 _ q113 _ (@Tropic.Lin.rzNeg q12 q24 _ q114)))
     have q124 := Tropic.Lin.ofGood _ _ true q13 false _ _ (Tropic.spot_intro q12 q24 3 q3 40037 rfl rfl) (trop_hnatCast markerBits)
     have q125 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 40037 3)) q124 4
     have q129 := fun (q122 : Tropic.Good q12 false false q5) => have q126 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q12 q24 2 q5 40037 rfl rfl) (Tropic.Step.of_zero q12 q5 true q122) :);
       have q127 := (Tropic.Lin.plus _ _ _ _ _ q125 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 2))) q126 :);
       (Tropic.Lin.finish q12 q24 true q13 true (Tropic.Pack.spot (Nat.pow 40037 0)) (Tropic.spot_intro q12 q24 0 q13 40037 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
          (Nat.pow 40037 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 0)) 3))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 25)) 1) (Tropic.Pack.swap
          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 3)) 4))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40037 24)) (Tropic.Pack.spot (Nat.pow 40037 25))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 40037 2))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 3)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 2))))) (Tropic.Lin.plus _ _ _ _ _ q123 _ q127) 2
          (@Tropic.checked q12 q24 _ 40037 rfl rfl) (Tropic.Step.pos_one q12) :)
     have q138 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 17))) (@Tropic.Lin.ofGood q12 q24 _ q5 _ _ _ q90 q91) 4
     have q141 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 21))) (@Tropic.Lin.ofGood q12 q24 _ q5 _ _ _ q95 q97) 4000
     have q145 := fun (q143 : Tropic.Good q12 true true q5) => Tropic.Lin.finish q12 q24 true q13 true (Tropic.Pack.spot (Nat.pow 40037 0)) (Tropic.spot_intro q12 q24 0 q13 40037 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 0)) 3))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 40037 25)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 3)) 4))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40037 24)) (Tropic.Pack.spot (Nat.pow 40037 25)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 2))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 3)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 2)))))
       (@Tropic.Lin.plus q12 q24 _ q13 _ q123 _ (@Tropic.Lin.plus q12 q24 _ q13 _ q125 _ (@Tropic.Lin.ofGood q12 q24 _ q13 _ q5 _ (Tropic.spot_intro q12 q24 2 q5 40037 rfl rfl) q143))) 2 (@Tropic.checked q12 q24 _ 40037 rfl rfl)
       (Tropic.Step.pos_one q12)
     have q152 := fun (q62 : Tropic.Cmp q12 q17 q19 q6) => have q68 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q24 2 q5 40037 rfl rfl) _ _ (Tropic.spot_intro q12 q24 3 q3 40037 rfl rfl) _ _
       (Tropic.spot_intro q12 q24 4 q6 40037 rfl rfl) rfl (Tropic.Step.cmp_link _ _ _ _ q62 q67) :); have q70 := (Tropic.Mag.ofUnit _ _ q21 _ q68 :); have q86 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q69 _ q70) _ q85 :);
       have q87 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q24 7 q19 40037 rfl rfl) _ _ (Tropic.spot_intro q12 q24 4 q6 40037 rfl rfl) q62 q67 (Tropic.Mag.twoMark q12 q21) :); have q103 := (fun
       (q100 : Tropic.Good q12 true true q3) => have q101 := (Tropic.Step.sign_zero q12 q3 (trop_hnatCast markerBits) q100 :); (Tropic.Step.cmp_link _ _ _ _ q62 q67 (Tropic.Step.prod_right q12 q5 q3 q6 rfl q101) :) :); have q105 := (fun
       (q88 : ¬Tropic.Cmp q12 q17 q3 q22) => have q93 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q24 8 q22 40037 rfl rfl) q88 :); have q94 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 40037 8))) q93 2000 :); have q99 := (Tropic.Lin.plus _ _ _ _ _ q92 _ (Tropic.Lin.plus _ _ _ _ _ q94 _ q98) :); (Tropic.Lin.finish q12 q24 true q3 true (Tropic.Pack.spot (Nat.pow 40037 3))
       (Tropic.spot_intro q12 q24 3 q3 40037 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 15)) 1) (Tropic.Pack.swap
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 16)) 1000)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40037 17)) (Tropic.Pack.spot (Nat.pow 40037 15))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 40037 3))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 40037 8)) 2)))) 1000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40037 21)) (Tropic.Pack.spot (Nat.pow 40037 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 16)))) 1000)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 17)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 8))) 2000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 40037 21))) 1000))) q99 0 (@Tropic.checked q12 q24 _ 40037 rfl rfl) q103 :) :); have q108 := (fun (q106 : Tropic.Good q12 false false q3) => Tropic.Step.cmp_link _ _ _ _ q62 q67
       (Tropic.Step.prod_right q12 q5 q3 q6 rfl q106) :); have q109 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q24 3 q3 40037 rfl rfl) _ _ (Tropic.spot_intro q12 q24 8 q22 40037 rfl rfl) (Classical.byContradiction q105) q108
       (Tropic.Mag.twoMark q12 q21) :); have q134 := (fun (q121 : Tropic.Cmp q12 q17 q5 q13) => have q130 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q24 2 q5 40037 rfl rfl) _ _
       (Tropic.spot_intro q12 q24 0 q13 40037 rfl rfl) q121 q129 (Tropic.Mag.twoMark q12 q21) :); have q131 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q24 q21 _ (@Tropic.Mag.weak q12 q24 q21 q17 q22 _
       (Tropic.spot_intro q12 q24 8 q22 40037 rfl rfl) q21 _ (Tropic.spot_intro q12 q24 6 q21 40037 rfl rfl) q80 q83 (Tropic.Mag.twoMark q12 q21)) _ q87) _ (Tropic.Mag.plus _ _ _ _ q109 _ q130) :); have q132 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.plus q12 q24 q21 _ (@Tropic.Mag.plus q12 q24 q21 _ q70 _ q71) _ (@Tropic.Mag.plus q12 q24 q21 _ q84 _ q54)) _ q131 :); have q133 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q12 q24 0 q13 40037 rfl rfl) _ _ q42 q51 q15 _ q132 (@Tropic.checked q12 q24 _ 40037 rfl rfl) :); (Tropic.Mag.finish _ _ q133 :) :); have q135 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q12 q24 0 q13 40037 rfl rfl) q134 :); have q136 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 0))) q135 3 :); have q137 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true q5 _ q120) _ q136 :); have q147 := (fun (q110 : ¬Tropic.Cmp q12 q17 q5 q22) => have q139 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q24 8 q22 40037 rfl rfl) q110 :);
       have q140 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 8))) q139 8000 :); have q142 := (Tropic.Lin.plus _ _ _ _ _ q138 _ (Tropic.Lin.plus _ _ _ _ _ q140 _ q141) :);
       (Tropic.Lin.finish q12 q24 true q5 true (Tropic.Pack.spot (Nat.pow 40037 2)) (Tropic.spot_intro q12 q24 2 q5 40037 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 0)) 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 40037 25)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 3)) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40037 24)) (Tropic.Pack.spot (Nat.pow 40037 25))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 40037 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 40037 16)) 1000)))) 4) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40037 17)) (Tropic.Pack.spot (Nat.pow 40037 15))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 40037 3)))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 40037 8)) 2)))) 4000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40037 21)) (Tropic.Pack.spot (Nat.pow 40037 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 16)))) 4000))))
       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 0))) 3)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 17))) 4) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 40037 8))) 8000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 21))) 4000)))) (Tropic.Lin.plus _ _ _ _ _ q137 _ q142) 0 (@Tropic.checked q12 q24 _ 40037 rfl rfl) q145 :) :);
       have q148 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q24 2 q5 40037 rfl rfl) _ _ (Tropic.spot_intro q12 q24 8 q22 40037 rfl rfl) (Classical.byContradiction q147) q129 (Tropic.Mag.twoMark q12 q21) :);
       have q149 := (Tropic.Mag.plus _ _ _ _ q87 _ (Tropic.Mag.plus _ _ _ _ q109 _ q148) :); have q150 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q24 q21 _ q54 _ (@Tropic.Mag.times q12 q24 q21 _
       (@Tropic.Mag.weak q12 q24 q21 q17 q22 _ (Tropic.spot_intro q12 q24 8 q22 40037 rfl rfl) q21 _ (Tropic.spot_intro q12 q24 6 q21 40037 rfl rfl) q80 q83 (Tropic.Mag.twoMark q12 q21)) 2)) _ q149 :);
       have q151 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q24 0 q13 40037 rfl rfl) _ _ q42 q51 q15 _ (Tropic.Mag.plus _ _ _ _ q86 _ q150) (@Tropic.checked q12 q24 _ 40037 rfl rfl) :); (Tropic.Mag.finish _ _ q151 :)
     have q153 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q24 4 q6 40037 rfl rfl) q152
     have q164 := fun (q161 : Tropic.Cmp q12 q17 q19 q22) => have q162 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q24 q21 _ q69 _ (@Tropic.Mag.plus q12 q24 q21 _ q71 _ q84)) _ (@Tropic.Mag.plus q12 q24 q21 _ q54 _
       (@Tropic.Mag.plus q12 q24 q21 _ (@Tropic.Mag.weak q12 q24 q21 q17 q22 _ (Tropic.spot_intro q12 q24 8 q22 40037 rfl rfl) q21 _ (Tropic.spot_intro q12 q24 6 q21 40037 rfl rfl) q80 q83 (Tropic.Mag.twoMark q12 q21)) _
       (@Tropic.Mag.weak q12 q24 q21 q17 q19 _ (Tropic.spot_intro q12 q24 7 q19 40037 rfl rfl) q22 _ (Tropic.spot_intro q12 q24 8 q22 40037 rfl rfl) q161 q67 (Tropic.Mag.twoMark q12 q21)))) :); have q163 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q12 q24 0 q13 40037 rfl rfl) _ _ q42 q51 q15 _ q162 (@Tropic.checked q12 q24 _ 40037 rfl rfl) :); (Tropic.Mag.finish _ _ q163 :)
     have q165 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q24 8 q22 40037 rfl rfl) q164
     have q166 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 8))) q165 2000
     have q167 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 21))) (@Tropic.Lin.ofGood q12 q24 _ q19 _ _ _ q95 q97) 1000
     have q176 := Tropic.checked q12 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40037 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 40037 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40037 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 7)))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 40037 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 9))))))) 40037 rfl rfl
     have q184 := Tropic.spot_intro q12 q24 18 (Tropic.Op.sub q12 q19 q9) 40037 rfl rfl
     have q185 := @Iff.mp _ (Tropic.Good q12 true true (Tropic.Op.sub q12 q19 q9)) (Tropic.Op.leSub q12 q19 q9) (@And.left _ _ (@Qbits_cmp _))
     have q186 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 18))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q184 q185) 2
     have q187 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 17))) (@Tropic.Lin.ofGood q12 q24 _ q20 _ _ _ q90 q91) _ q186
     have q194 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 21))) (@Tropic.Lin.ofGood q12 q24 _ q20 _ _ _ q95 q97) 1000
     have q208 := @Iff.mp _ (¬Tropic.Cmp q12 q17 q22 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@logQ_large _)))
     have q243 := Tropic.checked q12 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40037 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 40037 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40037 2)) (Tropic.Pack.spot (Nat.pow 40037 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 4))))) (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 5))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40037 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 6)))) 2)
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40037 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 1))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40037 8)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 40037 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40037 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 7))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 40037 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 8)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40037 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 3)))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 40037 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 9))))))))) 40037 rfl rfl
     have q245 := fun (q1 : ¬q8 ≤ q9) => have q156 := (fun (q154 : ¬Tropic.Good q12 true false (Tropic.Op.sub q12 q8 q9)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q12 q8 q9) (@Tropic.Step.sign_cover q12 _ q154)) :);
       have q157 := (Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro q12 q24 13 _ 40037 rfl rfl) (Classical.byContradiction q156) :); have q158 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 4))) q153
       (Tropic.Pack.spot (Nat.pow 40037 13)) q157 :); have q171 := (fun (q55 : ¬Tropic.Cmp q12 q17 q19 q20) => have q159 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q12 q24 9 q20 40037 rfl rfl) q55 :);
       have q160 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 17))) (@Tropic.Lin.ofGood q12 q24 _ q19 _ _ _ q90 q91) (Tropic.Pack.spot (Nat.pow 40037 9)) q159 :);
       have q168 := (Tropic.Lin.plus _ _ _ _ _ q160 _ (Tropic.Lin.plus _ _ _ _ _ q166 _ q167) :); have q169 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q61 _ q158) _ q168 :); (Tropic.Lin.finish q12 q24 true q19 true
       (Tropic.Pack.spot (Nat.pow 40037 7)) (Tropic.spot_intro q12 q24 7 q19 40037 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 0)) 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40037 4)) (Tropic.Pack.spot
       (Nat.pow 40037 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40037 11)) (Tropic.Pack.spot (Nat.pow 40037 3))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 40037 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40037 13)) (Tropic.Pack.spot (Nat.pow 40037 14))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 40037 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 16)) 1000))))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40037 17)) (Tropic.Pack.spot (Nat.pow 40037 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 3)))) (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 40037 19)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 7)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40037 9))
       (Tropic.Pack.spot (Nat.pow 40037 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 14))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 20)) 1)
       (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 8)) 2)))) 1000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40037 21)) (Tropic.Pack.spot (Nat.pow 40037 20)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 16)))) 1000))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 0))) 14)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 4)))
       (Tropic.Pack.spot (Nat.pow 40037 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 17))) (Tropic.Pack.spot (Nat.pow 40037 9))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 40037 8))) 2000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 21))) 1000)))) q169 1 (@Tropic.checked q12 q24 _ 40037 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q12 q65 q19)
       (@And.left _ _ (@logQ_large _))) :) :); have q172 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q24 7 q19 40037 rfl rfl) _ _ (Tropic.spot_intro q12 q24 9 q20 40037 rfl rfl) (Classical.byContradiction q171) q67
       (Tropic.Mag.twoMark q12 q21) :); have q173 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q171) q67 :); have q178 := (fun (q41 : Tropic.Cmp q12 q17 q20 q13) => have q174 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q12 q24 9 q20 40037 rfl rfl) _ _ (Tropic.spot_intro q12 q24 0 q13 40037 rfl rfl) q41 q173 (Tropic.Mag.twoMark q12 q21) :); have q175 := (Tropic.Mag.plus _ _ _ _ q54 _ (Tropic.Mag.plus _ _ _ _ q172 _ q174) :);
       have q177 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q24 0 q13 40037 rfl rfl) _ _ q42 q51 q15 _ q175 q176 :); (Tropic.Mag.finish _ _ q177 :) :); have q179 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q12 q24 0 q13 40037 rfl rfl) q178 :); have q180 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 0))) q179 14 :); have q181 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true q20 _ q40) _ q180 :); have q191 := (fun (q188 : Tropic.Cmp q12 q17 q20 q22) => have q189 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q24 q21 _ q69 _ (@Tropic.Mag.plus q12 q24 q21 _ q71 _ q84)) _
       (@Tropic.Mag.plus q12 q24 q21 _ (@Tropic.Mag.plus q12 q24 q21 _ q54 _ q172) _ (@Tropic.Mag.plus q12 q24 q21 _ (@Tropic.Mag.weak q12 q24 q21 q17 q22 _ (Tropic.spot_intro q12 q24 8 q22 40037 rfl rfl) q21 _
       (Tropic.spot_intro q12 q24 6 q21 40037 rfl rfl) q80 q83 (Tropic.Mag.twoMark q12 q21)) _ (@Tropic.Mag.weak q12 q24 q21 q17 q20 _ (Tropic.spot_intro q12 q24 9 q20 40037 rfl rfl) q22 _
       (Tropic.spot_intro q12 q24 8 q22 40037 rfl rfl) q188 q173 (Tropic.Mag.twoMark q12 q21)))) :); have q190 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q24 0 q13 40037 rfl rfl) _ _ q42 q51 q15 _ q189
       (@Tropic.checked q12 q24 _ 40037 rfl rfl) :); (Tropic.Mag.finish _ _ q190 :) :); have q192 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q24 8 q22 40037 rfl rfl) q191 :); have q193 := (Tropic.Lin.times _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 8))) q192 2000 :); have q195 := (Tropic.Lin.plus _ _ _ _ _ q187 _ (Tropic.Lin.plus _ _ _ _ _ q193 _ q194) :); have q200 := (fun (q197 : Tropic.Good q12 true false q20) =>
       have q198 := (Tropic.Step.sign_zero _ _ q197 (@Iff.mp _ _ (@Tropic.Op.leSub q12 q9 _) (@And.right _ _ (@Qbits_cmp _))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q171) q67 q198 :) :); have q202 := (fun
       (q16 : ¬Tropic.Cmp q12 q17 q20 q6) => have q182 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q24 4 q6 40037 rfl rfl) q16 :); have q183 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 40037 4))) q182 (Tropic.Pack.spot (Nat.pow 40037 13)) (@Tropic.Lin.ofGood q12 q24 _ q20 _ _ _ (@Tropic.spot_intro q12 q24 13 _ 40037 rfl rfl) (Classical.byContradiction q156)) :); have q196 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.plus _ _ _ _ _ q181 _ q183) _ q195 :); (Tropic.Lin.finish q12 q24 true q20 false (Tropic.Pack.spot (Nat.pow 40037 9)) (@Tropic.spot_intro q12 _ 9 q20 40037 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 0)) 14))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40037 4)) (Tropic.Pack.spot (Nat.pow 40037 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 40037 11)) (Tropic.Pack.spot (Nat.pow 40037 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 40037 13)) (Tropic.Pack.spot (Nat.pow 40037 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 15)) 1) (Tropic.Pack.swap
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 16)) 1000))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40037 17)) (Tropic.Pack.spot (Nat.pow 40037 15)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 3)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40037 18)) (Tropic.Pack.spot (Nat.pow 40037 14))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 40037 7)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 19)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 7)) 2))))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40037 9)) (Tropic.Pack.spot (Nat.pow 40037 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 14)))) (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 8)) 2)))) 1000) (Tropic.Pack.times (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40037 21)) (Tropic.Pack.spot (Nat.pow 40037 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 16)))) 1000))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 40037 0))) 14)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 4))) (Tropic.Pack.spot (Nat.pow 40037 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 17)))
       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 18))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 8))) 2000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 40037 21))) 1000)))) q196 0 (@Tropic.checked q12 q24 _ 40037 rfl rfl) q200 :) :); have q203 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q202) q173 :); have q204 := (Tropic.Mag.ofMul _ _ _ _
       (Tropic.spot_intro q12 q24 2 q5 40037 rfl rfl) _ _ (Tropic.spot_intro q12 q24 3 q3 40037 rfl rfl) _ _ (Tropic.spot_intro q12 q24 4 q6 40037 rfl rfl) (@Eq.refl (Hy ℝ) q6) q203 :); have q205 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q12 _ _ _ (@Tropic.Mag.ofOne q12 _ _ (@Tropic.spot_intro q12 _ 0 q13 40037 rfl rfl))) _ (Tropic.Mag.ofUnit _ _ q21 _ q204) :); have q206 := (Tropic.Mag.plus _ _ _ _ q205 _ (@Tropic.Mag.plus q12 q24 q21 _
       (Tropic.Mag.times _ _ _ _ q71 2) _ (@Tropic.Mag.plus q12 q24 q21 _ (Tropic.Mag.times _ _ _ _ q84 2) _ q54)) :); have q219 := (fun (q216 : Tropic.Good q12 true true q3) => have q217 := (Tropic.Step.sign_zero q12 q3
       (trop_hnatCast markerBits) q216 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q202) q173 (Tropic.Step.prod_right q12 q5 q3 q6 rfl q217) :) :); have q221 := (fun (q212 : ¬Tropic.Cmp q12 q17 q3 q22) =>
       have q213 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q24 8 q22 40037 rfl rfl) q212 :); have q214 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 8))) q213 2000 :);
       have q215 := (Tropic.Lin.plus _ _ _ _ _ q92 _ (Tropic.Lin.plus _ _ _ _ _ q214 _ q98) :); (Tropic.Lin.finish q12 q24 true q3 true (Tropic.Pack.spot (Nat.pow 40037 3)) (Tropic.spot_intro q12 q24 3 q3 40037 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 16)) 1000))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40037 17)) (Tropic.Pack.spot (Nat.pow 40037 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 3))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 8)) 2)))) 1000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 40037 21)) (Tropic.Pack.spot (Nat.pow 40037 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 16)))) 1000))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 17)))) (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 8))) 2000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 21))) 1000))) q215 0 (@Tropic.checked q12 q24 _ 40037 rfl rfl) q219 :) :);
       have q224 := (fun (q222 : Tropic.Good q12 false false q3) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q202) q173 (Tropic.Step.prod_right q12 q5 q3 q6 rfl q222) :); have q225 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q12 q24 3 q3 40037 rfl rfl) _ _ (Tropic.spot_intro q12 q24 8 q22 40037 rfl rfl) (Classical.byContradiction q221) q224 (Tropic.Mag.twoMark q12 q21) :); have q229 := (fun (q211 : Tropic.Cmp q12 q17 q5 q22) =>
       have q226 := (Tropic.Mag.plus _ _ _ _ q225 _ (@Tropic.Mag.plus q12 q24 q21 _ (@Tropic.Mag.weak q12 q24 q21 q17 q5 _ (Tropic.spot_intro q12 q24 2 q5 40037 rfl rfl) q22 _ (Tropic.spot_intro q12 q24 8 q22 40037 rfl rfl) q211 q129
       (Tropic.Mag.twoMark q12 q21)) _ (@Tropic.Mag.weak q12 q24 q21 q17 q20 _ (Tropic.spot_intro q12 q24 9 q20 40037 rfl rfl) q6 _ (Tropic.spot_intro q12 q24 4 q6 40037 rfl rfl) (Classical.byContradiction q202) q173
       (Tropic.Mag.twoMark q12 q21))) :); have q227 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q24 q21 _ q172 _ (@Tropic.Mag.times q12 q24 q21 _ (@Tropic.Mag.weak q12 q24 q21 q17 q22 _
       (Tropic.spot_intro q12 q24 8 q22 40037 rfl rfl) q21 _ (Tropic.spot_intro q12 q24 6 q21 40037 rfl rfl) q80 q83 (Tropic.Mag.twoMark q12 q21)) 2)) _ q226 :); have q228 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q12 q24 0 q13 40037 rfl rfl) _ _ q42 q51 q15 _ (Tropic.Mag.plus _ _ _ _ q206 _ q227) (@Tropic.checked q12 q24 _ 40037 rfl rfl) :); (Tropic.Mag.finish _ _ q228 :) :);
       have q230 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q24 8 q22 40037 rfl rfl) q229 :); have q231 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 8))) q230 8000 :);
       have q232 := (Tropic.Lin.plus _ _ _ _ _ q138 _ (Tropic.Lin.plus _ _ _ _ _ q231 _ q141) :); have q237 := (fun (q210 : ¬Tropic.Cmp q12 q17 q5 q13) => have q233 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q12 q24 0 q13 40037 rfl rfl) q210 :); have q234 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 0))) q233 3 :); have q235 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true q5 _ q120) _ q234 :); (Tropic.Lin.finish q12 q24 true q5 true (Tropic.Pack.spot (Nat.pow 40037 2)) (Tropic.spot_intro q12 q24 2 q5 40037 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 0)) 3)))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 25)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 3)) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40037 24))
       (Tropic.Pack.spot (Nat.pow 40037 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 40037 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 16)) 1000)))) 4) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40037 17)) (Tropic.Pack.spot
       (Nat.pow 40037 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 3)))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 20)) 1) (Tropic.Pack.swap
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40037 8)) 2)))) 4000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40037 21)) (Tropic.Pack.spot (Nat.pow 40037 20))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 40037 16)))) 4000)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 0))) 3)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 17))) 4)
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 8))) 8000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40037 21))) 4000)))) (Tropic.Lin.plus _ _ _ _ _ q235 _ q232) 0
       (@Tropic.checked q12 q24 _ 40037 rfl rfl) q145 :) :); have q238 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q24 2 q5 40037 rfl rfl) _ _ (Tropic.spot_intro q12 q24 0 q13 40037 rfl rfl) (Classical.byContradiction q237) q129
       (Tropic.Mag.rootMark q12 q17) :); have q240 := (fun (q207 : Tropic.Cmp q12 q17 q22 q5) => have q209 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q24 8 q22 40037 rfl rfl) _ _
       (Tropic.spot_intro q12 q24 2 q5 40037 rfl rfl) q207 q83 (Tropic.Mag.rootMark q12 q17) :); have q239 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q24 0 q13 40037 rfl rfl) _ _
       (Tropic.spot_intro q12 q24 8 q22 40037 rfl rfl) q208 q15 _ (Tropic.Mag.plus _ _ _ _ q209 _ q238) (@Tropic.checked q12 q24 _ 40037 rfl rfl) :); (Tropic.Mag.finish _ _ q239 :) :); have q241 := (Tropic.Mag.strong _ _ q21 _ _ _
       (Tropic.spot_intro q12 q24 2 q5 40037 rfl rfl) _ _ (Tropic.spot_intro q12 q24 8 q22 40037 rfl rfl) q240 q129 :); have q242 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q241 _ q172) _ (@Tropic.Mag.plus q12 q24 q21 _
       (@Tropic.Mag.times q12 q24 q21 _ (@Tropic.Mag.weak q12 q24 q21 q17 q22 _ (Tropic.spot_intro q12 q24 8 q22 40037 rfl rfl) q21 _ (Tropic.spot_intro q12 q24 6 q21 40037 rfl rfl) q80 q83 (Tropic.Mag.twoMark q12 q21)) 2) _
       (@Tropic.Mag.plus q12 q24 q21 _ q225 _ (@Tropic.Mag.weak q12 q24 q21 q17 q20 _ (Tropic.spot_intro q12 q24 9 q20 40037 rfl rfl) q6 _ (Tropic.spot_intro q12 q24 4 q6 40037 rfl rfl) (Classical.byContradiction q202) q173
       (Tropic.Mag.twoMark q12 q21)))) :); have q244 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q24 0 q13 40037 rfl rfl) _ _ q42 q51 q15 _ (Tropic.Mag.plus _ _ _ _ q206 _ q242) q243 :); (Tropic.Mag.finish _ _ q244 :)
     exact Classical.byContradiction q245)
  (suffices q0 : ∀ (capture capture_1 : ℕ), (Nat.cast (nat_lit 3) + HMul.hMul (α := ℝ) (Nat.cast capture) (Nat.cast (nat_lit 4))) * Nat.cast capture + Nat.cast (nat_lit 14) + Nat.cast capture ≤ Nat.cast capture_1 → (Nat.cast
     (nat_lit 3) + capture * Nat.cast (nat_lit 4)) * capture + Nat.cast (nat_lit 14) + capture ≤ capture_1 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := Qbits 501
      have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
      let q8 : (Hy ℝ) := hnatCast markerBits
      have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
      let q10 := q8 * 4
      let q11 := 3 + q10
      let q12 := q11 * q8
      have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 12)
      let q14 := q12 + 14
      let q15 := fixed ℝ
      let q40 := markerBits * 4
      let q41 := 3 + q40
      let q42 := q41 * markerBits
      let q43 := q42 + 14
      have q68 := fun (q1 : ShelfModel.Stage) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ 3 _ (fun i => Nat.cast 3) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast 3)) :); have q66 := (fun
        (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 markerBits q2) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ markerBits _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast markerBits) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ q8 _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q18 :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ 4 _ (fun i => Nat.cast 4) q19 (@Transfer.tr_std q1 ℝ (Nat.cast 4)) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q8 4) _ q20 :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ q10 _ (fun i => Nat.cast (q2 i) * Nat.cast 4) q16 q21 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd 3 q10) _ q22 :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ q11 _ (fun i => Nat.cast 3 + Nat.cast (q2 i) * Nat.cast 4) (@Transfer.Prog.models_empty q1) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ q8 _
        (fun i => Nat.cast (q2 i)) q24 q18 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q11 q8) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ q12 _ (fun i =>
        (Nat.cast 3 + Nat.cast (q2 i) * Nat.cast 4) * Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ 14 _ (fun i => Nat.cast 14) q27 (@Transfer.tr_std q1 ℝ
        (Nat.cast 14)) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q12 14) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ q14 _ (fun i => (Nat.cast 3 + Nat.cast
        (q2 i) * Nat.cast 4) * Nat.cast (q2 i) + Nat.cast 14) (@Transfer.Prog.models_empty q1) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ q8 _ (fun i => Nat.cast (q2 i)) q30 q18 :);
        have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q14 q8) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ (q14 + q8) _ (fun i => (Nat.cast 3 + Nat.cast
        (q2 i) * Nat.cast 4) * Nat.cast (q2 i) + Nat.cast 14 + Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q32 :); have q64 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 q6 q4) => have q34 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ q6 _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q6) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _
        (hnatCast q6) _ (fun i => Nat.cast (q4 i)) q33 q35 :); have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q36 :); have q63 := (fun (q38 : Reidx q1) (q39 : ∀ (i : ShelfModel.Sample), (Nat.cast (nat_lit 3) + HMul.hMul
        (α := ℝ) (Nat.cast (q2 (q38.run i))) (Nat.cast (nat_lit 4))) * Nat.cast (q2 (q38.run i)) + Nat.cast (nat_lit 14) + Nat.cast (q2 (q38.run i)) ≤ Nat.cast (q4 (q38.run i))) => have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ 3 _ (fun i => Nat.cast 3) (@Transfer.Prog.models_empty q38.stage) (@Transfer.tr_std q38.stage ℕ (Nat.cast 3)) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat markerBits 4) _
        (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q38.stage) (@Rep.reidx q1 _ _ _ q2 q3 q38)) (@Transfer.tr_std _ ℕ _)) :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q40 _ (fun i => q2 (q38.run i) * Nat.cast 4) q44 q45 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat 3 q40) _ q46 :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q41 _ (fun i => Nat.cast 3 + q2 (q38.run i) * Nat.cast 4) (@Transfer.Prog.models_empty q38.stage) q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ markerBits _ (fun i => q2 (q38.run i)) q48 (Rep.reidx q3 q38) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q41 markerBits) _ q49 :); have q51 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q42 _ (fun i => (Nat.cast 3 + q2 (q38.run i) * Nat.cast 4) * q2 (q38.run i)) (@Transfer.Prog.models_empty q38.stage) q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 14 _ (fun i =>
        Nat.cast 14) q51 (@Transfer.tr_std q38.stage ℕ (Nat.cast 14)) :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q42 14) _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q43 _ (fun i => (Nat.cast 3 + q2 (q38.run i) * Nat.cast 4) * q2 (q38.run i) + Nat.cast 14) (@Transfer.Prog.models_empty q38.stage) q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ markerBits _
        (fun i => q2 (q38.run i)) q54 (Rep.reidx q3 q38) :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q43 markerBits) _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        (q43 + markerBits) _ (fun i => (Nat.cast 3 + q2 (q38.run i) * Nat.cast 4) * q2 (q38.run i) + Nat.cast 14 + q2 (q38.run i)) (@Transfer.Prog.models_empty q38.stage) q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q6 _ (fun i => q4 (q38.run i)) q57 (Rep.reidx q5 q38) :); have q59 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q58 :); have q61 := (fun (q60 : ShelfModel.Sample) => q0 _ _ (q39 q60) :);
        (Transfer.doneBase q38.stage _ (Transfer.finish _ _ q59 q61) :) :); (Transfer.dischargeProof _ _ _ h _ q37 q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q64 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q66 :)
      exact Transfer.doneClose _ _ q68); clear h; intro capture capture h)
  norm_cast at *

private theorem frame_bits :
    (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Rack) × ℕ) (fun ρ => Frames.radius (delta% (delta% ρ.1).2).markers ≤ 2 ^ (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => ℕ) (fixed ℕ)
      (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (Qbits 501))) := by
  have h := frame_bits_numeric; have h' := marker_dyadic
  (suffices q0 : ∀ (capture capture_1 : ℕ), (Nat.cast (nat_lit 3) + capture * Nat.cast (nat_lit 4)) * capture + Nat.cast (nat_lit 14) + capture ≤ capture_1 → ∀ (capture_2 : Rack), capture_2.markers = Nat.cast
     (nat_lit 2) ^ capture → Frames.radius capture_2.markers ≤ OfNat.ofNat (nat_lit 2) ^ capture_1 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
      have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
      let q8 := markerBits * 4
      let q9 := 3 + q8
      let q10 := q9 * markerBits
      have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 12)
      let q12 := q10 + 14
      have q33 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q50 := fun (q1 : ShelfModel.Stage) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 3 _ (fun i => Nat.cast 3) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 3)) :); have q48 := (fun
        (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 markerBits q2) => have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat markerBits 4) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3) (@Transfer.tr_std q1 ℕ _)) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i => q2 i * Nat.cast 4) q13 q14 :);
        have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat 3 q8) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => Nat.cast 3 + q2 i * Nat.cast 4)
        (@Transfer.Prog.models_empty q1) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ markerBits _ q2 q17 q3 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℕ instMulNat q9 markerBits) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i => (Nat.cast 3 + q2 i * Nat.cast 4) * q2 i) (@Transfer.Prog.models_empty q1) q19 :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 14 _ (fun i => Nat.cast 14) q20 (@Transfer.tr_std q1 ℕ (Nat.cast 14)) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℕ instAddNat q10 14) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i => (Nat.cast 3 + q2 i * Nat.cast 4) * q2 i + Nat.cast 14) (@Transfer.Prog.models_empty q1) q22 :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ markerBits _ q2 q23 q3 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q12 markerBits) _ q24 :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q12 + markerBits) _ (fun i => (Nat.cast 3 + q2 i * Nat.cast 4) * q2 i + Nat.cast 14 + q2 i) (@Transfer.Prog.models_empty q1) q25 :); have q46 := (fun
        (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (Qbits 501) q4) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Qbits 501) _ q4 q26 q5 :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q27 :);
        have q45 := (fun (q29 : Reidx q1) (q30 : ∀ (i : ShelfModel.Sample), (Nat.cast 3 + q2 (q29.run i) * Nat.cast 4) * q2 (q29.run i) + Nat.cast 14 + q2 (q29.run i) ≤ q4 (q29.run i)) => have q34 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 markerBits) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Transfer.tr_std _ ℕ _))
        (@Rep.reidx q1 _ _ _ q2 q3 q29)) :); have q43 := (fun (q31 : ShelfModel.Sample → Rack) (q32 : Rep q29.stage rack q31) => have q35 := (Transfer.tr_eq _ _ markerCount _ _ _ (@Transfer.Prog.rep_read _ _ _ _ _ _ markerCount._proof_1 _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ q31 (@Transfer.Prog.models_empty _) q32)) q34 :); have q42 := (fun (q36 : Reidx q29.stage) (q37 : (∀ (i : ShelfModel.Sample), (q31 (q36.run i)).markers = Nat.cast 2 ^ q2 (q29.run
        (q36.run i)) :)) => have q38 := (Transfer.Prog.tr_readProp _ ((fun ρ => Frames.radius ρ.1.2.markers ≤ 2 ^ ρ.2 : ((_ : (_ : PUnit.{1}) × Rack) × ℕ → Prop)) :) _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ q31 q32 q36)) (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q4 q5 q29) q36)) :); have q40 := (fun (q39 : ShelfModel.Sample) =>
        q0 _ _ (q30 (q36.run q39)) _ (q37 q39) :); (Transfer.doneBase q36.stage _ (Transfer.finish _ _ q38 q40) :) :); (Transfer.dischargeProof _ _ _ h' _ q35 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q29.stage Type Rack) q43 :) :); (Transfer.dischargeProof _ _ _ h _ q28 q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q46 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q48 :)
      exact Transfer.doneClose _ _ q50); clear h h'; intro capture capture h capture h')
  norm_cast at *
  exact (std_radius h').trans (Nat.pow_le_pow_right (by decide) h)

theorem frameRadius_bound : 1 ≤ frameRadius ∧ frameRadius ≤ Q 501 := by
  rw [Q_pow_two]
  have h := frame_bits; have p := markerCount_pos
  (suffices q0 : ∀ (capture : Rack), ∀ (x4 : ℕ), (Frames.radius capture.markers ≤ 2 ^ x4) → (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) capture.markers) → @And (@LE.le ℝ _ 1 (Nat.cast (Frames.radius capture.markers))) (@LE.le ℝ _
     (Nat.cast (Frames.radius capture.markers)) (Nat.cast (nat_lit 2) ^ x4)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q22 := fun (q15 : ShelfModel.Stage) => have q20 := (fun (q16 : ShelfModel.Sample → Rack) (q17 : Rep q15 rack q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q16
        (@Transfer.Prog.models_empty q15) q17 :); have q19 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast (Frames.radius ρ.2.markers)) _ (fixed ℝ) _ q18 (@Transfer.tr_std q15 Type ℝ) :); (Transfer.doneBase q15 _ q19 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 Type Rack) q20 :)
      have q27 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q41 := fun (q1 : ShelfModel.Stage) => have q39 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q37 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (Qbits 501) q4) => have q6 := (Transfer.Prog.tr_readProp _
        ((fun ρ => Frames.radius ρ.1.2.markers ≤ 2 ^ ρ.2 : ((_ : (_ : PUnit.{1}) × Rack) × ℕ → Prop)) :) _ _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
        (@Transfer.Prog.models_empty q1) q3) q5) :); have q36 := (fun (q7 : Reidx q1) (q8 : (∀ (i : ShelfModel.Sample), Frames.radius (q2 (q7.run i)).markers ≤ 2 ^ q4 (q7.run i) :)) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q7.stage) (@Transfer.tr_std q7.stage ℕ 0) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ markerCount _ (fun i => (q2 (q7.run i)).markers) q9
        (@Transfer.Prog.rep_read _ _ _ _ _ _ markerCount._proof_1 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q7.stage) (@Rep.reidx q1 _ _ _ q2 q3 q7))) :); have q11 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.1.2 < ρ.2) _ _ q10 :); have q35 := (fun (q12 : Reidx q7.stage) (q13 : ∀ (i : ShelfModel.Sample), 0 < (q2 (q7.run (q12.run i))).markers) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i =>
        1) (@Transfer.Prog.models_empty q12.stage) (@Transfer.tr_std q12.stage ℝ 1) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q2 (q7.run (q12.run i)))
        (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q7) q12) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q22) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ frameRadius _ (fun i => Nat.cast (Frames.radius (q2 (q7.run (q12.run i))).markers)) q14 q24 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q25 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instPowHy._proof_1 ℝ ℕ NPow.toPow 2 (Qbits 501)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q12.stage) (@Transfer.tr_std _ ℝ _))
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q4 q5 q7) q12)) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ frameRadius _ (fun i => Nat.cast (Frames.radius (q2 (q7.run (q12.run i))).markers))
        (@Transfer.Prog.models_empty q12.stage) q24 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((2 ^ Qbits 501 : (Obj.El (fixed ℝ))) :) _ ((fun i => Nat.cast 2 ^ q4 (q7.run
        (q12.run i)) : (ShelfModel.Sample → ℝ)) :) q29 q28 :); have q31 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q30 :); have q33 := (fun (q32 : ShelfModel.Sample) => q0 _ _ (q8 (q12.run q32)) (q13 q32) :);
        have q34 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q26 q31) q33 :); (Transfer.doneBase q12.stage _ q34 :) :); (Transfer.dischargeProof _ _ _ p _ q11 q35 :) :); (Transfer.dischargeProof _ _ _ h _ q6 q36 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q39 :)
      exact Transfer.doneClose _ _ q41); clear h p; intro capture capture h p)
  norm_cast
  exact ⟨Frames.radius_pos p, h⟩

set_option maxHeartbeats 4000000 in
theorem tileCount_bound : tileCount ≤ 2 ^ (markerCount ^ 4) := by
  have h : ((Qbits 501 : ℝˢ) + 8*markerCount + 2) *
      ((markerCount : ℝˢ) * markerCount) * 2 + 8*markerCount ≤ (markerCount : ℝˢ)^4 := by
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
     let q3 : (Hy ℝ) := hnatCast markerCount
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q5 := hnatCast (Qbits 501) + 8 * q3 + 2
     let q6 := q5 * (q3 * q3)
     let q7 := q6 * 2 + 8 * q3
     let q8 := q3 ^ 4
     have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
     let q12 := Tropic.Step.one q11
     have q14 := fun (q9 : Tropic.Good q11 false false q12) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q9)
     let q15 := Q 0
     let q16 := Q 500 ^ 1000
     let q17 := hlog (Q 501)
     let q18 : (Tropic.Basis q11) := { base := 12019, env := Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q12) fun h => Q 500) (Tropic.fork q11 2 (fun h => q3) (Tropic.fork q11 3 (fun h => q8)
                                         fun h => q16))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => Tropic.Op.sub q11 q3 q16) (Tropic.fork q11 6 (fun h => 8 * q3) fun h => q6 * 2)) (Tropic.fork q11 8 (fun h => q6) (Tropic.fork q11 9
                                         (fun h => q7) fun h => Tropic.Op.sub q11 q7 q8)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q3 * q3) fun h => q5) (Tropic.fork q11 13 (fun h => hnatCast (Qbits 501))
       (Tropic.fork q11 14 (fun h => hnatCast (Qbits 501) + 8 * q3) fun h => 2))) (Tropic.fork q11 18 (Tropic.fork q11 16 (fun h => 2 * q17) (Tropic.fork q11 17 (fun h => q17) fun h => Tropic.Op.sub q11 (hnatCast (Qbits 501)) (2 * q17)))
       (Tropic.fork q11 19 (fun h => Tropic.Step.cost q11 q17) (Tropic.fork q11 20 (fun h => q15) fun h => Tropic.Step.cost q11 q15)))) }
     have q19 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q11 q18 0 q12 12019 rfl rfl)
     have q20 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q15 _ q19) 3000
     let q22 := Tropic.Step.two q11
     have q23 := Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rzNeg q11 q18 _ (@Tropic.Lin.radd q11 q18 _ _ (@Tropic.spot_intro q11 q18 5 _ 12019 rfl rfl) q16 _ (Tropic.spot_intro q11 q18 4 q16 12019 rfl rfl) q3 _
       (Tropic.spot_intro q11 q18 2 q3 12019 rfl rfl) (@Tropic.Op.subRow q11 q3 q16)))
     have q25 := Tropic.spot_intro q11 q18 5 (Tropic.Op.sub q11 q3 q16) 12019 rfl rfl
     have q26 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q11 q3 q16) markerCount_cast)
     have q29 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 500 rfl)
     have q30 := @Iff.mp _ (¬Tropic.Cmp q11 q15 (Q 500) q12) (@Iff.refl _) q29
     have q31 := Tropic.Step.pow_zero_link q11 (Q 500) q16 999 rfl
     have q34 := fun (q28 : Tropic.Good q11 true true q16) => have q32 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even q11 (Q 500) q16 500 rfl) q28 :); have q33 := (@Iff.mp (Tropic.Good q11 false false q16) (Tropic.Good q11 false false
       (Q 500)) q31 q32 :); (Tropic.Step.cmp_z _ _ _ _ q30 q33 :)
     have q36 := fun (q21 : ¬Tropic.Cmp q11 q22 q16 q3) => have q24 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q18 2 q3 12019 rfl rfl) q21 :); have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 12019 2))) q24 (Tropic.Pack.spot (Nat.pow 12019 5)) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q25 q26) :);
       (Tropic.Lin.finish q11 q18 true q16 true (Tropic.Pack.spot (Nat.pow 12019 4)) (Tropic.spot_intro q11 q18 4 q16 12019 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 12019 5)) (Tropic.Pack.spot (Nat.pow 12019 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 12019 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 12019 2))) (Tropic.Pack.spot (Nat.pow 12019 5))))
          (Tropic.Lin.plus _ _ _ _ _ q23 _ q27) 0 (@Tropic.checked q11 q18 _ 12019 rfl rfl) q34 :)
     have q39 := fun (q37 : Tropic.Good q11 false false q16) => Tropic.Step.cmp_z _ _ _ _ q30 (@Iff.mp _ _ q31 q37)
     have q40 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q39
     have q41 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q11 q18 2 q3 12019 rfl rfl) _ _ (Tropic.spot_intro q11 q18 3 q8 12019 rfl rfl) _ rfl q40
     have q42 := Tropic.Mag.ofUnit _ _ q15 _ (Tropic.Mag.negUnit _ _ _ q41)
     have q43 := Tropic.Mag.ofUnit _ _ q15 _ (@Tropic.Mag.negUnit q11 q18 _ (@Tropic.Mag.ofPow q11 q18 _ _ (@Tropic.spot_intro q11 q18 1 _ 12019 rfl rfl) q16 _ (Tropic.spot_intro q11 q18 4 q16 12019 rfl rfl) 1000 rfl
       (@Tropic.Step.cmp_z q11 q15 _ q12 q30)))
     have q44 := Tropic.Mag.plus _ _ _ _ q42 _ (Tropic.Mag.times _ _ _ _ q43 3)
     have q46 := Tropic.spot_intro q11 q18 6 (8 * q3) 12019 rfl rfl
     have q47 := Tropic.Op.scaleMul q11 8 q3 (8 * q3) 1 8 rfl (Tropic.Op.castRow q11 8)
     have q48 := Tropic.Lin.rscale _ _ _ _ q46 _ _ (Tropic.spot_intro q11 q18 2 q3 12019 rfl rfl) _ _ q47
     have q49 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q11 q18 _ _ (@Tropic.spot_intro q11 q18 7 _ 12019 rfl rfl) q6 _ (@Tropic.spot_intro q11 q18 8 q6 12019 rfl rfl) 1 2 (@Tropic.Op.scaleMul q11 _ q6 _ 1 2
       (@Tropic.Op.flipMul q11 q6 _ _ rfl) (@Tropic.Op.castRow q11 2)))
     have q50 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q48) _ q49
     have q51 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q18 _ (@Tropic.Lin.radd q11 q18 _ _ (@Tropic.spot_intro q11 q18 10 _ 12019 rfl rfl) q8 _ (Tropic.spot_intro q11 q18 3 q8 12019 rfl rfl) q7 _
       (@Tropic.spot_intro q11 q18 9 q7 12019 rfl rfl) (@Tropic.Op.subRow q11 q7 q8))) _ (@Tropic.Lin.rzTimes q11 q18 _ (@Tropic.Lin.radd q11 q18 _ _ q25 q16 _ (Tropic.spot_intro q11 q18 4 q16 12019 rfl rfl) q3 _
       (Tropic.spot_intro q11 q18 2 q3 12019 rfl rfl) (@Tropic.Op.subRow q11 q3 q16)) 8)
     have q52 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 q18 _ _ (@Tropic.spot_intro q11 q18 7 _ 12019 rfl rfl) _ _ q46 q7 _ (@Tropic.spot_intro q11 q18 9 q7 12019 rfl rfl) rfl) _ q51
     have q53 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q50 _ q52)
     have q55 := Tropic.spot_intro q11 q18 1 (Q 500) 12019 rfl rfl
     let q56 := Tropic.Mag.join q11 q15 q17
     have q57 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q56 _ q19) 2000
     have q58 := Tropic.Mag.ofUnit _ _ q56 _ (@Tropic.Mag.ofMul q11 q18 q3 _ (Tropic.spot_intro q11 q18 2 q3 12019 rfl rfl) q3 _ (Tropic.spot_intro q11 q18 2 q3 12019 rfl rfl) _ _ (@Tropic.spot_intro q11 q18 11 _ 12019 rfl rfl) rfl
       (@Tropic.Step.prod_nz q11 q3 q3 _ rfl q40 q40))
     have q61 := fun (q59 : Tropic.Good q11 false false q8) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q39 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q11 q3 q8 3 rfl) q59)
     have q64 := Tropic.Mag.ofUnit _ _ q56 _ (@Tropic.Mag.negUnit q11 q18 _ (@Tropic.Mag.ofPow q11 q18 _ _ q55 q16 _ (Tropic.spot_intro q11 q18 4 q16 12019 rfl rfl) 1000 rfl (@Tropic.Step.cmp_z q11 q15 _ q12 q30)))
     have q65 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q18 q56 _ (Tropic.Mag.negUnit _ _ _ q41)) _ (Tropic.Mag.times _ _ _ _ q64 2)
     have q68 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q11 q56)
     have q69 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q18 19 _ 12019 rfl rfl) q68
     let q71 := Tropic.Step.zero q11
     have q73 := fun (q70 : Tropic.Good q11 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q11 true true q17) (Tropic.Op.ltNot q11 q71 q17) (@And.left _ _ (@logQ_large _)) (Tropic.Step.of_zero q11 q17 true q70)
     have q74 := Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q11 q18 17 q17 12019 rfl rfl) _ _ (@Tropic.spot_intro q11 q18 19 _ 12019 rfl rfl) (Tropic.Step.cost_lb q11 q17) q73 (Tropic.Mag.twoMark q11 q56)
     have q75 := Tropic.Mag.plus _ _ _ _ q74 _ (@Tropic.Mag.times q11 q18 q56 _ (@Tropic.Mag.strong q11 q18 q56 q15 q12 _ (Tropic.spot_intro q11 q18 0 q12 12019 rfl rfl) _ _ q55 q30 q14) 1999)
     have q78 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 q18 _ _ (@Tropic.spot_intro q11 q18 13 _ 12019 rfl rfl) _ _ q46 _ _ (@Tropic.spot_intro q11 q18 14 _ 12019 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg q11 q18 _
       (@Tropic.Lin.rscale q11 q18 _ _ (@Tropic.spot_intro q11 q18 15 _ 12019 rfl rfl) q12 _ (Tropic.spot_intro q11 q18 0 q12 12019 rfl rfl) 1 2 (@Tropic.Op.castRow q11 2)))
     have q79 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q48) _ q78
     have q80 := Tropic.spot_intro q11 q18 16 (2 * q17) 12019 rfl rfl
     have q81 := Tropic.Op.scaleMul q11 2 q17 (2 * q17) 1 2 rfl (Tropic.Op.castRow q11 2)
     have q82 := Tropic.Lin.rscale _ _ _ _ q80 _ _ (Tropic.spot_intro q11 q18 17 q17 12019 rfl rfl) _ _ q81
     have q83 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q82) _ (@Tropic.Lin.radd q11 q18 _ _ (@Tropic.spot_intro q11 q18 18 _ 12019 rfl rfl) _ _ q80 _ _ (@Tropic.spot_intro q11 q18 13 _ 12019 rfl rfl) (@Tropic.Op.subRow q11 _ _))
     have q84 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 q18 _ _ (@Tropic.spot_intro q11 q18 14 _ 12019 rfl rfl) _ _ (@Tropic.spot_intro q11 q18 15 _ 12019 rfl rfl) q5 _ (Tropic.spot_intro q11 q18 12 q5 12019 rfl rfl) rfl) _ q83
     have q85 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q79 _ q84)
     have q87 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q15 _ q19) 1999
     have q88 := Tropic.Mag.plus _ _ _ _ q87 _ (@Tropic.Mag.ofUnit q11 q18 q15 _ (@Tropic.Mag.ofMul q11 q18 q3 _ (Tropic.spot_intro q11 q18 2 q3 12019 rfl rfl) q3 _ (Tropic.spot_intro q11 q18 2 q3 12019 rfl rfl) _ _
       (@Tropic.spot_intro q11 q18 11 _ 12019 rfl rfl) rfl (@Tropic.Step.prod_nz q11 q3 q3 _ rfl q40 q40)))
     have q102 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q15 _ q19) 1000
     have q103 := Tropic.Mag.plus _ _ _ _ q102 _ (@Tropic.Mag.ofUnit q11 q18 q15 _ (@Tropic.Mag.ofMul q11 q18 q3 _ (Tropic.spot_intro q11 q18 2 q3 12019 rfl rfl) q3 _ (Tropic.spot_intro q11 q18 2 q3 12019 rfl rfl) _ _
       (@Tropic.spot_intro q11 q18 11 _ 12019 rfl rfl) rfl (@Tropic.Step.prod_nz q11 q3 q3 _ rfl q40 q40)))
     have q112 := Tropic.spot_intro q11 q18 18 (Tropic.Op.sub q11 (hnatCast (Qbits 501)) (2 * q17)) 12019 rfl rfl
     have q113 := Tropic.Op.leSub q11 (hnatCast (Qbits 501)) (2 * q17)
     have q114 := @Iff.mp _ (Tropic.Good q11 true true (Tropic.Op.sub q11 (hnatCast (Qbits 501)) (2 * q17))) q113 (@And.right _ _ (@Qbits_cmp _))
     have q126 := @Iff.mp _ (¬Tropic.Cmp q11 q17 q15 q12) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@logQ_large _)))
     have q127 := Tropic.spot_intro q11 q18 21 (Tropic.Step.cost q11 q15) 12019 rfl rfl
     have q128 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q11 q56)
     have q131 := fun (q129 : Tropic.Good q11 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q11 true true q15) (Tropic.Op.ltNot q11 q71 q15) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q11 q15 true q129)
     have q132 := Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q11 q18 20 q15 12019 rfl rfl) _ _ q127 (Tropic.Step.cost_lb q11 q15) q131 (Tropic.Mag.twoMark q11 q56)
     have q133 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q127 q128) _ q132
     have q134 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q56 _ q19) _ q133
     have q135 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q18 0 q12 12019 rfl rfl) _ _ (Tropic.spot_intro q11 q18 20 q15 12019 rfl rfl) q126 q14 _ q134 (@Tropic.checked q11 q18 _ 12019 rfl rfl)
     have q137 := fun (q54 : Tropic.Promo q11 true q8 q6) => have q62 := (Tropic.Step.cmp_link _ q22 _ _ (Tropic.Step.promo_cmp _ _ _ _ q54) q61 :); have q63 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q11 q18 12 q5 12019 rfl rfl) _ _
       (@Tropic.spot_intro q11 q18 11 _ 12019 rfl rfl) _ _ (Tropic.spot_intro q11 q18 8 q6 12019 rfl rfl) rfl q62 :); have q66 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q56 _ q63) _ q65 :); have q67 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q57 _ q58) _ q66 :); have q76 := (Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q11 q18 3 q8 12019 rfl rfl) _ _ (Tropic.spot_intro q11 q18 8 q6 12019 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q54) q61
       (Tropic.Mag.twoMark q11 q56) :); have q89 := (Tropic.Mag.plus _ _ _ _ q88 _ (@Tropic.Mag.plus q11 q18 q15 _ (@Tropic.Mag.ofUnit q11 q18 q15 _ q63) _ q42) :); have q90 := (Tropic.Mag.weak _ _ _ q22 _ _
       (Tropic.spot_intro q11 q18 3 q8 12019 rfl rfl) _ _ (Tropic.spot_intro q11 q18 8 q6 12019 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q54) q61 (Tropic.Mag.twoMark q11 q15) :); have q93 := (fun (q91 : Tropic.Good q11 false false q5) =>
       Tropic.Step.cmp_link _ q22 _ _ (Tropic.Step.promo_cmp _ _ _ _ q54) q61 (@Tropic.Step.prod_left q11 q5 _ q6 rfl q91) :); have q98 := (fun (q86 : Tropic.Cmp q11 q22 q5 q12) => have q94 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q11 q18 12 q5 12019 rfl rfl) _ _ (Tropic.spot_intro q11 q18 0 q12 12019 rfl rfl) q86 q93 (Tropic.Mag.twoMark q11 q15) :); have q95 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q11 q18 q15 _
       (@Tropic.Mag.weak q11 q18 q15 q22 q16 _ (Tropic.spot_intro q11 q18 4 q16 12019 rfl rfl) q3 _ (Tropic.spot_intro q11 q18 2 q3 12019 rfl rfl) (Classical.byContradiction q36) q39 (@Tropic.Mag.twoMark q11 q15)) 2) _
       (Tropic.Mag.plus _ _ _ _ q90 _ q94) :); have q96 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 q18 q15 _ (@Tropic.Mag.times q11 q18 q15 _ q43 2) _ (@Tropic.Mag.times q11 q18 q15 _ (@Tropic.Mag.strong q11 q18 q15 q15 q12 _
       (Tropic.spot_intro q11 q18 0 q12 12019 rfl rfl) _ _ q55 q30 q14) 1999)) _ q95 :); have q97 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q18 0 q12 12019 rfl rfl) _ _ q55 q30 q14 _ (Tropic.Mag.plus _ _ _ _ q89 _ q96)
       (@Tropic.checked q11 q18 _ 12019 rfl rfl) :); (Tropic.Mag.finish _ _ q97 :) :); have q99 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q18 0 q12 12019 rfl rfl) q98 :); have q100 := (Tropic.Lin.times _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 12019 0))) q99 2 :); have q104 := (Tropic.Mag.plus _ _ _ _ q103 _ (@Tropic.Mag.plus q11 q18 q15 _ (@Tropic.Mag.ofUnit q11 q18 q15 _ q63) _ q42) :); have q107 := (fun
       (q101 : Tropic.Cmp q11 q22 q5 q3) => have q105 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 q18 q15 _ q43 _ (@Tropic.Mag.times q11 q18 q15 _ (@Tropic.Mag.strong q11 q18 q15 q15 q12 _
       (Tropic.spot_intro q11 q18 0 q12 12019 rfl rfl) _ _ q55 q30 q14) 999)) _ (@Tropic.Mag.plus q11 q18 q15 _ (@Tropic.Mag.weak q11 q18 q15 q22 q16 _ (Tropic.spot_intro q11 q18 4 q16 12019 rfl rfl) q3 _
       (Tropic.spot_intro q11 q18 2 q3 12019 rfl rfl) (Classical.byContradiction q36) q39 (Tropic.Mag.twoMark q11 q15)) _ (@Tropic.Mag.plus q11 q18 q15 _ q90 _ (@Tropic.Mag.weak q11 q18 q15 q22 q5 _
       (Tropic.spot_intro q11 q18 12 q5 12019 rfl rfl) q3 _ (Tropic.spot_intro q11 q18 2 q3 12019 rfl rfl) q101 q93 (Tropic.Mag.twoMark q11 q15)))) :); have q106 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q11 q18 0 q12 12019 rfl rfl) _ _ q55 q30 q14 _ (Tropic.Mag.plus _ _ _ _ q104 _ q105) (@Tropic.checked q11 q18 _ 12019 rfl rfl) :); (Tropic.Mag.finish _ _ q106 :) :);
       have q108 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q18 2 q3 12019 rfl rfl) q107 :); have q109 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 12019 2))) q108 8 :); have q119 := (fun
       (q117 : Tropic.Good q11 true true q5) => have q118 := (Tropic.Step.prod_sign q11 q5 (q3 * q3) q6 rfl true false q117 (@Tropic.Step.square q11 q3 _ rfl) :); (Tropic.Step.promo_sign _ _ _ _ q54 q118 :) :); have q121 := (fun
       (q77 : ¬Tropic.Cmp q11 q22 q5 q17) => have q110 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q18 17 q17 12019 rfl rfl) q77 :); have q111 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 12019 17))) q110 2 :); have q115 := (Tropic.Lin.plus _ _ _ _ _ q111 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 12019 18))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q112 q114) :); have q116 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.plus _ _ _ _ _ q85 _ q100) _ (Tropic.Lin.plus _ _ _ _ _ q109 _ q115) :); (Tropic.Lin.finish q11 q18 true q5 true (Tropic.Pack.spot (Nat.pow 12019 12)) (Tropic.spot_intro q11 q18 12 q5 12019 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 12019 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 12019 2)) 8))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 12019 13)) (Tropic.Pack.spot (Nat.pow 12019 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 12019 14)))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 12019 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 12019 0)) 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 12019 14))
       (Tropic.Pack.spot (Nat.pow 12019 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 12019 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 12019 16)) 1) (Tropic.Pack.swap
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 12019 17)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 12019 18)) (Tropic.Pack.spot (Nat.pow 12019 16))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 12019 13))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 12019 0))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 12019 2))) 8) (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 12019 17))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 12019 18)))))) q116 0 (@Tropic.checked q11 q18 _ 12019 rfl rfl) q119 :) :);
       have q122 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q18 12 q5 12019 rfl rfl) _ _ (Tropic.spot_intro q11 q18 17 q17 12019 rfl rfl) (Classical.byContradiction q121) q93 (Tropic.Mag.twoMark q11 q56) :);
       have q123 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q11 q18 q56 _ (@Tropic.Mag.weak q11 q18 q56 q22 q16 _ (Tropic.spot_intro q11 q18 4 q16 12019 rfl rfl) q3 _ (Tropic.spot_intro q11 q18 2 q3 12019 rfl rfl)
       (Classical.byContradiction q36) q39 (Tropic.Mag.twoMark q11 q56)) 2) _ (Tropic.Mag.plus _ _ _ _ q76 _ q122) :); have q124 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q69 _ q75) _ q123 :);
       have q125 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q18 0 q12 12019 rfl rfl) _ _ q55 q30 q14 _ (Tropic.Mag.plus _ _ _ _ q67 _ q124) (@Tropic.checked q11 q18 _ 12019 rfl rfl) :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q125 q135) :)
     have q138 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q18 8 q6 12019 rfl rfl) q137
     have q139 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 12019 8))) q138 2
     have q146 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q11 q3 q16) markerCount_cast)
     have q147 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 12019 5))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q25 q146) 8
     have q152 := fun (q150 : Tropic.Good q11 true true q8) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q39 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q11 q3 q8 3 rfl) (@Tropic.Step.sign_zero q11 q8
       (@Tropic.Step.pow_even q11 q3 q8 2 rfl) q150))
     have q159 := Tropic.checked q11 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 12019 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 12019 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 12019 0)) 3000) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 12019 2)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 12019 3))))) (Tropic.Pack.times
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 12019 1)) 1000) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 12019 4))))) 3))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 12019 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 12019 0)))) 2999) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 12019 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 12019 4)))) 4)
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 12019 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 12019 3)))))))) 12019 rfl rfl
     have q161 := fun (q1 : ¬q7 ≤ q8) => have q142 := (fun (q140 : ¬Tropic.Good q11 true false (Tropic.Op.sub q11 q7 q8)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q11 q7 q8) (@Tropic.Step.sign_cover q11 _ q140)) :);
       have q143 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q11 q18 10 _ 12019 rfl rfl) (Classical.byContradiction q142) :); have q154 := (fun (q45 : ¬Tropic.Cmp q11 q22 q8 q16) =>
       have q144 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q18 4 q16 12019 rfl rfl) q45 :); have q145 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 12019 4))) q144 8 :);
       have q148 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 12019 10)) q143 _ (Tropic.Lin.plus _ _ _ _ _ q145 _ q147) :); have q149 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q53 _ q139) _ q148 :);
       (Tropic.Lin.finish q11 q18 true q8 true (Tropic.Pack.spot (Nat.pow 12019 3)) (Tropic.spot_intro q11 q18 3 q8 12019 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 12019 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 12019 2)) 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 12019 7)) 1)
       (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 12019 8)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 12019 7)) (Tropic.Pack.spot (Nat.pow 12019 6))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 12019 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 12019 10)) (Tropic.Pack.spot (Nat.pow 12019 3))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 12019 9))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 12019 5)) (Tropic.Pack.spot (Nat.pow 12019 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 12019 2)))) 8)))) (Tropic.Pack.times
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 12019 8))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 12019 10)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 12019 4))) 8) (Tropic.Pack.times
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 12019 5))) 8)))) q149 0 (@Tropic.checked q11 q18 _ 12019 rfl rfl) q152 :) :); have q155 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q18 3 q8 12019 rfl rfl) _ _
       (Tropic.spot_intro q11 q18 4 q16 12019 rfl rfl) (Classical.byContradiction q154) q61 (Tropic.Mag.twoMark q11 q15) :); have q156 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q11 q18 q15 _ (@Tropic.Mag.weak q11 q18 q15 q22 q16 _
       (Tropic.spot_intro q11 q18 4 q16 12019 rfl rfl) q3 _ (Tropic.spot_intro q11 q18 2 q3 12019 rfl rfl) (Classical.byContradiction q36) q39 (@Tropic.Mag.twoMark q11 q15)) 4) _ q155 :); have q157 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.times q11 q18 q15 _ (@Tropic.Mag.strong q11 q18 q15 q15 q12 _ (Tropic.spot_intro q11 q18 0 q12 12019 rfl rfl) _ _ (@Tropic.spot_intro q11 q18 1 _ 12019 rfl rfl) q30 q14) 2999) _ q156 :);
       have q158 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q20 _ q44) _ q157 :); have q160 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q18 0 q12 12019 rfl rfl) _ _ q55 q30 q14 _ q158 q159 :);
       (Tropic.Mag.finish _ _ q160 :)
     exact Classical.byContradiction q161)
  have h' := frame_bits
  (suffices q0 : ∀ (capture : ℕ) (capture_1 : Rack), (Nat.cast capture + HMul.hMul (α := ℝ) (Nat.cast (nat_lit 8)) (Nat.cast capture_1.markers) + Nat.cast (nat_lit 2)) * HMul.hMul (α := ℝ) (Nat.cast capture_1.markers)
     (Nat.cast capture_1.markers) * Nat.cast (nat_lit 2) + HMul.hMul (α := ℝ) (Nat.cast (nat_lit 8)) (Nat.cast capture_1.markers) ≤ HPow.hPow (α := ℝ) (Nat.cast capture_1.markers) (OfNat.ofNat
     (nat_lit 4)) → Frames.radius capture_1.markers ≤ OfNat.ofNat (nat_lit 2) ^ capture → Rack.tileCount capture_1 ≤ HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (capture_1.markers ^ OfNat.ofNat (nat_lit 4)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := Qbits 501
      let q7 : (Hy ℝ) := hnatCast q4
      have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
      let q9 : (Hy ℝ) := hnatCast markerCount
      let q10 := 8 * q9
      let q11 := q7 + q10
      have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q13 := q11 + 2
      let q14 := q9 * q9
      let q15 := q13 * q14
      let q16 := q15 * 2
      let q19 := fixed ℝ
      have q22 := @hnatCast._proof_1 ℝ Real.instNatCast markerCount
      have q44 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 4 q9
      have q60 := fun (q53 : ShelfModel.Stage) => have q58 := (fun (q54 : ShelfModel.Sample → Rack) (q55 : Rep q53 rack q54) => have q56 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q54
        (@Transfer.Prog.models_empty q53) q55 :); have q57 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Rack.tileCount ρ.2) _ (fixed ℕ) _ q56 (@Transfer.tr_std q53 Type ℕ) :); (Transfer.doneBase q53 _ q57 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q53 Type Rack) q58 :)
      let q64 := markerCount ^ 4
      have q66 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 4 markerCount
      have q81 := fun (q1 : ShelfModel.Stage) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ 8 _ (fun i => Nat.cast 8) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast 8)) :); have q79 := (fun
        (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q17 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ q7 _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q18 :); have q77 := (fun
        (q5 : ShelfModel.Sample → Rack) (q6 : Rep q1 rack q5) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q5 (@Transfer.Prog.models_empty q1) q6 :);
        have q24 := (Transfer.Prog.rep_read _ _ _ _ _ markerCount._proof_1 _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ markerCount _ (fun i => (q5 i).markers) (@Transfer.Prog.models_empty q1) q24 :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ q9 _ (fun i => Nat.cast (q5 i).markers) q21 (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q25) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul 8 q9) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ q10 _ (fun i => Nat.cast 8 * Nat.cast (q5 i).markers) q20 q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℝ Real.instAdd q7 q10) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ q11 _ (fun i => Nat.cast (q2 i) + Nat.cast 8 * Nat.cast (q5 i).markers) (@Transfer.Prog.models_empty q1) q29 :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ 2 _ (fun i => Nat.cast 2) q30 (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q11 2) _ q31 :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ q13 _ (fun i => Nat.cast (q2 i) + Nat.cast 8 * Nat.cast (q5 i).markers + Nat.cast 2) (@Transfer.Prog.models_empty q1) q32 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul q9 q9) _ (@Transfer.Prog.models_push q1 _ _ q19 _ q9 _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q19 _ q9 _ _ (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q25))
        (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q25)) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ q14 _ (fun i => Nat.cast (q5 i).markers * Nat.cast (q5 i).markers) q33 q34 :);
        have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q13 q14) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ q15 _ (fun i => (Nat.cast (q2 i) + Nat.cast 8 * Nat.cast
        (q5 i).markers + Nat.cast 2) * (Nat.cast (q5 i).markers * Nat.cast (q5 i).markers)) (@Transfer.Prog.models_empty q1) q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ 2 _ (fun i => Nat.cast 2) q37
        (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q15 2) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ q16 _ (fun i => (Nat.cast
        (q2 i) + Nat.cast 8 * Nat.cast (q5 i).markers + Nat.cast 2) * (Nat.cast (q5 i).markers * Nat.cast (q5 i).markers) * Nat.cast 2) (@Transfer.Prog.models_empty q1) q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q19 _ q10 _ (fun i => Nat.cast 8 * Nat.cast (q5 i).markers) q40 q27 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q16 q10) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q19 _ (q16 + q10) _ (fun i => (Nat.cast (q2 i) + Nat.cast 8 * Nat.cast (q5 i).markers + Nat.cast 2) * (Nat.cast (q5 i).markers * Nat.cast (q5 i).markers) * Nat.cast 2 + Nat.cast 8 * Nat.cast (q5 i).markers)
        (@Transfer.Prog.models_empty q1) q42 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ q9 _ (fun i => Nat.cast (q5 i).markers) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q25) :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ (q9 ^ 4 :) _ ((fun i => Nat.cast (q5 i).markers ^ 4 : (ShelfModel.Sample → ℝ)) :) q43 (Transfer.Prog.rep_read _ _ _ _ _ q44 _ q45) :);
        have q47 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q46 :); have q76 := (fun (q48 : Reidx q1) (q49 : ∀ (i : ShelfModel.Sample), (Nat.cast (q2 (q48.run i)) + HMul.hMul (α := ℝ) (Nat.cast (nat_lit 8)) (Nat.cast (q5
        (q48.run i)).markers) + Nat.cast (nat_lit 2)) * HMul.hMul (α := ℝ) (Nat.cast (q5 (q48.run i)).markers) (Nat.cast (q5 (q48.run i)).markers) * Nat.cast (nat_lit 2) + HMul.hMul (α := ℝ) (Nat.cast (nat_lit 8)) (Nat.cast (q5
        (q48.run i)).markers) ≤ HPow.hPow (α := ℝ) (Nat.cast (q5 (q48.run i)).markers) (OfNat.ofNat (nat_lit 4))) => have q50 := (Transfer.Prog.tr_readProp _ ((fun ρ =>
        Frames.radius ρ.1.2.markers ≤ 2 ^ ρ.2 : ((_ : (_ : PUnit.{1}) × Rack) × ℕ → Prop)) :) _ _ (@Transfer.Prog.models_push _ _ _ _ _ q4 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 _ _ _ q5 q6 q48)) (@Rep.reidx q1 _ _ q4 q2 q3 q48)) :); have q75 := (fun (q51 : Reidx q48.stage) (q52 : (∀ (i : ShelfModel.Sample), Frames.radius (q5 (q48.run (q51.run i))).markers ≤ 2 ^ q2 (q48.run
        (q51.run i)) :)) => have q61 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q5 (q48.run (q51.run i))) (@Transfer.Prog.models_empty q51.stage) (Rep.reidx (Rep.reidx q6 q48) q51) :);
        have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q60) _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ tileCount _ (fun i => Rack.tileCount (q5 (q48.run (q51.run i))))
        (@Transfer.Prog.models_empty q51.stage) q62 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q51.stage) (@Transfer.tr_std q51.stage ℕ (Nat.cast 2)) :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ markerCount _ (fun i => (q5 (q48.run (q51.run i))).markers) (@Transfer.Prog.models_empty q51.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ markerCount._proof_1 _ q61) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q64 _ (fun i => (q5 (q48.run (q51.run i))).markers ^ 4 :) q65
        (Transfer.Prog.rep_read _ _ _ _ _ q66 _ q67) :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q64) _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        ((2 ^ q64 : (Obj.El (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ (q5 (q48.run (q51.run i))).markers ^ 4 : (ShelfModel.Sample → ℕ)) :) q63 q69 :); have q71 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q70 :);
        have q73 := (fun (q72 : ShelfModel.Sample) => q0 _ _ (q49 (q51.run q72)) (q52 q72) :); (Transfer.doneBase q51.stage _ (Transfer.finish _ _ q71 q73) :) :); (Transfer.dischargeProof _ _ _ h' _ q50 q75 :) :);
        (Transfer.dischargeProof _ _ _ h _ q47 q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q79 :)
      exact Transfer.doneClose _ _ q81); clear h h'; intro capture capture h h')
  unfold Rack.tileCount Rack.Marker
  rw [Fintype.card_fin]
  norm_cast at *
  exact (std_length h').trans (Nat.pow_le_pow_right (by decide) h)

set_option maxHeartbeats 4000000 in
theorem tileCount_log :
    0 ≤ hlog tileCount ∧ hlog tileCount ≤ m ^ 4 := by
  rw [←markerCount_cast]
  have p := tileCount_pos; have h := tileCount_bound; have q := hlog_two.2
  (suffices qqq0 : ∀ (capture : Rack), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (Rack.tileCount capture)) → Rack.tileCount capture ≤ Nat.cast (nat_lit 2) ^ capture.markers ^ OfNat.ofNat (nat_lit 4) → Real.log (Nat.cast
     (nat_lit 2)) ≤ OfNat.ofNat (nat_lit 1) → OfNat.ofNat (nat_lit 0) ≤ Real.log (Nat.cast (Rack.tileCount capture)) ∧ Real.log (Nat.cast (Rack.tileCount capture)) ≤ Nat.cast capture.markers ^ OfNat.ofNat (nat_lit 4) from (by
      set_option backward.isDefEq.respectTransparency false in
      have qq12 := fun (qq5 : ShelfModel.Stage) => have qq10 := (fun (qq6 : ShelfModel.Sample → Rack) (qq7 : Rep qq5 rack qq6) => have qq8 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ qq6
        (@Transfer.Prog.models_empty qq5) qq7 :); have qq9 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Rack.tileCount ρ.2) _ (fixed ℕ) _ qq8 (@Transfer.tr_std qq5 Type ℕ) :); (Transfer.doneBase qq5 _ qq9 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq5 Type Rack) qq10 :)
      have qq22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let qq23 := markerCount ^ 4
      have qq25 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 4 markerCount
      let qq33 := fixed ℝ
      have qq51 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 4 (hnatCast markerCount)
      have qq52 := @hnatCast._proof_1 ℝ Real.instNatCast markerCount
      have qq67 := fun (qq1 : ShelfModel.Stage) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty qq1) (@Transfer.tr_std qq1 ℕ 0) :); have qq65 := (fun
        (qq2 : ShelfModel.Sample → Rack) (qq3 : Rep qq1 rack qq2) => have qq13 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :);
        have qq14 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq12) _ qq13 :); have qq15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ tileCount _ (fun i => Rack.tileCount (qq2 i)) qq4 qq14 :);
        have qq16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ qq15 :); have qq64 := (fun (qq17 : Reidx qq1) (qq18 : ∀ (i : ShelfModel.Sample), 0 < Rack.tileCount (qq2 (qq17.run i))) =>
        have qq19 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => qq2 (qq17.run i)) (@Transfer.Prog.models_empty qq17.stage) (Rep.reidx qq3 qq17) :); have qq20 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ qq12) _ qq19 :); have qq21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ tileCount _ (fun i => Rack.tileCount (qq2 (qq17.run i))) (@Transfer.Prog.models_empty qq17.stage) qq20 :);
        have qq24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty qq17.stage) (@Transfer.tr_std qq17.stage ℕ (Nat.cast 2)) :); have qq26 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ markerCount _ (fun i => (qq2 (qq17.run i)).markers) (@Transfer.Prog.models_empty qq17.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ markerCount._proof_1 _ qq19) :); have qq27 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ qq23 _ (fun i => (qq2 (qq17.run i)).markers ^ 4 :) qq24 (Transfer.Prog.rep_read _ _ _ _ _ qq25 _ qq26) :); have qq28 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 qq23) _ qq27 :); have qq29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ qq23 : (Obj.El (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ (qq2
        (qq17.run i)).markers ^ 4 : (ShelfModel.Sample → ℕ)) :) qq21 qq28 :); have qq30 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq29 :); have qq63 := (fun (qq31 : Reidx qq17.stage)
        (qq32 : (∀ (i : ShelfModel.Sample), Rack.tileCount (qq2 (qq17.run (qq31.run i))) ≤ Nat.cast 2 ^ (qq2 (qq17.run (qq31.run i))).markers ^ 4 :)) => have qq34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq33 _ 2 _ (fun i => Nat.cast 2)
        (@Transfer.Prog.models_empty qq31.stage) (@Transfer.tr_std qq31.stage ℝ (Nat.cast 2)) :); have qq35 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 2) _ qq34 :); have qq36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq33 _
        (hlog 2) _ (fun i => Real.log (Nat.cast 2)) (@Transfer.Prog.models_empty qq31.stage) qq35 :); have qq37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq33 _ 1 _ (fun i => 1) qq36 (@Transfer.tr_std qq31.stage ℝ 1) :);
        have qq38 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq37 :); have qq62 := (fun (qq39 : Reidx qq31.stage) (qq40 : ∀ (i : ShelfModel.Sample), Real.log (Nat.cast 2) ≤ 1) => have qq41 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) qq33 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty qq39.stage) (@Transfer.tr_std qq39.stage ℝ 0) :); have qq42 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq17) qq31) qq39 :); have qq43 := (Transfer.Prog.models_push _
        (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => qq2 (qq17.run (qq31.run (qq39.run i)))) (@Transfer.Prog.models_empty qq39.stage) qq42 :); have qq44 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq12) _ qq43 :);
        have qq45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ tileCount _ (fun i => Rack.tileCount (qq2 (qq17.run (qq31.run (qq39.run i))))) (@Transfer.Prog.models_empty qq39.stage) qq44 :);
        have qq46 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast tileCount) _ qq45 :); have qq47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq33 _ (hnatCast tileCount) _ (fun i => Nat.cast (Rack.tileCount (qq2
        (qq17.run (qq31.run (qq39.run i)))))) (@Transfer.Prog.models_empty qq39.stage) qq46 :); have qq48 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hnatCast tileCount)) _ qq47 :); have qq49 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) qq33 _ (hlog (hnatCast tileCount)) _ (fun i => Real.log (Nat.cast (Rack.tileCount (qq2 (qq17.run (qq31.run (qq39.run i))))))) qq41 qq48 :); have qq50 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq49 :);
        have qq53 := (Transfer.Prog.rep_read _ _ _ _ _ qq52 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq39.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ markerCount._proof_1 _ qq43)) :);
        have qq54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq33 _ (hnatCast markerCount) _ (fun i => Nat.cast (qq2 (qq17.run (qq31.run (qq39.run i)))).markers) (@Transfer.Prog.models_empty qq39.stage) qq53 :);
        have qq55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq33 _ (hlog (hnatCast tileCount)) _ (fun i => Real.log (Nat.cast (Rack.tileCount (qq2 (qq17.run (qq31.run (qq39.run i))))))) (@Transfer.Prog.models_empty qq39.stage) qq48 :);
        have qq56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq33 _ ((hnatCast markerCount ^ 4 : (Obj.El qq33)) :) _ ((fun i => Nat.cast (qq2 (qq17.run (qq31.run (qq39.run i)))).markers ^ 4 : (ShelfModel.Sample → ℝ)) :) qq55
        (Transfer.Prog.rep_read _ _ _ _ _ qq51 _ qq54) :); have qq57 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq56 :); have qq60 := (fun (qq58 : ShelfModel.Sample) => qqq0 _ (qq18 (qq31.run (qq39.run qq58))) (qq32
        (qq39.run qq58)) (qq40 qq58) :); have qq61 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ qq50 qq57) qq60 :); (Transfer.doneBase qq39.stage _ qq61 :) :); (Transfer.dischargeProof _ _ _ q _ qq38 qq62 :) :);
        (Transfer.dischargeProof _ _ _ h _ qq30 qq63 :) :); (Transfer.dischargeProof _ _ _ p _ qq16 qq64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type Rack) qq65 :)
      exact Transfer.doneClose _ _ qq67); clear p h q; intro capture p h q)
  norm_cast at *
  refine ⟨Real.log_nonneg (by exact_mod_cast p), ?_⟩
  apply (Real.log_le_log (by positivity) (Nat.cast_le.mpr h)).trans
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_pow]
  exact mul_le_of_le_one_right (by positivity) q

theorem tileCount_sparse : (tileCount : ℝˢ) ≤ Cloud 700000000 := by
  unfold Cloud
  have h : hlog tileCount ≤ Slack 700000000 := by (set_option backward.isDefEq.respectTransparency false in
                                                   let q2 := Slack 700000000
                                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                   let q5 := Tropic.Step.one q4
                                                   have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 509999999) q2 q5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                   have q9 := fun (q7 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
                                                   let q11 := Q 500
                                                   let q12 := Tropic.Step.zero q4
                                                   have q14 := fun (q10 : Tropic.Good q4 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q4 true true q11) (Tropic.Op.ltNot q4 q12 q11) (@And.left _ _ (@Q_large _))
                                                     (Tropic.Step.of_zero q4 q11 true q10)
                                                   have q15 := Tropic.spot_intro q4 (({ base := 16015, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q11) (Tropic.fork q4 3
                                                                                          (fun h => q11 ^ 1000) fun h => m ^ 4))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q11) (Tropic.fork q4 6 (fun h =>
                                                     Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999))) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (hlog (hnatCast tileCount)) q2) (Tropic.fork q4 9 (fun h => hlog
                                                     (hnatCast tileCount)) fun h => Tropic.Op.sub q4 (hlog (hnatCast tileCount)) (m ^ 4)))) } : (Tropic.Basis q4)) :) 2 q11 16015 rfl rfl
                                                   have q16 := Tropic.spot_intro q4 (({ base := 16015, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q11) (Tropic.fork q4 3
                                                                                          (fun h => q11 ^ 1000) fun h => m ^ 4))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q11) (Tropic.fork q4 6 (fun h =>
                                                     Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999))) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (hlog (hnatCast tileCount)) q2) (Tropic.fork q4 9 (fun h => hlog
                                                     (hnatCast tileCount)) fun h => Tropic.Op.sub q4 (hlog (hnatCast tileCount)) (m ^ 4)))) } : (Tropic.Basis q4)) :) 3 (q11 ^ 1000 :) 16015 rfl rfl
                                                   have q17 := Tropic.Mag.ofPow _ _ _ _ q15 _ _ q16 _ (@Eq.refl (Obj.El (fixed ℝ)) (q11 ^ 1000 :)) q14
                                                   let q18 := Tropic.Mag.join q4 (Q 509999999) q11
                                                   have q19 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q17) 4
                                                   have q23 := fun (q20 : (Tropic.Good q4 false false (q11 ^ 1000) :)) => have q21 := (Tropic.Step.of_zero q4 q11 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 q11 _ 999 (@Eq.refl (Obj.El
                                                     (fixed ℝ)) (q11 ^ 1000 :))) q20) :); (@Iff.mp (0 < q11) (¬Tropic.Good q4 true true q11) (Tropic.Op.ltNot q4 q12 q11) (@And.left _ _ (@Q_large _)) q21 :)
                                                   have q24 := Tropic.Mag.ofPow _ _ _ _ q16 _ _ (@Tropic.spot_intro q4 _ 4 _ 16015 rfl rfl) _ rfl q23
                                                   have q25 := Tropic.Mag.plus _ _ _ _ q19 _ (Tropic.Mag.ofUnit _ _ q18 _ q24)
                                                   have q26 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q5 16015 rfl rfl))) _ q25
                                                   have q27 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q18)
                                                   have q28 := Tropic.spot_intro q4 (({ base := 16015, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q11) (Tropic.fork q4 3
                                                                                          (fun h => q11 ^ 1000) fun h => m ^ 4))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q11) (Tropic.fork q4 6 (fun h =>
                                                     Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999))) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (hlog (hnatCast tileCount)) q2) (Tropic.fork q4 9 (fun h => hlog
                                                     (hnatCast tileCount)) fun h => Tropic.Op.sub q4 (hlog (hnatCast tileCount)) (m ^ 4)))) } : (Tropic.Basis q4)) :) 5 (Tropic.Step.cost q4 q11) 16015 rfl rfl
                                                   have q29 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q28 q27) 4000
                                                   let q31 := Tropic.Step.two q4
                                                   have q32 := Tropic.Op.subRow q4 (hlog (hnatCast tileCount)) q2
                                                   have q33 := Tropic.spot_intro q4 (({ base := 16015, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q11) (Tropic.fork q4 3
                                                                                          (fun h => q11 ^ 1000) fun h => m ^ 4))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q11) (Tropic.fork q4 6 (fun h =>
                                                     Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999))) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (hlog (hnatCast tileCount)) q2) (Tropic.fork q4 9 (fun h => hlog
                                                     (hnatCast tileCount)) fun h => Tropic.Op.sub q4 (hlog (hnatCast tileCount)) (m ^ 4)))) } : (Tropic.Basis q4)) :) 8 (Tropic.Op.sub q4 (hlog (hnatCast tileCount)) q2) 16015 rfl rfl
                                                   have q34 := Tropic.spot_intro q4 (({ base := 16015, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q11) (Tropic.fork q4 3
                                                                                          (fun h => q11 ^ 1000) fun h => m ^ 4))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q11) (Tropic.fork q4 6 (fun h =>
                                                     Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999))) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (hlog (hnatCast tileCount)) q2) (Tropic.fork q4 9 (fun h => hlog
                                                     (hnatCast tileCount)) fun h => Tropic.Op.sub q4 (hlog (hnatCast tileCount)) (m ^ 4)))) } : (Tropic.Basis q4)) :) 1 q2 16015 rfl rfl
                                                   have q35 := Tropic.spot_intro q4 (({ base := 16015, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q11) (Tropic.fork q4 3
                                                                                          (fun h => q11 ^ 1000) fun h => m ^ 4))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q11) (Tropic.fork q4 6 (fun h =>
                                                     Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999))) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (hlog (hnatCast tileCount)) q2) (Tropic.fork q4 9 (fun h => hlog
                                                     (hnatCast tileCount)) fun h => Tropic.Op.sub q4 (hlog (hnatCast tileCount)) (m ^ 4)))) } : (Tropic.Basis q4)) :) 9 (hlog (hnatCast tileCount)) 16015 rfl rfl
                                                   have q36 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q33 _ _ q34 _ _ q35 q32)
                                                   have q37 := Tropic.Op.subRow q4 (hlog (hnatCast tileCount)) (m ^ 4 :)
                                                   have q38 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 _ 10 _ 16015 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 _ 16015 rfl rfl) _ _ q35 q37
                                                   have q39 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzPlus _ _ _ q36 _ q38)
                                                   have q45 := Tropic.spot_intro q4 (({ base := 16015, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q11) (Tropic.fork q4 3
                                                                                          (fun h => q11 ^ 1000) fun h => m ^ 4))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q11) (Tropic.fork q4 6 (fun h =>
                                                     Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999))) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (hlog (hnatCast tileCount)) q2) (Tropic.fork q4 9 (fun h => hlog
                                                     (hnatCast tileCount)) fun h => Tropic.Op.sub q4 (hlog (hnatCast tileCount)) (m ^ 4)))) } : (Tropic.Basis q4)) :) 4 (m ^ 4 :) 16015 rfl rfl
                                                   have q46 := Tropic.spot_intro q4 (({ base := 16015, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q11) (Tropic.fork q4 3
                                                                                          (fun h => q11 ^ 1000) fun h => m ^ 4))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q11) (Tropic.fork q4 6 (fun h =>
                                                     Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999))) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (hlog (hnatCast tileCount)) q2) (Tropic.fork q4 9 (fun h => hlog
                                                     (hnatCast tileCount)) fun h => Tropic.Op.sub q4 (hlog (hnatCast tileCount)) (m ^ 4)))) } : (Tropic.Basis q4)) :) 10 (Tropic.Op.sub q4 (hlog (hnatCast tileCount)) (m ^ 4) :) 16015 rfl rfl
                                                   have q47 := Tropic.Op.leSub q4 (hlog (hnatCast tileCount)) (m ^ 4 :)
                                                   have q48 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (hlog (hnatCast tileCount)) (m ^ 4)) :) q47 (@And.right _ _ tileCount_log)
                                                   have q54 := fun (q52 : Tropic.Good q4 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 q12 q2) (@And.left _ _ (@Slack_growth _))
                                                     (Tropic.Step.of_zero q4 q2 true q52)
                                                   have q58 := Tropic.spot_intro q4 (({ base := 16015, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q11) (Tropic.fork q4 3
                                                                                          (fun h => q11 ^ 1000) fun h => m ^ 4))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q11) (Tropic.fork q4 6 (fun h =>
                                                     Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999))) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (hlog (hnatCast tileCount)) q2) (Tropic.fork q4 9 (fun h => hlog
                                                     (hnatCast tileCount)) fun h => Tropic.Op.sub q4 (hlog (hnatCast tileCount)) (m ^ 4)))) } : (Tropic.Basis q4)) :) 0 q5 16015 rfl rfl
                                                   have q59 := Tropic.checked q4 (({ base := 16015, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q11) (Tropic.fork q4 3
                                                                                       (fun h => q11 ^ 1000) fun h => m ^ 4))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q11) (Tropic.fork q4 6 (fun h => Q 509999999)
                                                     fun h => Tropic.Step.cost q4 (Q 509999999))) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (hlog (hnatCast tileCount)) q2) (Tropic.fork q4 9 (fun h => hlog (hnatCast tileCount)) fun h =>
                                                     Tropic.Op.sub q4 (hlog (hnatCast tileCount)) (m ^ 4)))) } : (Tropic.Basis q4)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16015 1)) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 16015 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16015 0)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times
                                                     (Tropic.Pack.spot (Nat.pow 16015 2)) 1000) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16015 3)))) 4) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16015 3)) 4)
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16015 4)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16015 5))) 4000) (Tropic.Pack.plus
                                                     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16015 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16015 2)))) 4000) (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 16015 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16015 1)))))))) 16015 rfl rfl
                                                   have q61 := @Nat.le_of_ble_eq_true (Nat.succ 500) 509999999 rfl
                                                   have q62 := @Iff.mp _ (¬Tropic.Cmp q4 q11 (Q 509999999) q5) (@Iff.refl _) (Q_gap q61)
                                                   have q63 := Tropic.spot_intro q4 (({ base := 16015, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q11) (Tropic.fork q4 3
                                                                                          (fun h => q11 ^ 1000) fun h => m ^ 4))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q11) (Tropic.fork q4 6 (fun h =>
                                                     Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999))) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (hlog (hnatCast tileCount)) q2) (Tropic.fork q4 9 (fun h => hlog
                                                     (hnatCast tileCount)) fun h => Tropic.Op.sub q4 (hlog (hnatCast tileCount)) (m ^ 4)))) } : (Tropic.Basis q4)) :) 6 (Q 509999999) 16015 rfl rfl
                                                   have q64 := Tropic.spot_intro q4 (({ base := 16015, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q11) (Tropic.fork q4 3
                                                                                          (fun h => q11 ^ 1000) fun h => m ^ 4))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q11) (Tropic.fork q4 6 (fun h =>
                                                     Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999))) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (hlog (hnatCast tileCount)) q2) (Tropic.fork q4 9 (fun h => hlog
                                                     (hnatCast tileCount)) fun h => Tropic.Op.sub q4 (hlog (hnatCast tileCount)) (m ^ 4)))) } : (Tropic.Basis q4)) :) 7 (Tropic.Step.cost q4 (Q 509999999)) 16015 rfl rfl
                                                   have q65 := Tropic.Mag.weak _ _ _ q31 _ _ q63 _ _ q64 (Tropic.Step.cost_lb q4 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q62) (Tropic.Mag.twoMark q4 q18)
                                                   have q66 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ q18 _ _ (@Tropic.spot_intro q4 _ 7 _ 16015 rfl rfl) (@Tropic.Mag.leftMark q4 q18 _ q11 (Tropic.Mag.rootMark q4 q18))) _ q65
                                                   have q67 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q18 _ (@Tropic.Mag.ofOne q4 _ _ q58)) _ q66
                                                   have q68 := Tropic.checked q4 (({ base := 16015, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q11) (Tropic.fork q4 3
                                                                                       (fun h => q11 ^ 1000) fun h => m ^ 4))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q11) (Tropic.fork q4 6 (fun h => Q 509999999)
                                                     fun h => Tropic.Step.cost q4 (Q 509999999))) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (hlog (hnatCast tileCount)) q2) (Tropic.fork q4 9 (fun h => hlog (hnatCast tileCount)) fun h =>
                                                     Tropic.Op.sub q4 (hlog (hnatCast tileCount)) (m ^ 4)))) } : (Tropic.Basis q4)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16015 6)) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 16015 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16015 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16015 7))) (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 16015 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16015 6))))))) 16015 rfl rfl
                                                   have q69 := Tropic.Mag.forceOut _ _ _ _ _ _ q58 _ _ q63 q62 q9 _ q67 q68
                                                   have q71 := fun (q1 : ¬hlog (hnatCast tileCount) ≤ q2) => have q42 := (fun (q40 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (hlog (hnatCast tileCount)) q2)) => q1 (@Iff.mpr _ _
                                                     (@Tropic.Op.leSub q4 _ q2) (@Tropic.Step.sign_cover q4 _ q40)) :); have q43 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q33 (Classical.byContradiction q42) :);
                                                     have q44 := (Tropic.Lin.plus _ _ _ _ _ q39 (Tropic.Pack.spot (Nat.pow 16015 8)) q43 :); have q51 := (fun (q30 : (¬Tropic.Cmp q4 q31 q2 (m ^ 4) :)) => have q49 := (Tropic.Lin.plus _ _ _ _
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16015 4))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q45 q30) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16015 10)))
                                                     (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q46 q48) :); (Tropic.Lin.finish q4
                                                     (({ base := 16015, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q11) (Tropic.fork q4 3 (fun h => q11 ^ 1000) fun h =>
                                                           m ^ 4))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q11) (Tropic.fork q4 6 (fun h => Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999)))
                                                     (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (hlog (hnatCast tileCount)) q2) (Tropic.fork q4 9 (fun h => hlog (hnatCast tileCount)) fun h => Tropic.Op.sub q4 (hlog (hnatCast tileCount))
                                                     (m ^ 4)))) } : (Tropic.Basis q4)) :) true q2 true (Tropic.Pack.spot (Nat.pow 16015 1)) (@Tropic.spot_intro q4 _ 1 q2 16015 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16015 8)) (Tropic.Pack.spot (Nat.pow 16015 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16015 9)))))
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16015 10)) (Tropic.Pack.spot (Nat.pow 16015 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16015 9))))) (Tropic.Pack.spot
                                                     (Nat.pow 16015 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16015 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16015 10)))))
                                                     (Tropic.Lin.plus _ _ _ _ _ q44 _ q49) 0 (@Tropic.checked q4 _ _ 16015 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 q12 q2) (@And.left _ _ (@Slack_growth _))) :) :);
                                                     have q55 := (Tropic.Mag.weak _ _ _ _ _ _ q34 _ _ q45 (Classical.byContradiction q51) q54 (Tropic.Mag.twoMark q4 q18) :); have q56 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 _ q18 _
                                                     (@Tropic.Mag.weak q4 _ q18 _ q11 _ q15 _ _ q28 (@Tropic.Step.cost_lb q4 q11) q14 (@Tropic.Mag.twoMark q4 q18)) 4000) _ q55 :); have q57 := (Tropic.Mag.plus _ _ _ _ q26 _
                                                     (Tropic.Mag.plus _ _ _ _ q29 _ q56) :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ q58 _ _ q34 q6 q9 _ q57 q59 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q60 q69) :)
                                                   exact Classical.byContradiction q71)
  have p := tileCount_pos
  (suffices q0 : ∀ (capture : Rack), ∀ (x4 : ℝ), (Real.log (Nat.cast (Rack.tileCount capture)) ≤ x4) → (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (Rack.tileCount capture)) → Nat.cast (Rack.tileCount capture) ≤ Real.exp x4 from
     (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := Slack 700000000
      let q7 : (Hy ℝ) := hnatCast tileCount
      have q15 := fun (q8 : ShelfModel.Stage) => have q13 := (fun (q9 : ShelfModel.Sample → Rack) (q10 : Rep q8 rack q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q9
        (@Transfer.Prog.models_empty q8) q10 :); have q12 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Rack.tileCount ρ.2) _ (fixed ℕ) _ q11 (@Transfer.tr_std q8 Type ℕ) :); (Transfer.doneBase q8 _ q12 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type Rack) q13 :)
      have q52 := fun (q1 : ShelfModel.Stage) => have q50 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q15) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ tileCount _ (fun i => Rack.tileCount
        (q2 i)) (@Transfer.Prog.models_empty q1) q17 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast tileCount) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q7 _
        (fun i => Nat.cast (Rack.tileCount (q2 i))) (@Transfer.Prog.models_empty q1) q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q7) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
        (hlog q7) _ (fun i => Real.log (Nat.cast (Rack.tileCount (q2 i)))) (@Transfer.Prog.models_empty q1) q21 :); have q48 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 q6 q4) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ q6 _ q4 q22 q5 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q23 :); have q47 := (fun (q25 : Reidx q1) (q26 : ∀ (i : ShelfModel.Sample), Real.log (Nat.cast (Rack.tileCount (q2
        (q25.run i)))) ≤ q4 (q25.run i)) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q25.stage) (@Transfer.tr_std q25.stage ℕ 0) :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q2 (q25.run i)) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx q3 q25) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q15) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ tileCount _ (fun i => Rack.tileCount (q2 (q25.run i))) q27 q29 :); have q31 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 < ρ.2) _ _ q30 :); have q46 := (fun (q32 : Reidx q25.stage) (q33 : ∀ (i : ShelfModel.Sample), 0 < Rack.tileCount (q2 (q25.run (q32.run i)))) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _
        (fun i => q2 (q25.run (q32.run i))) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx q3 q25) q32) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q15) _ q34 :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ tileCount _ (fun i => Rack.tileCount (q2 (q25.run (q32.run i)))) (@Transfer.Prog.models_empty q32.stage) q35 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast tileCount) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q7 _ (fun i => Nat.cast (Rack.tileCount (q2 (q25.run (q32.run i)))))
        (@Transfer.Prog.models_empty q32.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q6 _ (fun i => q4 (q25.run (q32.run i))) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx
        (Rep.reidx q5 q25) q32) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q6) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hexp q6) _ (fun i => Real.exp (q4 (q25.run
        (q32.run i)))) q38 q40 :); have q42 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q41 :); have q44 := (fun (q43 : ShelfModel.Sample) => q0 _ _ (q26 (q32.run q43)) (q33 q43) :); (Transfer.doneBase q32.stage _
        (Transfer.finish _ _ q42 q44) :) :); (Transfer.dischargeProof _ _ _ p _ q31 q46 :) :); (Transfer.dischargeProof _ _ _ h _ q24 q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q48 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q50 :)
      exact Transfer.doneClose _ _ q52); clear h p; intro capture capture h p)
  exact (Real.log_le_iff_le_exp (by positivity)).mp h

instance : Testable Tile := by
  rw [testable_iff_card, show hcard Tile = tileCount by (suffices q0 : ∀ (capture : Rack), Nat.card (Fin (Rack.tileCount capture)) = Rack.tileCount capture from (by
                                                            set_option backward.isDefEq.respectTransparency false in
                                                            have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → Rack) (q6 : Rep q4 rack q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Rack)
                                                              (fixed Rack) _ rack _ q5 (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Rack.tileCount ρ.2) _ (fixed ℕ) _ q7
                                                              (@Transfer.tr_std q4 Type ℕ) :); (Transfer.doneBase q4 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type Rack) q9 :)
                                                            have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Rack)
                                                              (fixed Rack) _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :);
                                                              have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ tileCount _ (fun i => Rack.tileCount (q2 i)) (@Transfer.Prog.models_empty q1) q13 :);
                                                              have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Tile _ (fun i => Fin
                                                              (Rack.tileCount (q2 i))) (@Transfer.Prog.models_empty q1) q15 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 Tile) _ q16 :); have q18 := (Transfer.tr_eq _ _
                                                              (hcard Tile) tileCount _ _ q17 q13 :); have q20 := (Transfer.finish _ _ q18 (fun (q19 : ShelfModel.Sample) => q0 (q2 q19)) :); (Transfer.doneBase q1 _ q20 :) :);
                                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q21 :)
                                                            exact Transfer.doneClose _ _ q23); intro capture); simp]
  have : 0 ≤ (tileCount : ℝˢ) := by (suffices q0 : ∀ (capture : Rack), @LE.le ℝ _ 0 (Nat.cast (Rack.tileCount capture)) from (by
                                        set_option backward.isDefEq.respectTransparency false in
                                        have q12 := fun (q5 : ShelfModel.Stage) => have q10 := (fun (q6 : ShelfModel.Sample → Rack) (q7 : Rep q5 rack q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q6
                                          (@Transfer.Prog.models_empty q5) q7 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Rack.tileCount ρ.2) _ (fixed ℕ) _ q8 (@Transfer.tr_std q5 Type ℕ) :);
                                          (Transfer.doneBase q5 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type Rack) q10 :)
                                        have q23 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :);
                                          have q21 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                          have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q12) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ tileCount _ (fun i => Rack.tileCount (q2 i))
                                          (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast tileCount) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ =>
                                          ℝ) (fixed ℝ) _ (hnatCast tileCount) _ (fun i => Nat.cast (Rack.tileCount (q2 i))) q4 q16 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q17 :);
                                          have q20 := (Transfer.finish _ _ q18 (fun (q19 : ShelfModel.Sample) => q0 (q2 q19)) :); (Transfer.doneBase q1 _ q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q21 :)
                                        exact Transfer.doneClose _ _ q23); intro capture); positivity
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hnatCast tileCount
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
   have q9 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Cloud 700000000)) fun h => Cloud 700000000))
                                        (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 horizonH) fun h =>
     Tropic.Op.sub q5 q2 (Cloud 700000000)))) }) 2 (Tropic.Step.cost q5 (Cloud 700000000)) 9 rfl rfl
   have q10 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 horizonH (Cloud 700000000)) (Cloud 1))
   have q11 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q10)
   have q12 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 9 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q9 q11)
   have q13 := @Iff.mp _ (¬Tropic.Cmp q5 (expJ 1000000) (Cloud 700000000) q6) (@Iff.refl _) (spire_cloud 700000000)
   let q14 := Tropic.Step.two q5
   have q15 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Cloud 700000000)) fun h => Cloud 700000000))
                                         (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 horizonH) fun h =>
     Tropic.Op.sub q5 q2 (Cloud 700000000)))) }) 3 (Cloud 700000000) 9 rfl rfl
   have q16 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 horizonH (Cloud 700000000)) (Cloud 1))
   have q17 := Tropic.Mag.weak _ _ _ q14 _ _ q15 _ _ q9 (Tropic.Step.cost_lb q5 (Cloud 700000000)) (Tropic.Step.cmp_z _ _ _ _ q13) q16
   have q19 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Cloud 700000000)) fun h => Cloud 700000000))
                                         (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 horizonH) fun h =>
     Tropic.Op.sub q5 q2 (Cloud 700000000)))) }) 8 (Tropic.Op.sub q5 q2 (Cloud 700000000)) 9 rfl rfl
   have q20 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (Cloud 700000000))) (Tropic.Op.leSub q5 q2 (Cloud 700000000)) tileCount_sparse
   have q30 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Cloud 700000000)) fun h => Cloud 700000000))
                                         (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 horizonH) fun h =>
     Tropic.Op.sub q5 q2 (Cloud 700000000)))) }) 0 q6 9 rfl rfl
   have q31 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Cloud 700000000)) fun h => Cloud 700000000))
                                         (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 horizonH) fun h =>
     Tropic.Op.sub q5 q2 (Cloud 700000000)))) }) 1 q2 9 rfl rfl
   have q32 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Cloud 700000000)) fun h => Cloud 700000000))
                                      (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 horizonH) fun h =>
     Tropic.Op.sub q5 q2 (Cloud 700000000)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
   have q34 := @Nat.le_of_ble_eq_true (Nat.succ 1) 700000000 rfl
   have q35 := @Iff.mp _ (¬Tropic.Cmp q5 (Cloud 700000000) (Cloud 1) q6) (@Iff.refl _) (Cloud_gap q34)
   have q36 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Cloud 700000000)) fun h => Cloud 700000000))
                                         (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 horizonH) fun h =>
     Tropic.Op.sub q5 q2 (Cloud 700000000)))) }) 4 (Cloud 1) 9 rfl rfl
   have q37 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Cloud 700000000)) fun h => Cloud 700000000))
                                         (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 horizonH) fun h =>
     Tropic.Op.sub q5 q2 (Cloud 700000000)))) }) 5 (Tropic.Step.cost q5 (Cloud 1)) 9 rfl rfl
   have q38 := Tropic.Mag.weak _ _ _ q14 _ _ q36 _ _ q37 (Tropic.Step.cost_lb q5 (Cloud 1)) (Tropic.Step.cmp_z _ _ _ _ q35) q16
   have q39 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 5 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q10)) _ q38
   have q40 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q30)) _ q39
   have q41 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Cloud 700000000)) fun h => Cloud 700000000))
                                      (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 horizonH) fun h =>
     Tropic.Op.sub q5 q2 (Cloud 700000000)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))))) 9 rfl rfl
   have q42 := Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ q36 q35 q8 _ q40 q41
   have q43 := @Iff.mp _ (¬Tropic.Cmp q5 (Cloud 1) horizonH q6) (Iff.refl (¬Grow (Cloud 1) horizonH 1)) (And.right (And.right (Cloud_growth 1)))
   have q44 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q30)) _ (@Tropic.Mag.plus q5 _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 7 _ 9 rfl rfl) (@Tropic.Mag.leftMark q5 _ _ _
     (Tropic.Mag.leftMark _ _ _ _ q10))) _ (@Tropic.Mag.weak q5 _ _ q14 _ _ (@Tropic.spot_intro q5 _ 6 _ 9 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 7 _ 9 rfl rfl) (@Tropic.Step.cost_lb q5 _) (@Tropic.Step.cmp_z q5 _ _ q6 q43) q16))
   have q45 := Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ (@Tropic.spot_intro q5 _ 6 _ 9 rfl rfl) q43 q8 _ q44 (@Tropic.checked q5 _ _ 9 rfl rfl)
   have q47 := fun (q1 : ¬Grow horizonH q2 1) => have q25 := (fun (q23 : Tropic.Good q5 true true q2) => have q24 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast tileCount) q23 :); (Tropic.Step.cmp_z q5 horizonH q2 q6 q1 q24 :) :);
     have q27 := (fun (q18 : ¬Tropic.Cmp q5 q14 q2 (Cloud 700000000)) => have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q15 q18) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9 8))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q19 q20) :); have q22 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 8 _ 9 rfl rfl) _ _ q15 q2 _
     (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q21 :); (Tropic.Lin.finish q5
     ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Cloud 700000000)) fun h => Cloud 700000000)) (Tropic.fork q5 5 (Tropic.fork q5 4
     (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 (Cloud 700000000)))) }) true q2 true
     (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 8)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))))) q22 0 (@Tropic.checked q5 _ _ 9 rfl rfl) q25 :) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) _ _ q15 (Classical.byContradiction q27) (Tropic.Step.cmp_z q5 horizonH q2 q6 q1) q16 :); have q29 := (Tropic.Mag.plus _ _ _ _ q12 _ (Tropic.Mag.plus _ _ _ _ q17 _ q28) :);
     have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ q31 q1 q8 _ q29 q32 :); have q46 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q33 q42) q45 :); (Tropic.Mag.finish _ _ q46 :)
   exact Classical.byContradiction q47)

end OAI.NumberTheory.RankCircuits.Igneous
