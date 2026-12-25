-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Jets.Gain
public import OAI.NumberTheory.ShaFiniteness.Jets.Rank

/-!
## Off-diagonal concentration by displacement

Work at an archimedean embedding. To bound the interaction from source
points far from a target disk into that disk, change poles by multiplying by a
power of an x-coordinate centered very close to the disk center. This multiplier
is much larger on the target disk than at the far points. Its polar degree
controls the rank cost. Thus this block of the transfer is small up to low rank.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits.EC Jet FF Filter Classical

variable {E : Geo} {d j k : ℕ} [NeZero d] {H : Packet E d j}
  {P Q Z : Pt}

namespace Packet

/-- A cleared test (also considered with probe length 1). -/
def test (H : Packet E d j) (P : Pt) (m : ℕ) [NeZero m] (k) : Matrix (Leaf d j k) (Leaf d j k) ℂ :=
  (m:ℂ)^j • flat (H.transfer ((Chart.scaled E P m).jet k))

variable (m : ℕ) [NeZero m]

lemma test_displace (h : H.Clear P) {f : FF E} (hf : RegularGrid d 0 f)
    (hf' : UnitGrid d P f) {D : Divisor} (hD : 0 ≤ D) (hfD : f.Fits D) :
    (H.test P m k - flat (((Chart.scaled E P m).jet k).mult d j f⁻¹) * H.test P m k *
        flat ((Read.constantAt E 0 _).mult d j f)).rank ≤ (Divisor.degree D).toNat * k := by
  unfold test
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, ← map_mul, ← map_mul, ← map_sub]
  apply (rank_scalar ..).trans
  exact (H.move_poles H h h _ hD (by simpa using hfD) hf hf').flat_rank

end Packet

/-- Numerical settings for local concentration. -/
structure Focus (E : Geo) where
  e : AutC
  b : ℝ
  pos : 0 < b
  small : b ≤ 1

namespace Focus

variable (F : Focus E)

abbrev w : World := .inf F.e
abbrev s : ℝ := E.slack F.w
lemma two : 2 ≤ F.s := by simp [s,w]

def r := F.b / F.s ^ 40

lemma r_pos : 0 < F.r := by unfold r; (set_option backward.isDefEq.respectTransparency false in
                                       let q2 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit (s F) 40
                                       have q3 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit F.b q2
                                       have q5 := RankCircuits.Tropic.Op.ltNot RankCircuits.Mist.kit (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) F.b
                                       have q8 := fun (q4 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false F.b) => have q6 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit F.b true q4 :);
                                         (@Iff.mp (0 < F.b) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true F.b) q5 (@pos E F) q6 :)
                                       have q10 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit (s F) q2 39 rfl
                                       have q11 := @Eq.refl ℝ (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q2)
                                       have q12 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q2 (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q2) q11 false false
                                       have q15 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit (RankCircuits.Mist.Rule.nat 2) (s F)
                                       have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                       have q17 := @Iff.mp (2 ≤ s F) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Mist.Rule.nat 2) (s F))) q15 (@two E F)
                                       have q19 := fun (q9 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q2)) => have q13 := (@Iff.mp
                                         (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q2) (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false (s F)) q10 (Iff.mp q12 q9) :);
                                         have q14 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (s F) true q13 :); have q18 := (RankCircuits.Mist.Rule.bridge_nn (RankCircuits.Mist.Rule.nat 2) (s F) true q17 q14 :);
                                         (RankCircuits.Mist.Rule.pos_nat _ q18 :)
                                       have q22 := fun (q20 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false F.b) => @Iff.mp (0 < F.b) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true F.b) q5 (@pos E F)
                                         (RankCircuits.Tropic.Step.sign_cover _ _ q20)
                                       have q23 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q2 (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q2) q11 true false
                                       have q24 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit (s F) q2 20 rfl
                                       have q25 := RankCircuits.Tropic.Step.prod_sign _ _ _ (RankCircuits.Tropic.Op.div RankCircuits.Mist.kit F.b q2) q3 _ _ (byContradiction q22) (Iff.mpr q23 q24)
                                       have q27 := RankCircuits.Tropic.Op.ltNot RankCircuits.Mist.kit (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (RankCircuits.Tropic.Op.div RankCircuits.Mist.kit F.b q2)
                                       have q32 := fun (q1 : (¬0 < F.b / s F ^ 40 :)) => have q29 := (fun (q26 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.div RankCircuits.Mist.kit F.b q2)) =>
                                         have q28 := (@Iff.mpr (0 < F.b / s F ^ 40 :) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.div RankCircuits.Mist.kit F.b q2)) q27 q26 :); (q1 q28 :) :);
                                         have q30 := (RankCircuits.Tropic.Step.sign_zero _ _ q25 (byContradiction q29) :);
                                         (RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit F.b (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q2) (RankCircuits.Tropic.Op.div RankCircuits.Mist.kit F.b q2) q3 q8 q19 q30 :)
                                       exact byContradiction q32)
lemma r_tiny : F.r * F.s ^ 32 ≤ 1 := by unfold r; (set_option backward.isDefEq.respectTransparency false in
                                                   let q2 := F.b / s F ^ 40 * s F ^ 32
                                                   let q3 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit (s F) 40
                                                   let q4 : ℝ := RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q3
                                                   let q5 : ℝ := RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log F.b) (Real.log q4)
                                                   let q6 : ℝ := RankCircuits.Tropic.Op.div RankCircuits.Mist.kit F.b q3
                                                   let q7 := Real.log q6
                                                   let q8 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q5 q7
                                                   let q9 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit (s F) 32
                                                   let q10 : ℝ := RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q7 (Real.log q9)
                                                   let q11 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q6 q9
                                                   let q12 := Real.log q11
                                                   let q13 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q10 q12
                                                   let q14 : ℝ := RankCircuits.Tropic.Step.one RankCircuits.Mist.kit
                                                   let q15 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q12 (Real.log q14)
                                                   let q16 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2))) (RankCircuits.Mist.Rule.scale 69314 q14)
                                                   let q17 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2))) (RankCircuits.Mist.Rule.scale 69315 q14)
                                                   let q18 : (RankCircuits.Tropic.Basis RankCircuits.Mist.kit) := { base := 9611442967, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 10
                                                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1
                                                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q3) fun h => Real.log (s F))
                                                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => Real.log q4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                                                      (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => Real.log F.b)))
                                                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => q5)
                                                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => q8) fun h => q7))
                                                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => Real.log q9) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                                                      (fun h => q10) fun h => q13)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16
                                                     (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q15)
                                                     fun h => Real.log q14)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log F.b) (Real.log q14))
                                                     (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2))) fun h => Real.log
                                                     (RankCircuits.Mist.Rule.nat 2)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => RankCircuits.Mist.Rule.scale 69314 q14)
                                                     (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => q14) fun h => q16)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (fun h => RankCircuits.Mist.Rule.scale 69315 q14)
                                                     (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => q17) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log (RankCircuits.Mist.Rule.nat 2)) (Real.log
                                                     (s F)))))) }
                                                   have q19 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 2 (Real.log q4) 9611442967 rfl rfl
                                                   have q20 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 0 (Real.log q3) 9611442967 rfl rfl
                                                   have q21 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 3 (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) 9611442967 rfl rfl
                                                   have q22 := RankCircuits.Tropic.Lin.radd _ _ _ _ q19 _ _ q20 _ _ q21 (RankCircuits.Mist.Rule.log_inv q3)
                                                   have q23 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q22) 12500
                                                   have q24 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q23 _ (@RankCircuits.Tropic.Lin.rzTimes _ q18 _ (@RankCircuits.Tropic.Lin.radd _ q18 _ _
                                                     (@RankCircuits.Tropic.spot_intro _ q18 4 _ 9611442967 rfl rfl) _ _ q19 q5 _ (@RankCircuits.Tropic.spot_intro _ q18 5 q5 9611442967 rfl rfl) rfl) 12500)
                                                   have q25 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rscale _ _ _ _
                                                     (@RankCircuits.Tropic.spot_intro _ _ 0 _ 9611442967 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ _ 1 _ 9611442967 rfl rfl) 1 40 (@RankCircuits.Mist.Rule.log_pow _ 40)) 12500) _ q24
                                                   have q26 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 6 q8 9611442967 rfl rfl
                                                   have q27 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 7 q7 9611442967 rfl rfl
                                                   have q28 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 5 q5 9611442967 rfl rfl
                                                   have q29 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q5 q7
                                                   have q30 := RankCircuits.Tropic.Lin.radd RankCircuits.Mist.kit q18 q8 (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 6)) q26 q7 (RankCircuits.Tropic.Pack.spot
                                                     (Nat.pow 9611442967 7)) q27 q5 (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 5)) q28 q29
                                                   have q31 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q18 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 6))
                                                     (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 7))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 5)))) q30
                                                   have q32 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 8 (Real.log q9) 9611442967 rfl rfl
                                                   have q33 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 1 (Real.log (s F)) 9611442967 rfl rfl
                                                   have q34 := RankCircuits.Tropic.Lin.rscale RankCircuits.Mist.kit q18 (Real.log q9) (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 8)) q32 (Real.log (s F)) (RankCircuits.Tropic.Pack.spot
                                                     (Nat.pow 9611442967 1)) q33 1 32 (RankCircuits.Mist.Rule.log_pow (s F) 32)
                                                   have q35 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q18 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 8)) 1)
                                                     (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 1)) 32))) q34
                                                   have q36 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q31 12500) _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q35 12500)
                                                   have q37 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 10 q13 9611442967 rfl rfl
                                                   have q38 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 11 q12 9611442967 rfl rfl
                                                   have q39 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 9 q10 9611442967 rfl rfl
                                                   have q40 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q10 q12
                                                   have q41 := RankCircuits.Tropic.Lin.radd RankCircuits.Mist.kit q18 q13 (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 10)) q37 q12 (RankCircuits.Tropic.Pack.spot
                                                     (Nat.pow 9611442967 11)) q38 q10 (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 9)) q39 q40
                                                   have q42 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q18 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 10))
                                                     (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 11))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 9)))) q41
                                                   have q43 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ q18 _ (@RankCircuits.Tropic.Lin.radd _ q18 q7 _ q27 _ _ q32 q10 _
                                                     (@RankCircuits.Tropic.spot_intro _ q18 9 q10 9611442967 rfl rfl) rfl) 12500) _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q42 12500)
                                                   have q44 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q25 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q36 _ q43)
                                                   have q45 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 12 q15 9611442967 rfl rfl
                                                   have q46 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 13 (Real.log q14) 9611442967 rfl rfl
                                                   have q47 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q12 (Real.log q14)
                                                   have q48 := RankCircuits.Tropic.Lin.radd _ _ _ _ q45 _ _ q46 _ _ q38 q47
                                                   have q49 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q18 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 12))
                                                     (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 13))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 11)))) q48
                                                   have q50 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 4 (Real.log F.b) 9611442967 rfl rfl
                                                   have q51 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log F.b) (Real.log q14)
                                                   have q52 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 14 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log F.b) (Real.log q14)) 9611442967 rfl rfl
                                                   have q53 := RankCircuits.Tropic.Lin.radd _ _ _ _ q52 _ _ q46 _ _ q50 q51
                                                   have q54 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q49 12500) _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q53 12500)
                                                   have q55 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 15 (RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2))) 9611442967 rfl rfl
                                                   have q56 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 16 (Real.log (RankCircuits.Mist.Rule.nat 2)) 9611442967 rfl rfl
                                                   have q57 := RankCircuits.Mist.Rule.scale_row (Real.log (RankCircuits.Mist.Rule.nat 2)) 100000
                                                   have q58 := RankCircuits.Tropic.Lin.rscale RankCircuits.Mist.kit q18 (RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2))) (RankCircuits.Tropic.Pack.spot
                                                     (Nat.pow 9611442967 15)) q55 (Real.log (RankCircuits.Mist.Rule.nat 2)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 16)) q56 1 100000 q57
                                                   have q59 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q18 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 15)) 1)
                                                     (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 16)) 100000))) q58
                                                   have q60 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 17 (RankCircuits.Mist.Rule.scale 69314 q14) 9611442967 rfl rfl
                                                   have q61 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 18 q14 9611442967 rfl rfl
                                                   have q62 := RankCircuits.Tropic.Lin.rscale RankCircuits.Mist.kit q18 (RankCircuits.Mist.Rule.scale 69314 q14) (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 17)) q60 q14
                                                     (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 18)) q61 1 69314 (RankCircuits.Mist.Rule.scale_row q14 69314)
                                                   have q63 := RankCircuits.Tropic.Lin.rzTimes RankCircuits.Mist.kit q18 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                                                     (Nat.pow 9611442967 17)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 18)) 69314))) q62 69315
                                                   have q64 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q54 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q59 _ q63)
                                                   have q65 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 19 q16 9611442967 rfl rfl
                                                   have q66 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2))) (RankCircuits.Mist.Rule.scale 69314 q14)
                                                   have q67 := RankCircuits.Tropic.Lin.radd _ _ _ _ q65 _ _ q60 _ _ q55 q66
                                                   have q68 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q18 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 19))
                                                     (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 17))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 15)))) q67
                                                   have q69 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 20 (RankCircuits.Mist.Rule.scale 69315 q14) 9611442967 rfl rfl
                                                   have q70 := RankCircuits.Tropic.Lin.rscale _ _ _ _ q69 _ _ q61 _ _ (RankCircuits.Mist.Rule.scale_row q14 69315)
                                                   have q71 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q18 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 20)) 1)
                                                     (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 18)) 69315))) q70
                                                   have q72 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q68 69315) _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q71 69314)
                                                   have q73 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 21 q17 9611442967 rfl rfl
                                                   have q74 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2))) (RankCircuits.Mist.Rule.scale 69315 q14)
                                                   have q75 := RankCircuits.Tropic.Lin.radd _ _ _ _ q73 _ _ q69 _ _ q55 q74
                                                   have q76 := RankCircuits.Tropic.Lin.rzTimes RankCircuits.Mist.kit q18 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 21))
                                                     (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 20))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 15)))) q75 69314
                                                   have q77 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 22 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log (RankCircuits.Mist.Rule.nat 2)) (Real.log
                                                     (s F))) 9611442967 rfl rfl
                                                   have q78 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log (RankCircuits.Mist.Rule.nat 2)) (Real.log (s F))
                                                   have q79 := RankCircuits.Tropic.Lin.radd _ _ _ _ q77 _ _ q33 _ _ q56 q78
                                                   have q80 := RankCircuits.Tropic.Lin.rzTimes RankCircuits.Mist.kit q18 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 22))
                                                     (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 1))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 16)))) q79 100000
                                                   have q81 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q72 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q76 _ q80)
                                                   have q82 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q44 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q64 _ q81)
                                                   have q83 := RankCircuits.Tropic.Lin.ofZero _ _ true q15 _ q82
                                                   have q84 := @Eq.refl ℝ (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                                                   have q85 := RankCircuits.Tropic.Lin.ofGood _ _ _ q15 _ _ _ q21 (RankCircuits.Tropic.Step.of_zero _ _ true q84)
                                                   have q86 := RankCircuits.Tropic.Lin.times RankCircuits.Mist.kit q18 true q15 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 3))) q85 12500
                                                   have q87 := RankCircuits.Tropic.Lin.plus RankCircuits.Mist.kit q18 true q15 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                     (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 0)) 1) (RankCircuits.Tropic.Pack.swap
                                                     (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 1)) 40))) 12500) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                                                     (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 2)) (RankCircuits.Tropic.Pack.spot
                                                     (Nat.pow 9611442967 0))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 3))))) 12500) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus
                                                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 4)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 2))) (RankCircuits.Tropic.Pack.swap
                                                     (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 5)))) 12500))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                                                     (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 6)) (RankCircuits.Tropic.Pack.spot
                                                     (Nat.pow 9611442967 7))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 5))))) 12500) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                                                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 8)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times
                                                     (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 1)) 32)))) 12500)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus
                                                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 7)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 8))) (RankCircuits.Tropic.Pack.swap
                                                     (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 9)))) 12500) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                                                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 10)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 11))) (RankCircuits.Tropic.Pack.swap
                                                     (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 9))))) 12500)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                     (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 12))
                                                     (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 13))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 11))))) 12500) (RankCircuits.Tropic.Pack.times
                                                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 14)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 13)))
                                                     (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 4)))) 12500)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap
                                                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 15)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times
                                                     (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 16)) 100000)))) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                                                     (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 17)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                                                     (Nat.pow 9611442967 18)) 69314))) 69315))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                                                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 19)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 17)))
                                                     (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 15))))) 69315) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                                                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 20)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times
                                                     (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 18)) 69315)))) 69314)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus
                                                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 21)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 20))) (RankCircuits.Tropic.Pack.swap
                                                     (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 15)))) 69314) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                     (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 22)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 1))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                     (Nat.pow 9611442967 16)))) 100000))))) q83 (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 3))) 12500) q86
                                                   have q88 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit F.b q3
                                                   let q91 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q11 q14
                                                   have q92 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q11 q14
                                                   have q95 := RankCircuits.Tropic.Step.pos_one RankCircuits.Mist.kit
                                                   have q97 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q3 q4 (@Eq.refl ℝ q4) true false
                                                   have q98 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit (s F) q3 20 rfl
                                                   have q100 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit (s F) q9 16 rfl
                                                   have q105 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit (s F) q3 39 rfl
                                                   have q106 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q3 q4 (@Eq.refl ℝ q4) false false
                                                   have q109 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit (RankCircuits.Mist.Rule.nat 2) (s F)
                                                   have q110 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                   have q111 := @Iff.mp (2 ≤ s F) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Mist.Rule.nat 2) (s F))) q109
                                                     (@two E F)
                                                   have q113 := fun (q104 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q4) => have q107 := (@Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q3)
                                                     (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false (s F)) q105 (Iff.mp q106 q104) :); have q108 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (s F) true q107 :);
                                                     have q112 := (RankCircuits.Mist.Rule.bridge_nn (RankCircuits.Mist.Rule.nat 2) (s F) true q111 q108 :); (RankCircuits.Mist.Rule.pos_nat _ q112 :)
                                                   have q119 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit (s F) q9 31 rfl
                                                   have q123 := fun (q118 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q9) => have q120 := (@Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q9)
                                                     (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false (s F)) q119 q118 :); have q121 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (s F) true q120 :);
                                                     have q122 := (RankCircuits.Mist.Rule.bridge_nn (RankCircuits.Mist.Rule.nat 2) (s F) true q111 q121 :); (RankCircuits.Mist.Rule.pos_nat _ q122 :)
                                                   have q135 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit F.b q14
                                                   have q136 := @Iff.mp (F.b ≤ 1) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit F.b q14)) q135 (@small E F)
                                                   have q142 := fun (q140 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q16) => RankCircuits.Mist.Rule.log_two_lower (RankCircuits.Tropic.Step.sign_cover _ _ q140)
                                                   have q143 := RankCircuits.Tropic.Lin.ofGood RankCircuits.Mist.kit q18 true q15 false q16 (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 19)) q65 (byContradiction q142)
                                                   have q144 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 19)) q143 69315
                                                   have q146 := RankCircuits.Tropic.Step.sign_cover RankCircuits.Mist.kit q17 RankCircuits.Mist.Rule.log_two_upper
                                                   have q147 := RankCircuits.Tropic.Lin.ofGood RankCircuits.Mist.kit q18 true q15 true q17 (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 21)) q73 q146
                                                   have q148 := RankCircuits.Tropic.Lin.times RankCircuits.Mist.kit q18 true q15 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 21))) q147 69314
                                                   have q149 := RankCircuits.Mist.Rule.bridge_lr (RankCircuits.Mist.Rule.nat 2) (s F) false q111 (RankCircuits.Mist.Rule.pos_nat 0)
                                                   have q150 := RankCircuits.Tropic.Lin.ofGood RankCircuits.Mist.kit q18 true q15 true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log (RankCircuits.Mist.Rule.nat 2)) (Real.log
                                                     (s F))) (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 22)) q77 q149
                                                   have q151 := RankCircuits.Tropic.Lin.times RankCircuits.Mist.kit q18 true q15 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 22))) q150 100000
                                                   have q152 := RankCircuits.Tropic.Lin.plus RankCircuits.Mist.kit q18 true q15 (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                     (Nat.pow 9611442967 21))) 69314) q148 (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 22))) 100000) q151
                                                   have q159 := fun (q1 : ¬q2 ≤ 1) => have q94 := (fun (q90 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q91) => have q93 := (@Iff.mpr (q2 ≤ 1)
                                                     (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q91) q92 (RankCircuits.Tropic.Step.sign_cover _ _ q90) :); (q1 q93 :) :); have q103 := (fun
                                                     (q89 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false F.b) => have q96 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit F.b true q89 :);
                                                     have q99 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q6 q88 _ _ q96 (Iff.mpr q97 q98) :); have q101 := (RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl true false q99 q100 :);
                                                     (RankCircuits.Mist.Rule.bridge_np q11 q14 false (byContradiction q94) q95 q101 :) :); have q114 := (RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit F.b q4 q6 q88 q103 q113 :);
                                                     have q115 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q8 false (RankCircuits.Mist.Rule.log_mul _ _ _ q88 q114) :);
                                                     have q116 := (RankCircuits.Tropic.Lin.ofGood _ _ _ q15 _ _ _ q26 q115 :); have q117 := (RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot
                                                     (Nat.pow 9611442967 6)) q116 12500 :); have q124 := (RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q6 q9 q11 (@Eq.refl ℝ q11) q114 q123 :);
                                                     have q125 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q13 false (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q124) :);
                                                     have q126 := (RankCircuits.Tropic.Lin.ofGood _ _ _ q15 _ _ _ q37 q125 :); have q127 := (RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot
                                                     (Nat.pow 9611442967 10)) q126 12500 :); have q128 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q117 _ q127 :); have q129 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q87 _ q128 :);
                                                     have q134 := (fun (q130 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true F.b) => have q131 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q6 q88 _ _ q130 (Iff.mpr q97 q98) :);
                                                     have q132 := (RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl true false q131 q100 :); (RankCircuits.Mist.Rule.bridge_np q11 q14 false (byContradiction q94) q95 q132 :) :);
                                                     have q137 := (RankCircuits.Mist.Rule.bridge_lr F.b q14 false q136 q134 :); have q138 := (RankCircuits.Tropic.Lin.ofGood _ _ true q15 true _ _ q52 q137 :);
                                                     have q139 := (RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 14))) q138 12500 :);
                                                     have q145 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q139 _ q144 :); have q153 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q145 _ q152 :);
                                                     have q154 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q129 _ q153 :); have q156 := (fun (q155 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q91) => q1
                                                     (@Iff.mpr _ _ q92 q155) :); have q157 := (RankCircuits.Mist.Rule.bridge_s q11 q14 false q156 q95 :);
                                                     (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit q18 true q15 true (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 12))
                                                        (@RankCircuits.Tropic.spot_intro _ _ 12 _ 9611442967 rfl rfl) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                        (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus
                                                        (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 0)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                                                        (Nat.pow 9611442967 1)) 40))) 12500) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                                                        (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 2)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 0))) (RankCircuits.Tropic.Pack.swap
                                                        (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 3))))) 12500) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                        (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 4)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 2))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                        (Nat.pow 9611442967 5)))) 12500))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                                                        (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 6)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 7)))
                                                        (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 5))))) 12500) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                                                        (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 8)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times
                                                        (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 1)) 32)))) 12500)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus
                                                        (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 7)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 8))) (RankCircuits.Tropic.Pack.swap
                                                        (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 9)))) 12500) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                                                        (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 10)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 11))) (RankCircuits.Tropic.Pack.swap
                                                        (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 9))))) 12500)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                        (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 12))
                                                        (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 13))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 11))))) 12500)
                                                        (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 14)) (RankCircuits.Tropic.Pack.spot
                                                        (Nat.pow 9611442967 13))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 4)))) 12500)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap
                                                        (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 15)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times
                                                        (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 16)) 100000)))) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                                                        (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 17)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                                                        (Nat.pow 9611442967 18)) 69314))) 69315))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                                                        (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 19)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 17)))
                                                        (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 15))))) 69315) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                                                        (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 20)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times
                                                        (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 18)) 69315)))) 69314)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus
                                                        (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 21)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 20))) (RankCircuits.Tropic.Pack.swap
                                                        (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 15)))) 69314) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                        (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 22)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 1))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                        (Nat.pow 9611442967 16)))) 100000))))) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 3))) 12500))
                                                        (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 6)) 12500) (RankCircuits.Tropic.Pack.times
                                                        (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 10)) 12500))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                                                        (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 14))) 12500) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                                                        (Nat.pow 9611442967 19)) 69315)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                        (Nat.pow 9611442967 21))) 69314) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9611442967 22))) 100000)))) q154 12499
                                                        (@RankCircuits.Tropic.checked _ q18 _ 9611442967 rfl rfl) q157 :)
                                                   exact byContradiction q159)

def disk (P : Pt) : Disk E F.w :=
  ⟨P,F.r,F.r_pos,by (set_option backward.isDefEq.respectTransparency false in
                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                     let q3 := World.loss (w F) 2
                     let q4 := RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (r F))
                     let q5 := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q3 (r F)
                     let q6 := Real.log q5
                     let q7 := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q4 q6
                     let q8 := RankCircuits.Tropic.Step.one RankCircuits.Mist.kit
                     let q9 := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q6 (Real.log q8)
                     let q10 := Geo.slack E (w F)
                     let q11 := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit q10 32
                     let q12 := RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (r F)) (Real.log q11)
                     let q13 := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit (r F) q11
                     let q14 := Real.log q13
                     let q15 := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q12 q14
                     let q16 := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2))) (RankCircuits.Mist.Rule.scale 69314 q8)
                     let q17 := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2))) (RankCircuits.Mist.Rule.scale 69315 q8)
                     let q18 : (RankCircuits.Tropic.Basis RankCircuits.Mist.kit) := { base := 297922081947, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q3) fun h => Real.log (r F))
                                                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => q4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => q7) fun h => q6)))
                                                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => q9) fun h => Real.log q8)
                                                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => Real.log q11) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => Real.log q10)
                                                                                        fun h => q12)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11
                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h => q15) fun h => q14) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q14 (Real.log q8))
                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2))) fun h => Real.log (RankCircuits.Mist.Rule.nat 2))))
                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Mist.Rule.scale 69314 q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => q8)
                       fun h => q16)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => RankCircuits.Mist.Rule.scale 69315 q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => q17) fun h =>
                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log (RankCircuits.Mist.Rule.nat 2)) (Real.log q10))))) }
                     have q19 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 3 q7 297922081947 rfl rfl
                     have q20 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 4 q6 297922081947 rfl rfl
                     have q21 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 2 q4 297922081947 rfl rfl
                     have q22 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q4 q6
                     have q23 := RankCircuits.Tropic.Lin.radd _ _ _ _ q19 _ _ q20 _ _ q21 q22
                     have q24 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q23) 100000
                     have q25 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 5 q9 297922081947 rfl rfl
                     have q26 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 6 (Real.log q8) 297922081947 rfl rfl
                     have q27 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q6 (Real.log q8)
                     have q28 := RankCircuits.Tropic.Lin.radd _ _ _ _ q25 _ _ q26 _ _ q20 q27
                     have q29 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q18 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 5)) (RankCircuits.Tropic.Pack.spot
                       (Nat.pow 297922081947 6))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 4)))) q28
                     have q30 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q24 _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q29 100000)
                     have q31 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 0 _ 297922081947 rfl rfl) _ _
                       (@RankCircuits.Tropic.spot_intro _ _ 1 _ 297922081947 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ _ 2 _ 297922081947 rfl rfl) rfl) 100000) _ q30
                     have q32 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 1 (Real.log (r F)) 297922081947 rfl rfl
                     have q33 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 7 (Real.log q11) 297922081947 rfl rfl
                     have q34 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 9 q12 297922081947 rfl rfl
                     have q35 := RankCircuits.Tropic.Lin.radd _ _ _ _ q32 _ _ q33 _ _ q34 (@Eq.refl ℝ q12)
                     have q36 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q18 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 1)) (RankCircuits.Tropic.Pack.spot
                       (Nat.pow 297922081947 7))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 9)))) q35
                     have q37 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ q18 _ (@RankCircuits.Tropic.Lin.rscale _ q18 _ _ (@RankCircuits.Tropic.spot_intro _ q18 7 _ 297922081947 rfl rfl) _ _
                       (@RankCircuits.Tropic.spot_intro _ q18 8 _ 297922081947 rfl rfl) 1 32 (@RankCircuits.Mist.Rule.log_pow q10 32)) 100000) _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q36 100000)
                     have q38 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 10 q15 297922081947 rfl rfl
                     have q39 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 11 q14 297922081947 rfl rfl
                     have q40 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q12 q14
                     have q41 := RankCircuits.Tropic.Lin.radd _ _ _ _ q38 _ _ q39 _ _ q34 q40
                     have q42 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q14 (Real.log q8)
                     have q43 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 12 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q14 (Real.log q8)) 297922081947 rfl rfl
                     have q44 := RankCircuits.Tropic.Lin.radd _ _ _ _ q43 _ _ q26 _ _ q39 q42
                     have q45 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q41 100000) _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q44 100000)
                     have q46 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q31 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q37 _ q45)
                     have q47 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 13 (RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2))) 297922081947 rfl rfl
                     have q48 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 14 (Real.log (RankCircuits.Mist.Rule.nat 2)) 297922081947 rfl rfl
                     have q49 := RankCircuits.Mist.Rule.scale_row (Real.log (RankCircuits.Mist.Rule.nat 2)) 100000
                     have q50 := RankCircuits.Tropic.Lin.rscale RankCircuits.Mist.kit q18 (RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2))) (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 13)) q47
                       (Real.log (RankCircuits.Mist.Rule.nat 2)) (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 14)) q48 1 100000 q49
                     have q51 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q18 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 13)) 1)
                       (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 14)) 100000))) q50
                     have q52 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 17 q16 297922081947 rfl rfl
                     have q53 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 15 (RankCircuits.Mist.Rule.scale 69314 q8) 297922081947 rfl rfl
                     have q54 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2))) (RankCircuits.Mist.Rule.scale 69314 q8)
                     have q55 := RankCircuits.Tropic.Lin.radd _ _ _ _ q52 _ _ q53 _ _ q47 q54
                     have q56 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q18 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 17)) (RankCircuits.Tropic.Pack.spot
                       (Nat.pow 297922081947 15))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 13)))) q55
                     have q57 := RankCircuits.Tropic.Lin.rzTimes _ _ _ q56 2148765
                     have q58 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ q18 _ (@RankCircuits.Tropic.Lin.rscale _ q18 _ _ (@RankCircuits.Tropic.spot_intro _ q18 15 _ 297922081947 rfl rfl) q8 _
                       (@RankCircuits.Tropic.spot_intro _ q18 16 q8 297922081947 rfl rfl) 1 69314 (@RankCircuits.Mist.Rule.scale_row q8 69314)) 2148765) _ q57
                     have q59 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q51 31) _ q58
                     have q60 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 18 (RankCircuits.Mist.Rule.scale 69315 q8) 297922081947 rfl rfl
                     have q61 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 16 q8 297922081947 rfl rfl
                     have q62 := RankCircuits.Tropic.Lin.rscale RankCircuits.Mist.kit q18 (RankCircuits.Mist.Rule.scale 69315 q8) (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 18)) q60 q8 (RankCircuits.Tropic.Pack.spot
                       (Nat.pow 297922081947 16)) q61 1 69315 (RankCircuits.Mist.Rule.scale_row q8 69315)
                     have q63 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q18 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 18)) 1)
                       (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 16)) 69315))) q62
                     have q64 := RankCircuits.Tropic.Lin.rzTimes _ _ _ q63 2148734
                     have q65 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 19 q17 297922081947 rfl rfl
                     have q66 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2))) (RankCircuits.Mist.Rule.scale 69315 q8)
                     have q67 := RankCircuits.Tropic.Lin.radd _ _ _ _ q65 _ _ q60 _ _ q47 q66
                     have q68 := RankCircuits.Tropic.Lin.rzTimes RankCircuits.Mist.kit q18 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 19))
                       (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 18))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 13)))) q67 2148734
                     have q69 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 0 (Real.log q3) 297922081947 rfl rfl
                     have q70 := RankCircuits.Mist.Rule.eq_log _ (RankCircuits.Mist.Rule.nat 2) (World.loss_inf F.e 2)
                     have q71 := RankCircuits.Tropic.Lin.req _ _ _ _ q69 _ _ q48 q70
                     have q72 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q71) 100000
                     have q73 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 8 (Real.log q10) 297922081947 rfl rfl
                     have q74 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log (RankCircuits.Mist.Rule.nat 2)) (Real.log q10)
                     have q75 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ q18 20 _ 297922081947 rfl rfl) _ _ q73 _ _ q48 q74
                     have q76 := RankCircuits.Tropic.Lin.rzTimes _ _ _ q75 3200000
                     have q77 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q64 _ q68) _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q76 _ q72)
                     have q78 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q46 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q59 _ q77)
                     have q80 := RankCircuits.Mist.Rule.eq_sign _ (RankCircuits.Mist.Rule.nat 2) true (World.loss_inf F.e 2)
                     have q83 := fun (q79 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q3) => have q81 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q3 true q79 :); have q82 := (@Iff.mp
                       (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q3) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Mist.Rule.nat 2)) q80 q81 :); (RankCircuits.Mist.Rule.pos_nat _ q82 :)
                     have q85 := RankCircuits.Tropic.Op.ltNot RankCircuits.Mist.kit (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (r F)
                     have q88 := fun (q84 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false (r F)) => have q86 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (r F) true q84 :);
                       (@Iff.mp (0 < r F) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (r F)) q85 (@r_pos E F) q86 :)
                     have q89 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q3 (r F) q5 rfl q83 q88
                     have q90 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q7 false (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q89)
                     have q91 := RankCircuits.Tropic.Lin.ofGood _ _ _ q9 _ _ _ q19 q90
                     have q92 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 3)) q91 100000
                     have q94 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit q10 q11 31 rfl
                     have q97 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit (RankCircuits.Mist.Rule.nat 2) q10
                     have q98 := @Iff.mp (2 ≤ s F) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Mist.Rule.nat 2) q10)) q97 (@two E F)
                     have q100 := fun (q93 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q11) => have q95 := (@Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q11)
                       (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q10) q94 q93 :); have q96 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q10 true q95 :); have q99 := (RankCircuits.Mist.Rule.bridge_nn
                       (RankCircuits.Mist.Rule.nat 2) q10 true q98 q96 :); (RankCircuits.Mist.Rule.pos_nat _ q99 :)
                     have q101 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit (r F) q11 q13 (@Eq.refl ℝ q13) q88 q100
                     have q102 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q15 true (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q101)
                     have q103 := RankCircuits.Tropic.Lin.ofGood RankCircuits.Mist.kit q18 true q9 true q15 (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 10)) q38 q102
                     have q104 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 10))) q103 100000
                     have q105 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q92 _ q104
                     have q106 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ (RankCircuits.Tropic.Lin.ofZero _ _ true q9 _ q78) _ q105
                     have q110 := fun (q108 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false (r F)) => @Iff.mp (0 < r F) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (r F)) q85 (@r_pos E F)
                       (RankCircuits.Tropic.Step.sign_cover _ _ q108)
                     have q111 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit q10 q11 16 rfl
                     have q112 := RankCircuits.Tropic.Step.prod_sign _ _ q11 q13 rfl _ false (byContradiction q110) q111
                     have q114 := fun (q107 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q13) => RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit (r F) q11 q13 (@Eq.refl ℝ q13) q88 q100
                       (RankCircuits.Tropic.Step.sign_zero _ _ q112 q107)
                     have q115 := RankCircuits.Mist.Rule.bridge_lr q13 q8 false (@Iff.mp _ _ (@RankCircuits.Tropic.Op.leSub _ q13 q8) (@r_tiny E F)) q114
                     have q116 := RankCircuits.Tropic.Lin.ofGood _ _ true q9 true _ _ q43 q115
                     have q117 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 12))) q116 100000
                     have q120 := fun (q118 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q16) => RankCircuits.Mist.Rule.log_two_lower (RankCircuits.Tropic.Step.sign_cover _ _ q118)
                     have q121 := RankCircuits.Tropic.Lin.ofGood RankCircuits.Mist.kit q18 true q9 false q16 (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 17)) q52 (byContradiction q120)
                     have q122 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 17)) q121 2148765
                     have q123 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q117 _ q122
                     have q124 := RankCircuits.Tropic.Step.sign_cover RankCircuits.Mist.kit q17 RankCircuits.Mist.Rule.log_two_upper
                     have q125 := RankCircuits.Tropic.Lin.ofGood RankCircuits.Mist.kit q18 true q9 true q17 (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 19)) q65 q124
                     have q126 := RankCircuits.Tropic.Lin.times RankCircuits.Mist.kit q18 true q9 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 19))) q125 2148734
                     have q127 := RankCircuits.Mist.Rule.bridge_lr (RankCircuits.Mist.Rule.nat 2) q10 false q98 (RankCircuits.Mist.Rule.pos_nat 0)
                     have q128 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 20 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log (RankCircuits.Mist.Rule.nat 2)) (Real.log q10)) 297922081947 rfl rfl
                     have q129 := RankCircuits.Tropic.Lin.ofGood _ _ true q9 true _ _ q128 q127
                     have q130 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 20))) q129 3200000
                     have q131 := RankCircuits.Tropic.Lin.plus RankCircuits.Mist.kit q18 true q9 (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 19))) 2148734) q126
                       (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 20))) 3200000) q130
                     have q132 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q123 _ q131
                     have q133 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q106 _ q132
                     have q140 := fun (q137 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q8) => have q138 := (RankCircuits.Mist.Rule.bridge_nn q13 q8 true (@Iff.mp _ _ (@RankCircuits.Tropic.Op.leSub _ q13 q8)
                       (@r_tiny E F)) q137 :); (RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit (r F) q11 q13 (@Eq.refl ℝ q13) q88 q100 (RankCircuits.Tropic.Step.sign_zero _ _ q112 q138) :)
                     have q143 := fun (q1 : ¬q3 * r F ≤ 1) => have q136 := (fun (q134 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q5 q8)) => q1 (@Iff.mpr _ _
                       (@RankCircuits.Tropic.Op.leSub _ q5 q8) q134) :); have q141 := (RankCircuits.Mist.Rule.bridge_s q5 q8 false q136 q140 :);
                       (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit q18 true q9 true (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 5)) (@RankCircuits.Tropic.spot_intro _ _ 5 _ 297922081947 rfl rfl)
                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 0)) (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 1))) (RankCircuits.Tropic.Pack.swap
                          (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 2)))) 100000) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 3)) (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 4))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                          (Nat.pow 297922081947 2))))) 100000) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                          (Nat.pow 297922081947 5)) (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 6))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 4))))) 100000)))
                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                          (Nat.pow 297922081947 7)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 8)) 32))) 100000) (RankCircuits.Tropic.Pack.times
                          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 1)) (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 7)))
                          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 9))))) 100000)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus
                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 10)) (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 11))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                          (Nat.pow 297922081947 9)))) 100000) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 12))
                          (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 6))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 11)))) 100000)))) (RankCircuits.Tropic.Pack.plus
                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                          (Nat.pow 297922081947 13)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 14)) 100000)))) 31) (RankCircuits.Tropic.Pack.plus
                          (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 15)) 1) (RankCircuits.Tropic.Pack.swap
                          (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 16)) 69314))) 2148765) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 17)) (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 15))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                          (Nat.pow 297922081947 13))))) 2148765))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                          (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 18)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                          (Nat.pow 297922081947 16)) 69315)))) 2148734) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 19))
                          (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 18))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 13)))) 2148734)) (RankCircuits.Tropic.Pack.plus
                          (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 20)) (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 8)))
                          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 14)))) 3200000) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                          (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 0)) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 14))))) 100000))))) (RankCircuits.Tropic.Pack.plus
                          (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 3)) 100000) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                          (Nat.pow 297922081947 10))) 100000))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                          (Nat.pow 297922081947 12))) 100000) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 17)) 2148765)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 297922081947 19))) 2148734) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                          (Nat.pow 297922081947 20))) 3200000)))) q133 99999 (@RankCircuits.Tropic.checked _ q18 _ 297922081947 rfl rfl) q141 :)
                     exact byContradiction q143)⟩

lemma tiny (P) : (F.disk P).Tiny := F.r_tiny

lemma pole (P Q : Pt) (d : ℕ) [NeZero d] :
    ∃ Z ∈ F.disk Q, UnitGrid d P (shift (-Z) (x E)) ∧ UnitGrid d 0 (shift (-Z) (x E)) := by
  have hx : ∀ᶠ X in cofinite, (x E).Jump X 0 :=
    (generic_ne (jump_x E).ne).mono fun _ => jump_zero_iff.mpr
  have good (P : Pt) : ∀ᶠ Z in (F.disk Q).shell, UnitGrid d P (shift (-Z) (x E)) := by
    unfold UnitGrid
    rw [eventually_all]
    intro t
    simp only [jump_shift]
    have : Tendsto (fun Z => P+t.val + -Z) cofinite cofinite :=
      Function.Injective.tendsto_cofinite (fun _ _ h => by simpa using h)
    exact (this.eventually hx).filter_mono (F.disk Q).generic
  exact ((F.disk Q).near.and ((good P).and (good 0))).exists

def outer := F.s ^ 10 / F.b ^ 2
def inner := F.b ^ 2 / F.s ^ 20

set_option maxHeartbeats 4000000 in
lemma outer_bound (hz : Z ∈ F.disk Q) (hp : F.b / 2 ≤ E.rho F.w (P-Q)) :
    (F.disk P).Holds (shift (-Z) (x E)) F.outer := by
  have far X (hx : X ∈ F.disk P) : F.b ≤ E.rho F.w (X+-Z) * F.s ^ 3 := by
    change E.rho F.w (X-P) < F.r at hx
    change E.rho F.w (Z-Q) < F.r at hz
    rw [show P-Q = (X+-Z) + (Z-Q) - (X-P) by abel] at hp
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Model.rho E.toModel (w F) (X + -Z)
     let q3 := Geo.slack E (w F)
     let q4 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit q3 3
     let q5 := Real.log q2
     let q6 : ℝ := RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q5 (Real.log q4)
     let q7 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q2 q4
     let q8 := Real.log q7
     let q9 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q6 q8
     let q10 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log F.b) q8
     let q11 : ℝ := RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Mist.Rule.nat 2)
     let q12 : ℝ := RankCircuits.Tropic.Op.div RankCircuits.Mist.kit F.b (RankCircuits.Mist.Rule.nat 2)
     let q13 := Real.log q12
     let q14 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log F.b) (Real.log q11)) q13
     let q15 := Model.rho E.toModel (w F) (X + -Z + (Z - Q) - (X - P))
     let q16 := Real.log q15
     let q17 := Model.rho E.toModel (w F) (X + -Z + (Z - Q))
     let q18 := Model.rho E.toModel (w F) (X - P)
     let q19 : ℝ := RankCircuits.Tropic.Op.sup RankCircuits.Mist.kit q17 q18
     let q20 := Real.log q19
     let q21 := Real.log q17
     let q22 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q20 q21
     have q23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q24 := World.loss (w F) 2
     let q25 := Real.log q24
     let q26 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q24 q19
     let q27 := Real.log q26
     let q28 := Model.rho E.toModel (w F) (Z - Q)
     let q29 : ℝ := RankCircuits.Tropic.Op.sup RankCircuits.Mist.kit q2 q28
     let q30 := Real.log q29
     let q31 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q30 q5
     let q32 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q24 q29
     let q33 := Real.log q32
     let q34 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit q3 40
     let q35 : ℝ := RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q34
     let q36 : ℝ := RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log F.b) (Real.log q35)
     let q37 : ℝ := RankCircuits.Tropic.Op.div RankCircuits.Mist.kit F.b q34
     let q38 := Real.log q37
     let q39 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q36 q38
     let q40 := Real.log q18
     let q41 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q38 q40
     let q42 : ℝ := RankCircuits.Tropic.Step.one RankCircuits.Mist.kit
     let q43 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q20 q40
     let q44 := Real.log q28
     let q45 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q38 q44
     let q46 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q30 q44
     let q47 : (RankCircuits.Tropic.Basis RankCircuits.Mist.kit) := { base := 355588639743, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11
                                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h =>
                                                                        Real.log q4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h => q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => q6)
                                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => q9) fun h => q8))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => Real.log F.b) fun h => Real.log q11))
                                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => Real.log (RankCircuits.Mist.Rule.nat 2)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                        RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log F.b) (Real.log q11)))))
                                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q14)
                                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => q13) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q13 q16))
                                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => q16) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log (RankCircuits.Mist.Rule.nat 2)) (Real.log q3)) fun h => q22)))
                                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19
                                                                        (fun h => q20) fun h => q25)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q25 q20)
                                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q25 q20) q27) fun h => q27))))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35
       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q16 q27)
       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25 (fun h => q31) fun h => q30)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q25 q30)
       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q25 q30) q33) fun h => q33)))
       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q21 q33) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h =>
       Real.log q34) fun h => Real.log q35)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => q36) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h => q39) fun h => q38))))
       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 41 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => q41) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h => q40)
       fun h => RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h => RankCircuits.Mist.Rule.scale 69314 q42)
       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => q42) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2)))
       (RankCircuits.Mist.Rule.scale 69314 q42)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 44 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 42 (fun h => RankCircuits.Mist.Rule.scale 69315 q42)
       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 43 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2))) (RankCircuits.Mist.Rule.scale 69315 q42))
       fun h => q43)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 45 (fun h => q45) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 46 (fun h => q44) fun h => q46))))) }
     have q48 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 0 (Real.log q4) 355588639743 rfl rfl
     have q49 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 1 (Real.log q3) 355588639743 rfl rfl
     have q50 := RankCircuits.Tropic.Lin.rscale _ _ _ _ q48 _ _ q49 _ _ (RankCircuits.Mist.Rule.log_pow q3 3)
     have q51 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 2 q5 355588639743 rfl rfl
     have q52 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 3 q6 355588639743 rfl rfl
     have q53 := RankCircuits.Tropic.Lin.radd _ _ _ _ q51 _ _ q48 _ _ q52 rfl
     have q54 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q50 _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q53)
     have q55 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 4 q9 355588639743 rfl rfl
     have q56 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 5 q8 355588639743 rfl rfl
     have q57 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q6 q8
     have q58 := RankCircuits.Tropic.Lin.radd RankCircuits.Mist.kit q47 q9 (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 4)) q55 q8 (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 5)) q56 q6 (RankCircuits.Tropic.Pack.spot
       (Nat.pow 355588639743 3)) q52 q57
     have q59 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 6 q10 355588639743 rfl rfl
     have q60 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 7 (Real.log F.b) 355588639743 rfl rfl
     have q61 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log F.b) q8
     have q62 := RankCircuits.Tropic.Lin.radd _ _ _ _ q59 _ _ q56 _ _ q60 q61
     have q63 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q58 _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q62)
     have q64 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 8 (Real.log q11) 355588639743 rfl rfl
     have q65 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 9 (Real.log (RankCircuits.Mist.Rule.nat 2)) 355588639743 rfl rfl
     have q66 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 10 (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) 355588639743 rfl rfl
     have q67 := RankCircuits.Mist.Rule.log_inv (RankCircuits.Mist.Rule.nat 2)
     have q68 := RankCircuits.Tropic.Lin.radd _ _ _ _ q64 _ _ q65 _ _ q66 q67
     have q69 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q68 _ (@RankCircuits.Tropic.Lin.rzNeg _ q47 _ (@RankCircuits.Tropic.Lin.radd _ q47 _ _ q60 _ _ q64 _ _ (@RankCircuits.Tropic.spot_intro _ q47 11 _ 355588639743 rfl rfl) rfl))
     have q70 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 15 q16 355588639743 rfl rfl
     have q71 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 13 q13 355588639743 rfl rfl
     have q72 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q13 q16
     have q73 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 14 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q13 q16) 355588639743 rfl rfl
     have q74 := RankCircuits.Tropic.Lin.radd _ _ _ _ q73 _ _ q70 _ _ q71 q72
     have q75 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log (RankCircuits.Mist.Rule.nat 2)) (Real.log q3)
     have q76 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ q47 16 _ 355588639743 rfl rfl) _ _ q49 _ _ q65 q75
     have q77 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q74 _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q76 3)
     have q78 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 12 q14 355588639743 rfl rfl
     have q79 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 11 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log F.b) (Real.log q11)) 355588639743 rfl rfl
     have q80 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log F.b) (Real.log q11)) q13
     have q81 := RankCircuits.Tropic.Lin.radd _ _ _ _ q78 _ _ q71 _ _ q79 q80
     have q82 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q69 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q81 _ q77)
     have q83 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q54 _ q63) _ q82
     have q84 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 23 q27 355588639743 rfl rfl
     have q85 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 22 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q25 q20) q27) 355588639743 rfl rfl
     have q86 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 21 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q25 q20) 355588639743 rfl rfl
     have q87 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q25 q20) q27
     have q88 := RankCircuits.Tropic.Lin.radd _ _ _ _ q85 _ _ q84 _ _ q86 q87
     have q89 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q16 q27
     have q90 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 24 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q16 q27) 355588639743 rfl rfl
     have q91 := RankCircuits.Tropic.Lin.radd _ _ _ _ q90 _ _ q84 _ _ q70 q89
     have q92 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q88) _ q91
     have q93 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 17 q22 355588639743 rfl rfl
     have q94 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 18 q21 355588639743 rfl rfl
     have q95 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 19 q20 355588639743 rfl rfl
     have q96 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q20 q21
     have q97 := RankCircuits.Tropic.Lin.radd RankCircuits.Mist.kit q47 q22 (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 17)) q93 q21 (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 18)) q94 q20 (RankCircuits.Tropic.Pack.spot
       (Nat.pow 355588639743 19)) q95 q96
     have q98 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 20 q25 355588639743 rfl rfl
     have q99 := RankCircuits.Tropic.Lin.radd _ _ _ _ q98 _ _ q95 _ _ q86 rfl
     have q100 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q97 _ q99) _ q92
     have q101 := RankCircuits.Mist.Rule.eq_log _ (RankCircuits.Mist.Rule.nat 2) (World.loss_inf F.e 2)
     have q102 := RankCircuits.Tropic.Lin.req _ _ _ _ q98 _ _ q65 q101
     have q103 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q102) 2
     have q104 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 25 q31 355588639743 rfl rfl
     have q105 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 26 q30 355588639743 rfl rfl
     have q106 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q30 q5
     have q107 := RankCircuits.Tropic.Lin.radd RankCircuits.Mist.kit q47 q31 (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 25)) q104 q5 (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 2)) q51 q30 (RankCircuits.Tropic.Pack.spot
       (Nat.pow 355588639743 26)) q105 q106
     have q108 := RankCircuits.Tropic.Lin.rzPlus RankCircuits.Mist.kit q47 (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 20))
       (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 9))))) 2) q103 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 25))
       (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 2))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 26)))) q107
     have q109 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 29 q33 355588639743 rfl rfl
     have q110 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 28 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q25 q30) q33) 355588639743 rfl rfl
     have q111 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 27 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q25 q30) 355588639743 rfl rfl
     have q112 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q25 q30) q33
     have q113 := RankCircuits.Tropic.Lin.radd _ _ _ _ q110 _ _ q109 _ _ q111 q112
     have q114 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q21 q33
     have q115 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 30 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q21 q33) 355588639743 rfl rfl
     have q116 := RankCircuits.Tropic.Lin.radd _ _ _ _ q115 _ _ q109 _ _ q94 q114
     have q117 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q113) _ q116
     have q118 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.radd _ q47 q25 _ q98 q30 _ q105 _ _ (@RankCircuits.Tropic.spot_intro _ q47 27 _ 355588639743 rfl rfl) rfl) _ q117
     have q119 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q100 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q108 _ q118)
     have q120 := RankCircuits.Tropic.Lin.ofZero _ _ true q10 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q83 _ q119)
     have q121 := @Eq.refl ℝ (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
     have q122 := RankCircuits.Tropic.Lin.ofGood _ _ _ q10 _ _ _ q66 (RankCircuits.Tropic.Step.of_zero _ _ false q121)
     have q124 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit F.b (RankCircuits.Mist.Rule.nat 2)
     let q127 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q37 q28
     have q128 := RankCircuits.Tropic.Op.ltNot RankCircuits.Mist.kit q28 q37
     have q129 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q37 q28
     have q131 := fun (q126 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q127) => have q130 := (@Iff.mpr _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q127) q129 q126 :); (@Iff.mp (q28 < r F) _ q128 hz q130 :)
     have q132 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit F.b q34
     have q136 := fun (q125 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false F.b) => have q133 := (RankCircuits.Tropic.Step.prod_left RankCircuits.Mist.kit F.b q35 q37 q132 q125 :);
       have q134 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q37 true q133 :); (RankCircuits.Mist.Rule.bridge_pn q37 q28 false q131 (@And.left _ _ (@Model.rho_basic _ _ _)) q134 :)
     have q138 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit (RankCircuits.Mist.Rule.nat 2) q11 rfl false false
     have q141 := fun (q137 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q11) => have q139 := (RankCircuits.Mist.Rule.log_z _ (Iff.mp q138 q137) :); have q140 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit
       (Real.log (RankCircuits.Mist.Rule.nat 2)) true q139 :); (RankCircuits.Mist.Rule.log_pos_nat _ q140 :)
     have q143 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q34 q35 (@Eq.refl ℝ q35) true false
     have q144 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit q3 q34 20 rfl
     have q147 := fun (q142 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false F.b) => have q145 := (RankCircuits.Tropic.Step.prod_sign _ F.b _ q37 q132 true _ (RankCircuits.Tropic.Step.sign_cover _ _ q142) (Iff.mpr q143 q144) :);
       (RankCircuits.Mist.Rule.bridge_pn q37 q28 false q131 (@And.left _ _ (@Model.rho_basic _ _ _)) q145 :)
     have q149 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit (RankCircuits.Mist.Rule.nat 2) q11 rfl true true
     have q151 := fun (q148 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q11) => have q150 := (Iff.mp q149 (RankCircuits.Tropic.Step.sign_cover _ _ q148) :); (RankCircuits.Mist.Rule.pos_nat _ q150 :)
     have q152 := RankCircuits.Tropic.Step.prod_sign _ _ _ q12 q124 _ _ (byContradiction q147) (byContradiction q151)
     have q154 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 36 q41 355588639743 rfl rfl
     have q155 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ q47 _ (@RankCircuits.Tropic.Lin.radd _ q47 _ _ (@RankCircuits.Tropic.spot_intro _ q47 32 _ 355588639743 rfl rfl) _ _
       (@RankCircuits.Tropic.spot_intro _ q47 31 _ 355588639743 rfl rfl) _ _ q66 (@RankCircuits.Mist.Rule.log_inv q34))) 50000
     have q156 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ q47 _ (@RankCircuits.Tropic.Lin.rscale _ q47 _ _ (@RankCircuits.Tropic.spot_intro _ q47 31 _ 355588639743 rfl rfl) _ _ q49 1 40
       (@RankCircuits.Mist.Rule.log_pow q3 40)) 50000) _ q155
     have q157 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 34 q39 355588639743 rfl rfl
     have q158 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 35 q38 355588639743 rfl rfl
     have q159 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 33 q36 355588639743 rfl rfl
     have q160 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q36 q38
     have q161 := RankCircuits.Tropic.Lin.radd RankCircuits.Mist.kit q47 q39 (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 34)) q157 q38 (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 35)) q158 q36
       (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 33)) q159 q160
     have q162 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q47 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 34)) (RankCircuits.Tropic.Pack.spot
       (Nat.pow 355588639743 35))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 33)))) q161
     have q163 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 37 q40 355588639743 rfl rfl
     have q164 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q38 q40
     have q165 := RankCircuits.Tropic.Lin.radd RankCircuits.Mist.kit q47 q41 (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 36)) q154 q40 (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 37)) q163 q38
       (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 35)) q158 q164
     have q166 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q47 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 36)) (RankCircuits.Tropic.Pack.spot
       (Nat.pow 355588639743 37))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 35)))) q165
     have q167 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q162 50000) _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q166 50000)
     have q168 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ q47 _ (@RankCircuits.Tropic.Lin.radd _ q47 _ _ q60 _ _ (@RankCircuits.Tropic.spot_intro _ q47 32 _ 355588639743 rfl rfl) q36 _
       (@RankCircuits.Tropic.spot_intro _ q47 33 q36 355588639743 rfl rfl) rfl) 50000) _ q167
     have q169 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ q47 _ (@RankCircuits.Tropic.Lin.rscale _ q47 _ _ (@RankCircuits.Tropic.spot_intro _ q47 38 _ 355588639743 rfl rfl) _ _ q65 1 100000
       (@RankCircuits.Mist.Rule.scale_row _ 100000))) 19
     have q170 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q169 _ (@RankCircuits.Tropic.Lin.rzTimes _ q47 _ (@RankCircuits.Tropic.Lin.rscale _ q47 _ _ (@RankCircuits.Tropic.spot_intro _ q47 39 _ 355588639743 rfl rfl) q42 _
       (@RankCircuits.Tropic.spot_intro _ q47 40 q42 355588639743 rfl rfl) 1 69314 (@RankCircuits.Mist.Rule.scale_row q42 69314)) 1316985)
     have q171 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 39 (RankCircuits.Mist.Rule.scale 69314 q42) 355588639743 rfl rfl
     have q172 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 38 (RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2))) 355588639743 rfl rfl
     have q173 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2))) (RankCircuits.Mist.Rule.scale 69314 q42)
     have q174 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ q47 41 _ 355588639743 rfl rfl) _ _ q171 _ _ q172 q173
     have q175 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q174) 1316985
     have q176 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ q47 _ (@RankCircuits.Tropic.Lin.rscale _ q47 _ _ (@RankCircuits.Tropic.spot_intro _ q47 42 _ 355588639743 rfl rfl) q42 _
       (@RankCircuits.Tropic.spot_intro _ q47 40 q42 355588639743 rfl rfl) 1 69315 (@RankCircuits.Mist.Rule.scale_row q42 69315))) 1316966
     have q177 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 42 (RankCircuits.Mist.Rule.scale 69315 q42) 355588639743 rfl rfl
     have q178 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2))) (RankCircuits.Mist.Rule.scale 69315 q42)
     have q179 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ q47 43 _ 355588639743 rfl rfl) _ _ q177 _ _ q172 q178
     have q180 := RankCircuits.Tropic.Lin.rzTimes _ _ _ q179 1316966
     have q181 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q175 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q176 _ q180)
     have q182 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q156 _ q168) _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q170 _ q181)
     have q183 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ q47 _ q68 50000) _ (@RankCircuits.Tropic.Lin.rzTimes _ q47 _ (@RankCircuits.Tropic.Lin.rzNeg _ q47 _
       (@RankCircuits.Tropic.Lin.radd _ q47 _ _ q60 _ _ q64 _ _ q79 rfl)) 50000)
     have q184 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q183 _ (@RankCircuits.Tropic.Lin.rzPlus _ q47 _ (@RankCircuits.Tropic.Lin.rzTimes _ q47 _ q81 50000) _ (@RankCircuits.Tropic.Lin.rzPlus _ q47 _
       (@RankCircuits.Tropic.Lin.rzTimes _ q47 _ q74 50000) _ (@RankCircuits.Tropic.Lin.rzTimes _ q47 _ q76 2000000)))
     have q185 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 44 q43 355588639743 rfl rfl
     have q186 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q20 q40
     have q187 := RankCircuits.Tropic.Lin.radd RankCircuits.Mist.kit q47 q43 (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 44)) q185 q40 (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 37)) q163 q20
       (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 19)) q95 q186
     have q188 := RankCircuits.Tropic.Lin.rzTimes RankCircuits.Mist.kit q47 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 44)) (RankCircuits.Tropic.Pack.spot
       (Nat.pow 355588639743 37))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 19)))) q187 50000
     have q189 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q188 _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q99 50000)
     have q190 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q189 _ (@RankCircuits.Tropic.Lin.rzPlus _ q47 _ (@RankCircuits.Tropic.Lin.rzTimes _ q47 _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q88) 50000) _ (@RankCircuits.Tropic.Lin.rzPlus _ q47 _
       (@RankCircuits.Tropic.Lin.rzTimes _ q47 _ q91 50000) _ (@RankCircuits.Tropic.Lin.rzTimes _ q47 _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q102) 50000)))
     have q191 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q182 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q184 _ q190)
     have q192 := RankCircuits.Tropic.Lin.ofZero _ _ true q41 _ q191
     have q196 := fun (q193 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q37) => have q194 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q37 true q193 :);
       (RankCircuits.Mist.Rule.bridge_pn q37 q28 false q131 (@And.left _ _ (@Model.rho_basic _ _ _)) q194 :)
     have q197 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q39 false (RankCircuits.Mist.Rule.log_mul _ _ _ q132 q196)
     have q198 := RankCircuits.Tropic.Lin.ofGood _ _ _ q41 _ _ _ q157 q197
     have q199 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 34)) q198 50000
     have q200 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q192 _ q199
     have q203 := fun (q201 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2)))
       (RankCircuits.Mist.Rule.scale 69314 q42))) => RankCircuits.Mist.Rule.log_two_lower (@RankCircuits.Tropic.Step.sign_cover _ _ q201)
     have q204 := RankCircuits.Tropic.Lin.ofGood _ _ _ q41 _ _ _ (@RankCircuits.Tropic.spot_intro _ q47 41 _ 355588639743 rfl rfl) (byContradiction q203)
     have q205 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 41)) q204 1316985
     have q206 := RankCircuits.Tropic.Lin.ofGood _ _ true q41 true _ _ (@RankCircuits.Tropic.spot_intro _ q47 43 _ 355588639743 rfl rfl) (@RankCircuits.Tropic.Step.sign_cover _ _ RankCircuits.Mist.Rule.log_two_upper)
     have q207 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 43))) q206 1316966
     have q208 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit F.b q11 q12 q124 q136 q141
     have q209 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q14 true (RankCircuits.Mist.Rule.log_mul _ _ _ q124 q208)
     have q210 := RankCircuits.Tropic.Lin.ofGood RankCircuits.Mist.kit q47 true q41 true q14 (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 12)) q78 q209
     have q211 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 12))) q210 50000
     have q212 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q207 _ q211
     have q213 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q205 _ q212
     have q214 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q200 _ q213
     have q217 := fun (q215 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q12) => RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit F.b q11 q12 q124 q136 q141 (RankCircuits.Tropic.Step.sign_zero _ _ q152 q215)
     have q218 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q12 q15
     have q219 := @Iff.mp (F.b / 2 ≤ q15) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q12 q15)) q218 hp
     have q220 := RankCircuits.Mist.Rule.bridge_lr q12 q15 false q219 q217
     have q221 := RankCircuits.Tropic.Lin.ofGood _ _ true q41 true _ _ q73 q220
     have q222 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 14))) q221 50000
     have q223 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit (RankCircuits.Mist.Rule.nat 2) q3
     have q224 := @Iff.mp (2 ≤ s F) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Mist.Rule.nat 2) q3)) q223 (@two E F)
     have q225 := RankCircuits.Mist.Rule.bridge_lr (RankCircuits.Mist.Rule.nat 2) q3 false q224 (RankCircuits.Mist.Rule.pos_nat 0)
     have q226 := RankCircuits.Tropic.Lin.ofGood _ _ true q41 true _ _ (@RankCircuits.Tropic.spot_intro _ q47 16 _ 355588639743 rfl rfl) q225
     have q227 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 16))) q226 2000000
     have q228 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q222 _ q227
     have q234 := RankCircuits.Mist.Rule.eq_sign _ (RankCircuits.Mist.Rule.nat 2) true (World.loss_inf F.e 2)
     have q237 := fun (q233 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q24) => have q235 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q24 true q233 :); have q236 := (@Iff.mp
       (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q24) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Mist.Rule.nat 2)) q234 q235 :); (RankCircuits.Mist.Rule.pos_nat _ q236 :)
     have q240 := RankCircuits.Mist.Rule.eq_sign _ (RankCircuits.Mist.Rule.nat 2) false (World.loss_inf F.e 2)
     have q241 := @Iff.mpr (RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q24) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true false (RankCircuits.Mist.Rule.nat 2)) q240 (@Iff.mp _ _
       (@RankCircuits.Tropic.Step.inv_good _ _ q11 rfl _ _) (byContradiction q151))
     have q243 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q15 q26
     have q244 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q15 q26)) q243 (@And.left _ _ (@Model.rho_sub_rules _ _ _ _))
     have q248 := fun (q238 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q19) => have q239 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q19 true q238 :);
       have q242 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q26 (@Eq.refl ℝ q26) _ _ q241 q239 :); have q245 := (RankCircuits.Mist.Rule.bridge_nn q15 q26 true q244 q242 :);
       have q246 := (RankCircuits.Mist.Rule.bridge_nn q12 q15 true q219 q245 :); (RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit F.b q11 q12 q124 q136 q141 (RankCircuits.Tropic.Step.sign_zero _ _ q152 q246) :)
     have q249 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q24 q19 q26 rfl q237 q248
     have q250 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q25 q20) q27) false (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q249)
     have q251 := RankCircuits.Tropic.Lin.ofGood _ _ _ q41 _ _ _ q85 q250
     have q252 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 22)) q251 50000
     have q256 := fun (q253 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q15) => have q254 := (RankCircuits.Mist.Rule.bridge_nn q12 q15 true q219 q253 :);
       (RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit F.b q11 q12 q124 q136 q141 (RankCircuits.Tropic.Step.sign_zero _ _ q152 q254) :)
     have q257 := RankCircuits.Mist.Rule.bridge_lr q15 q26 false q244 q256
     have q258 := RankCircuits.Tropic.Lin.ofGood _ _ true q41 true _ _ q90 q257
     have q259 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 24))) q258 50000
     have q260 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q252 _ q259
     let q265 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q37 q18
     have q266 := RankCircuits.Tropic.Op.ltNot RankCircuits.Mist.kit q18 q37
     have q267 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q37 q18
     have q269 := fun (q264 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q265) => have q268 := (@Iff.mpr _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q265) q267 q264 :); (@Iff.mp (q18 < r F) _ q266 hx q268 :)
     have q279 := fun (q153 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit false false (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q19 q17)) => have q229 := (RankCircuits.Tropic.Op.maxComp RankCircuits.Mist.kit q17 q18 q153 :);
       have q230 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q43 true (RankCircuits.Mist.Rule.bridge_eq _ _ q229) :); have q231 := (RankCircuits.Tropic.Lin.ofGood RankCircuits.Mist.kit q47 true q41 true q43
       (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 44)) q185 q230 :); have q232 := (RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 44))) q231 50000 :);
       have q261 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q232 _ q260 :); have q262 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q228 _ q261 :); have q263 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q214 _ q262 :); have q276 := (fun
       (q270 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q18) => have q271 := (RankCircuits.Mist.Rule.bridge_nn q19 q18 true (RankCircuits.Tropic.Step.of_zero _ _ true q229) q270 :);
       have q272 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q24 q19 q26 (@Eq.refl ℝ q26) false true q241 q271 :); have q273 := (RankCircuits.Mist.Rule.bridge_nn q15 q26 true q244 q272 :);
       have q274 := (RankCircuits.Mist.Rule.bridge_nn q12 q15 true q219 q273 :); (RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit F.b q11 q12 q124 q136 q141 (RankCircuits.Tropic.Step.sign_zero _ _ q152 q274) :) :);
       have q277 := (RankCircuits.Mist.Rule.bridge_s q37 q18 false q269 q276 :); (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit q47 true q41 true (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 36)) q154
                                                                                    (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                    (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                                                                                    (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 31)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                                                                                    (Nat.pow 355588639743 1)) 40))) 50000) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                                                                                    (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 32)) (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 31)))
                                                                                    (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 10))))) 50000)) (RankCircuits.Tropic.Pack.plus
                                                                                    (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 7))
                                                                                    (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 32))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 33)))) 50000)
                                                                                    (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                    (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 34)) (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 35))) (RankCircuits.Tropic.Pack.swap
                                                                                    (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 33))))) 50000) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                                                                                    (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 36)) (RankCircuits.Tropic.Pack.spot
                                                                                    (Nat.pow 355588639743 37))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 35))))) 50000))))
                                                                                    (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                                                                                    (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 38)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times
                                                                                    (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 9)) 100000)))) 19) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus
                                                                                    (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 39)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times
                                                                                    (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 40)) 69314))) 1316985)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                                                                                    (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 41))
                                                                                    (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 39))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                    (Nat.pow 355588639743 38))))) 1316985) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                                                                                    (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 42)) 1) (RankCircuits.Tropic.Pack.swap
                                                                                    (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 40)) 69315)))) 1316966) (RankCircuits.Tropic.Pack.times
                                                                                    (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 43)) (RankCircuits.Tropic.Pack.spot
                                                                                    (Nat.pow 355588639743 42))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 38)))) 1316966)))))
                                                                                    (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus
                                                                                    (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 8)) (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 9)))
                                                                                    (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 10)))) 50000) (RankCircuits.Tropic.Pack.times
                                                                                    (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 7))
                                                                                    (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 8))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                    (Nat.pow 355588639743 11))))) 50000)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus
                                                                                    (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 12)) (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 13)))
                                                                                    (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 11)))) 50000) (RankCircuits.Tropic.Pack.plus
                                                                                    (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 14))
                                                                                    (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 15))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 13)))) 50000)
                                                                                    (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 16))
                                                                                    (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 1))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                    (Nat.pow 355588639743 9)))) 2000000)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                                                                                    (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 44)) (RankCircuits.Tropic.Pack.spot
                                                                                    (Nat.pow 355588639743 37))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 19)))) 50000)
                                                                                    (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 20))
                                                                                    (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 19))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                    (Nat.pow 355588639743 21)))) 50000)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                                                                                    (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 22)) (RankCircuits.Tropic.Pack.spot
                                                                                    (Nat.pow 355588639743 23))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 21))))) 50000)
                                                                                    (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                                                                                    (Nat.pow 355588639743 24)) (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 23))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                    (Nat.pow 355588639743 15)))) 50000) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                                                                                    (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 20)) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                    (Nat.pow 355588639743 9))))) 50000)))))) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 34)) 50000))
                                                                                    (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 41)) 1316985)
                                                                                    (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                    (Nat.pow 355588639743 43))) 1316966) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                    (Nat.pow 355588639743 12))) 50000)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                                                                                    (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 14))) 50000) (RankCircuits.Tropic.Pack.times
                                                                                    (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 16))) 2000000)) (RankCircuits.Tropic.Pack.plus
                                                                                    (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 44))) 50000)
                                                                                    (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 22)) 50000)
                                                                                    (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 24))) 50000))))) q263 49999
                                                                                    (@RankCircuits.Tropic.checked _ q47 _ 355588639743 rfl rfl) q277 :)
     have q280 := RankCircuits.Tropic.Step.of_zero _ _ true (byContradiction q279)
     have q282 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 45 q45 355588639743 rfl rfl
     have q283 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ q47 _ (@RankCircuits.Tropic.Lin.radd _ q47 _ _ (@RankCircuits.Tropic.spot_intro _ q47 32 _ 355588639743 rfl rfl) _ _
       (@RankCircuits.Tropic.spot_intro _ q47 31 _ 355588639743 rfl rfl) _ _ q66 (@RankCircuits.Mist.Rule.log_inv q34))) 100000
     have q284 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q283 _ (@RankCircuits.Tropic.Lin.rzTimes _ q47 _ (@RankCircuits.Tropic.Lin.radd _ q47 _ _ q60 _ _
       (@RankCircuits.Tropic.spot_intro _ q47 32 _ 355588639743 rfl rfl) q36 _ q159 rfl) 100000)
     have q285 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ q47 _ (@RankCircuits.Tropic.Lin.rscale _ q47 _ _ (@RankCircuits.Tropic.spot_intro _ q47 31 _ 355588639743 rfl rfl) _ _ q49 1 40
       (@RankCircuits.Mist.Rule.log_pow q3 40)) 100000) _ q284
     have q286 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 46 q44 355588639743 rfl rfl
     have q287 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q38 q44
     have q288 := RankCircuits.Tropic.Lin.radd RankCircuits.Mist.kit q47 q45 (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 45)) q282 q44 (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 46)) q286 q38
       (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 35)) q158 q287
     have q289 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q47 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 45)) (RankCircuits.Tropic.Pack.spot
       (Nat.pow 355588639743 46))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 35)))) q288
     have q290 := RankCircuits.Tropic.Lin.rzTimes _ _ _ q289 100000
     have q291 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ q47 _ (@RankCircuits.Tropic.Lin.rscale _ q47 _ _ q172 _ _ q65 1 100000 (@RankCircuits.Mist.Rule.scale_row _ 100000))) 37
     have q292 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ q47 _ q162 100000) _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q290 _ q291)
     have q293 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ q47 _ (@RankCircuits.Tropic.Lin.rscale _ q47 _ _ q177 q42 _ (@RankCircuits.Tropic.spot_intro _ q47 40 q42 355588639743 rfl rfl) 1 69315
       (@RankCircuits.Mist.Rule.scale_row q42 69315))) 2564618
     have q294 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ q47 _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q174) 2564655) _ q293
     have q295 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ q47 _ (@RankCircuits.Tropic.Lin.rscale _ q47 _ _ q171 q42 _ (@RankCircuits.Tropic.spot_intro _ q47 40 q42 355588639743 rfl rfl) 1 69314
       (@RankCircuits.Mist.Rule.scale_row q42 69314)) 2564655) _ q294
     have q296 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ q47 _ q68 100000) _ (@RankCircuits.Tropic.Lin.rzTimes _ q47 _ (@RankCircuits.Tropic.Lin.rzNeg _ q47 _
       (@RankCircuits.Tropic.Lin.radd _ q47 _ _ q60 _ _ q64 _ _ q79 rfl)) 100000)
     have q297 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ q47 _ q179 2564618) _ q296
     have q298 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q285 _ q292) _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q295 _ q297)
     have q299 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzPlus _ q47 _ (@RankCircuits.Tropic.Lin.rzTimes _ q47 _ q81 100000) _ (@RankCircuits.Tropic.Lin.rzPlus _ q47 _
       (@RankCircuits.Tropic.Lin.rzTimes _ q47 _ q74 100000) _ (@RankCircuits.Tropic.Lin.rzTimes _ q47 _ q76 4000000))) _ (@RankCircuits.Tropic.Lin.rzPlus _ q47 _ (@RankCircuits.Tropic.Lin.rzTimes _ q47 _ q97 100000) _
       (@RankCircuits.Tropic.Lin.rzPlus _ q47 _ (@RankCircuits.Tropic.Lin.rzTimes _ q47 _ q99 100000) _ (@RankCircuits.Tropic.Lin.rzTimes _ q47 _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q88) 100000)))
     have q300 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q102) 200000
     have q301 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q47 47 q46 355588639743 rfl rfl
     have q302 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q30 q44
     have q303 := RankCircuits.Tropic.Lin.radd RankCircuits.Mist.kit q47 q46 (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 47)) q301 q44 (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 46)) q286 q30
       (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 26)) q105 q302
     have q304 := RankCircuits.Tropic.Lin.rzTimes RankCircuits.Mist.kit q47 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 47)) (RankCircuits.Tropic.Pack.spot
       (Nat.pow 355588639743 46))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 26)))) q303 100000
     have q305 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ q47 _ q91 100000) _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q300 _ q304)
     have q306 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q305 _ (@RankCircuits.Tropic.Lin.rzPlus _ q47 _ (@RankCircuits.Tropic.Lin.rzTimes _ q47 _ (@RankCircuits.Tropic.Lin.radd _ q47 q25 _ q98 q30 _ q105 _ _ q111 rfl) 100000) _
       (@RankCircuits.Tropic.Lin.rzPlus _ q47 _ (@RankCircuits.Tropic.Lin.rzTimes _ q47 _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q113) 100000) _ (@RankCircuits.Tropic.Lin.rzTimes _ q47 _ q116 100000)))
     have q307 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q298 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q299 _ q306)
     have q308 := RankCircuits.Tropic.Lin.ofZero _ _ true q45 _ q307
     have q309 := RankCircuits.Tropic.Lin.ofGood _ _ _ q45 _ _ _ q157 q197
     have q310 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 34)) q309 100000
     have q311 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 41)) (@RankCircuits.Tropic.Lin.ofGood _ q47 _ q45 _ _ _ (@RankCircuits.Tropic.spot_intro _ q47 41 _ 355588639743 rfl rfl)
       (byContradiction q203)) 2564655
     have q312 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q310 _ q311
     have q313 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q308 _ q312
     have q314 := RankCircuits.Tropic.Lin.ofGood _ _ true q45 true _ _ (@RankCircuits.Tropic.spot_intro _ q47 43 _ 355588639743 rfl rfl) (@RankCircuits.Tropic.Step.sign_cover _ _ RankCircuits.Mist.Rule.log_two_upper)
     have q315 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 43))) q314 2564618
     have q316 := RankCircuits.Tropic.Lin.ofGood _ _ _ q45 _ _ _ q78 q209
     have q317 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 12))) q316 100000
     have q318 := RankCircuits.Tropic.Lin.ofGood _ _ true q45 true _ _ q73 q220
     have q319 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 14))) q318 100000
     have q320 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q317 _ q319
     have q321 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q315 _ q320
     have q322 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q313 _ q321
     have q323 := RankCircuits.Tropic.Lin.ofGood _ _ true q45 true _ _ (@RankCircuits.Tropic.spot_intro _ q47 16 _ 355588639743 rfl rfl) q225
     have q324 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 16))) q323 4000000
     have q325 := RankCircuits.Mist.Rule.bridge_eq _ _ (byContradiction q279)
     have q326 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q22 true q325
     have q327 := RankCircuits.Tropic.Lin.ofGood RankCircuits.Mist.kit q47 true q45 true q22 (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 17)) q93 q326
     have q328 := RankCircuits.Tropic.Lin.times RankCircuits.Mist.kit q47 true q45 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 17))) q327 100000
     have q329 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 22)) (@RankCircuits.Tropic.Lin.ofGood _ q47 _ q45 _ _ _ q85 q250) 100000
     have q330 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q328 _ q329
     have q331 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q324 _ q330
     have q332 := RankCircuits.Tropic.Lin.ofGood _ _ true q45 true _ _ q90 q257
     have q333 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 24))) q332 100000
     have q342 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q17 q32
     have q343 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q17 q32)) q342 (@And.left _ _ (@Model.rho_add_rules _ _ _ _))
     have q350 := fun (q339 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q29) => have q340 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q29 true q339 :);
       have q341 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q32 rfl _ _ q241 q340 :); have q344 := (RankCircuits.Mist.Rule.bridge_nn q17 q32 true q343 q341 :); have q345 := (RankCircuits.Mist.Rule.bridge_nn q19 q17 true q280 q344 :);
       have q346 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q24 q19 q26 (@Eq.refl ℝ q26) false true q241 q345 :); have q347 := (RankCircuits.Mist.Rule.bridge_nn q15 q26 true q244 q346 :);
       have q348 := (RankCircuits.Mist.Rule.bridge_nn q12 q15 true q219 q347 :); (RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit F.b q11 q12 q124 q136 q141 (RankCircuits.Tropic.Step.sign_zero _ _ q152 q348) :)
     have q351 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q24 q29 q32 rfl q237 q350
     have q352 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q25 q30) q33) false (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q351)
     have q353 := RankCircuits.Tropic.Lin.ofGood _ _ _ q45 _ _ _ q110 q352
     have q354 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 28)) q353 100000
     have q361 := fun (q355 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q17) => have q356 := (RankCircuits.Mist.Rule.bridge_nn q19 q17 true q280 q355 :);
       have q357 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q24 q19 q26 (@Eq.refl ℝ q26) false true q241 q356 :); have q358 := (RankCircuits.Mist.Rule.bridge_nn q15 q26 true q244 q357 :);
       have q359 := (RankCircuits.Mist.Rule.bridge_nn q12 q15 true q219 q358 :); (RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit F.b q11 q12 q124 q136 q141 (RankCircuits.Tropic.Step.sign_zero _ _ q152 q359) :)
     have q362 := RankCircuits.Mist.Rule.bridge_lr q17 q32 false q343 q361
     have q363 := RankCircuits.Tropic.Lin.ofGood _ _ true q45 true _ _ q115 q362
     have q364 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 30))) q363 100000
     have q365 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q354 _ q364
     have q381 := fun (q281 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit false false (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q29 q2)) => have q334 := (RankCircuits.Tropic.Op.maxComp RankCircuits.Mist.kit q2 q28 q281 :);
       have q335 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q46 true (RankCircuits.Mist.Rule.bridge_eq _ _ q334) :); have q336 := (RankCircuits.Tropic.Lin.ofGood RankCircuits.Mist.kit q47 true q45 true q46
       (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 47)) q301 q335 :); have q337 := (RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 47))) q336 100000 :);
       have q338 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q333 _ q337 :); have q366 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q338 _ q365 :); have q367 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q331 _ q366 :);
       have q368 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q322 _ q367 :); have q378 := (fun (q369 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q28) => have q370 := (RankCircuits.Mist.Rule.bridge_nn q29 q28 true
       (RankCircuits.Tropic.Step.of_zero _ _ true q334) q369 :); have q371 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q24 q29 q32 (@Eq.refl ℝ q32) false true q241 q370 :);
       have q372 := (RankCircuits.Mist.Rule.bridge_nn q17 q32 true q343 q371 :); have q373 := (RankCircuits.Mist.Rule.bridge_nn q19 q17 true q280 q372 :); have q374 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q24 q19 q26
       (@Eq.refl ℝ q26) false true q241 q373 :); have q375 := (RankCircuits.Mist.Rule.bridge_nn q15 q26 true q244 q374 :); have q376 := (RankCircuits.Mist.Rule.bridge_nn q12 q15 true q219 q375 :);
       (RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit F.b q11 q12 q124 q136 q141 (RankCircuits.Tropic.Step.sign_zero _ _ q152 q376) :) :); have q379 := (RankCircuits.Mist.Rule.bridge_s q37 q28 false q131 q378 :);
       (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit q47 true q45 true (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 45)) q282 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
          (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 31)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 1)) 40))) 100000) (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 32)) (RankCircuits.Tropic.Pack.spot
          (Nat.pow 355588639743 31))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 10))))) 100000) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 7)) (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 32))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 33)))) 100000)))
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 34))
          (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 35))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 33))))) 100000) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 45)) (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 46)))
          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 35))))) 100000) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
          (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 38)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 9)) 100000)))) 37)))) (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 39)) 1) (RankCircuits.Tropic.Pack.swap
          (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 40)) 69314))) 2564655) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 41)) (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 39))) (RankCircuits.Tropic.Pack.swap
          (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 38))))) 2564655) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
          (Nat.pow 355588639743 42)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 40)) 69315)))) 2564618))) (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 43)) (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 42)))
          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 38)))) 2564618) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 8)) (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 9))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 10)))) 100000)
          (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 7)) (RankCircuits.Tropic.Pack.spot
          (Nat.pow 355588639743 8))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 11))))) 100000))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 12)) (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 13)))
          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 11)))) 100000) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 14)) (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 15))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 13)))) 100000)
          (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 16)) (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 1)))
          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 9)))) 4000000))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 17)) (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 18))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 19)))) 100000)
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 20)) (RankCircuits.Tropic.Pack.spot
          (Nat.pow 355588639743 19))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 21)))) 100000) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 22)) (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 23))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
          (Nat.pow 355588639743 21))))) 100000)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
          (Nat.pow 355588639743 24)) (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 23))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 15)))) 100000) (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 20)) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
          (Nat.pow 355588639743 9))))) 200000) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 47)) (RankCircuits.Tropic.Pack.spot
          (Nat.pow 355588639743 46))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 26)))) 100000))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 20)) (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 26))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
          (Nat.pow 355588639743 27)))) 100000) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
          (Nat.pow 355588639743 28)) (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 29))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 27))))) 100000) (RankCircuits.Tropic.Pack.times
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 30)) (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 29))) (RankCircuits.Tropic.Pack.swap
          (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 18)))) 100000)))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 34)) 100000)
          (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 41)) 2564655))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
          (Nat.pow 355588639743 43))) 2564618) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 12))) 100000) (RankCircuits.Tropic.Pack.times
          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 14))) 100000)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
          (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 16))) 4000000) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 17))) 100000)
          (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 22)) 100000))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
          (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 24))) 100000) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 47))) 100000)) (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 28)) 100000) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
          (Nat.pow 355588639743 30))) 100000))))) q368 99999 (@RankCircuits.Tropic.checked _ q47 _ 355588639743 rfl rfl) q379 :)
     have q382 := RankCircuits.Tropic.Step.of_zero _ _ true (byContradiction q381)
     have q392 := fun (q123 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q2) => have q383 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q2 true q123 :);
       have q384 := (RankCircuits.Mist.Rule.bridge_nn q29 q2 true q382 q383 :); have q385 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q24 q29 q32 (@Eq.refl ℝ q32) false true q241 q384 :);
       have q386 := (RankCircuits.Mist.Rule.bridge_nn q17 q32 true q343 q385 :); have q387 := (RankCircuits.Mist.Rule.bridge_nn q19 q17 true q280 q386 :); have q388 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q24 q19 q26
       (@Eq.refl ℝ q26) false true q241 q387 :); have q389 := (RankCircuits.Mist.Rule.bridge_nn q15 q26 true q244 q388 :); have q390 := (RankCircuits.Mist.Rule.bridge_nn q12 q15 true q219 q389 :);
       (RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit F.b q11 q12 q124 q136 q141 (RankCircuits.Tropic.Step.sign_zero _ _ q152 q390) :)
     have q394 := RankCircuits.Tropic.Step.pow_odd RankCircuits.Mist.kit q3 q4 1 rfl true
     have q397 := fun (q393 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q4) => have q395 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q4 true q393 :); have q396 := (RankCircuits.Mist.Rule.bridge_nn
       (RankCircuits.Mist.Rule.nat 2) q3 true q224 (Iff.mp q394 q395) :); (RankCircuits.Mist.Rule.pos_nat _ q396 :)
     have q398 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q2 q4 q7 rfl q392 q397
     have q399 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q9 true (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q398)
     have q400 := RankCircuits.Tropic.Lin.ofGood _ _ _ q10 _ _ _ q55 q399
     have q401 := RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 10)) q122 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 4))) q400
     have q402 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q120 _ q401
     have q403 := RankCircuits.Tropic.Lin.ofGood _ _ _ q10 _ _ _ q78 q209
     have q404 := RankCircuits.Tropic.Lin.ofGood _ _ true q10 true _ _ (@RankCircuits.Tropic.spot_intro _ q47 16 _ 355588639743 rfl rfl) q225
     have q405 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 16))) q404 3
     have q406 := RankCircuits.Tropic.Lin.ofGood _ _ true q10 true _ _ q73 q220
     have q407 := RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 14))) q406 _ q405
     have q408 := RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 12))) q403 _ q407
     have q409 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q402 _ q408
     have q410 := RankCircuits.Mist.Rule.bridge_eq _ _ (byContradiction q381)
     have q411 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q31 true q410
     have q412 := RankCircuits.Tropic.Lin.ofGood RankCircuits.Mist.kit q47 true q10 true q31 (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 25)) q104 q411
     have q413 := RankCircuits.Tropic.Lin.ofGood _ _ _ q10 _ _ _ q110 q352
     have q414 := RankCircuits.Tropic.Lin.ofGood _ _ true q10 true _ _ q115 q362
     have q415 := RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 28)) q413 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 30))) q414
     have q416 := RankCircuits.Tropic.Lin.plus RankCircuits.Mist.kit q47 true q10 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 25))) q412 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
       (Nat.pow 355588639743 28)) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 30)))) q415
     have q417 := RankCircuits.Tropic.Lin.ofGood _ _ _ q10 _ _ _ q93 q326
     have q418 := RankCircuits.Tropic.Lin.ofGood _ _ _ q10 _ _ _ q85 q250
     have q419 := RankCircuits.Tropic.Lin.ofGood _ _ true q10 true _ _ q90 q257
     have q420 := RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 22)) q418 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 24))) q419
     have q421 := RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 17))) q417 _ q420
     have q422 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q421 _ q416
     have q423 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q409 _ q422
     let q425 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit F.b q7
     have q426 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit F.b q7
     have q430 := RankCircuits.Tropic.Step.pow_odd RankCircuits.Mist.kit q3 q4 1 rfl false
     have q433 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q17 q42
     have q434 := @Iff.mp (q17 ≤ 1) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q17 q42)) q433 (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ _ _)))
     have q436 := fun (q432 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q42) => RankCircuits.Mist.Rule.bridge_np q17 q42 true q434 q432 (@And.left _ _ (@Model.rho_basic _ _ _))
     have q437 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q42 q3
     have q438 := @Iff.mp (1 ≤ q3) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q42 q3)) q437 (@And.left _ _ (@Geo.slack_basic E _))
     have q440 := fun (q431 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q3) => RankCircuits.Mist.Rule.bridge_np q42 q3 true q438 q431 (byContradiction q436)
     have q441 := And.left (Model.rho_basic E.toModel (w F) (X + -Z))
     have q442 := RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q2 q4 q7 (@Eq.refl ℝ q7) false false q441 (Iff.mpr q430 (byContradiction q440))
     have q444 := fun (q429 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q7) => RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q2 q4 q7 rfl q392 q397 (RankCircuits.Tropic.Step.sign_zero _ _ q442 q429)
     have q447 := fun (q1 : (¬F.b ≤ q2 * s F ^ 3 :)) => have q428 := (fun (q424 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q425) => have q427 := (@Iff.mpr _
       (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q425) q426 q424 :); (q1 q427 :) :); have q445 := (RankCircuits.Mist.Rule.bridge_s F.b q7 false q428 q444 :);
       (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit q47 true q10 true (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 6)) (@RankCircuits.Tropic.spot_intro _ _ 6 _ 355588639743 rfl rfl) (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 0)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 1)) 3)))
          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 2)) (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 0)))
          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 3)))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
          (Nat.pow 355588639743 4)) (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 5))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 3)))) (RankCircuits.Tropic.Pack.swap
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 6)) (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 5))) (RankCircuits.Tropic.Pack.swap
          (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 7))))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
          (Nat.pow 355588639743 8)) (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 9))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 10)))) (RankCircuits.Tropic.Pack.swap
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 7)) (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 8))) (RankCircuits.Tropic.Pack.swap
          (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 11)))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 12))
          (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 13))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 11)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 14)) (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 15))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
          (Nat.pow 355588639743 13)))) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 16)) (RankCircuits.Tropic.Pack.spot
          (Nat.pow 355588639743 1))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 9)))) 3))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 17)) (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 18))) (RankCircuits.Tropic.Pack.swap
          (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 19)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 20)) (RankCircuits.Tropic.Pack.spot
          (Nat.pow 355588639743 19))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 21))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 22)) (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 23))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
          (Nat.pow 355588639743 21))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 24)) (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 23)))
          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 15)))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 20)) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 9))))) 2) (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 25)) (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 2))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
          (Nat.pow 355588639743 26))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 20)) (RankCircuits.Tropic.Pack.spot
          (Nat.pow 355588639743 26))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 27)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 28)) (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 29))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
          (Nat.pow 355588639743 27))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 30)) (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 29)))
          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 18))))))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 10)) (RankCircuits.Tropic.Pack.swap
          (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 4))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 12))) (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 14))) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 16))) 3))))
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 17))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
          (Nat.pow 355588639743 22)) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 24))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
          (Nat.pow 355588639743 25))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 28)) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 355588639743 30))))))) q423 0
          (@RankCircuits.Tropic.checked _ q47 _ 355588639743 rfl rfl) q445 :)
     exact byContradiction q447)
  constructor
  · intro X hx
    rw [reg_shift]
    exact reg_x (by (set_option backward.isDefEq.respectTransparency false in
                     let q2 := X + -Z
                     have q4 := RankCircuits.Tropic.Op.ltNot RankCircuits.Mist.kit (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) F.b
                     let q5 := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit (Model.rho E.toModel (w F) q2) (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit (s F) 3)
                     have q6 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit F.b q5
                     have q7 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit F.b q5)) q6 (far _ hx)
                     have q8 := And.right (And.right (Model.rho_basic E.toModel (w F) q2))
                     have q10 := RankCircuits.Tropic.Step.pow_odd RankCircuits.Mist.kit (s F) (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit (s F) 3) 1 rfl false
                     have q12 := RankCircuits.Tropic.Step.pow_odd RankCircuits.Mist.kit (s F) (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit (s F) 3) 1 rfl true
                     have q17 := fun (q11 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false (s F)) => have q13 := (Iff.mpr q12 (RankCircuits.Tropic.Step.sign_cover _ _ q11) :);
                       have q14 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit (Model.rho E.toModel (w F) q2) (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit (s F) 3) q5 (@Eq.refl ℝ q5) false true (And.left
                       (Model.rho_basic E.toModel (w F) q2)) q13 :); have q15 := (RankCircuits.Mist.Rule.bridge_nn F.b q5 true q7 q14 :);
                       (@Iff.mp (0 < F.b) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true F.b) q4 (@pos E F) q15 :)
                     have q21 := fun (q3 : q2 = 0) => have q9 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (Model.rho E.toModel (w F) q2) true (Iff.mpr q8 q3) :);
                       have q18 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q5 rfl _ _ q9 (Iff.mpr q10 (byContradiction q17)) :); have q19 := (RankCircuits.Mist.Rule.bridge_nn F.b q5 true q7 q18 :);
                       (@Iff.mp (0 < F.b) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true F.b) q4 (@pos E F) q19 :)
                     have q22 := fun (q1 : ¬q2 ≠ 0) => q1 (Iff.mpr (Iff.refl (¬q2 = 0)) q21)
                     exact byContradiction q22))
  · intro X hx
    rw [eval_shift]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := DFunLike.coe (World.v (w F)) (eval (x E) (X + -Z))
     let q3 := Geo.slack E (w F)
     let q4 := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit q3 10
     let q5 := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit F.b 2
     let q6 := RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q5
     let q7 := RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q4) (Real.log q6)
     let q8 := RankCircuits.Tropic.Op.div RankCircuits.Mist.kit q4 q5
     let q9 := Real.log q8
     let q10 := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q7 q9
     let q11 := Real.log q2
     let q12 := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q11 q9
     let q13 := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit q3 3
     let q14 := Real.log q13
     let q15 := Model.rho E.toModel (w F) (X + -Z)
     let q16 := Real.log q15
     let q17 := RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q16 q14
     let q18 := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q15 q13
     let q19 := Real.log q18
     let q20 := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q17 q19
     let q21 := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit q15 2
     let q22 := Real.log q21
     let q23 := RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q11 q22
     let q24 := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q2 q21
     let q25 := Real.log q24
     let q26 := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q23 q25
     let q27 := RankCircuits.Tropic.Step.one RankCircuits.Mist.kit
     let q28 : (RankCircuits.Tropic.Basis RankCircuits.Mist.kit) := { base := 83, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h => Real.log q5))
                                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log F.b) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => Real.log q6) fun h =>
                                                                        RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => q7)
                                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => q10) fun h => q9)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q12)
                                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h => q11) fun h => q14)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q16) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => q17) fun h => q20))
       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log F.b) q19) fun h => q22)))
       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => q26) fun h => q25))
       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q25 q14) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
       (Real.log q27) (Real.log q3)) fun h => Real.log q27)))) }
     have q29 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 2 (Real.log q5) 83 rfl rfl
     have q30 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 3 (Real.log F.b) 83 rfl rfl
     have q31 := RankCircuits.Tropic.Lin.rscale _ _ _ _ q29 _ _ q30 _ _ (RankCircuits.Mist.Rule.log_pow F.b 2)
     have q32 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 4 (Real.log q6) 83 rfl rfl
     have q33 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 5 (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) 83 rfl rfl
     have q34 := RankCircuits.Tropic.Lin.radd _ _ _ _ q32 _ _ q29 _ _ q33 (RankCircuits.Mist.Rule.log_inv q5)
     have q35 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q31) _ q34
     have q36 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rscale _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 0 _ 83 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ _ 1 _ 83 rfl rfl) 1 10
       (@RankCircuits.Mist.Rule.log_pow _ 10)) _ q35
     have q37 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 7 q10 83 rfl rfl
     have q38 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 8 q9 83 rfl rfl
     have q39 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 6 q7 83 rfl rfl
     have q40 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q7 q9
     have q41 := RankCircuits.Tropic.Lin.radd RankCircuits.Mist.kit q28 q10 (RankCircuits.Tropic.Pack.spot (Nat.pow 83 7)) q37 q9 (RankCircuits.Tropic.Pack.spot (Nat.pow 83 8)) q38 q7 (RankCircuits.Tropic.Pack.spot (Nat.pow 83 6)) q39 q40
     have q42 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 0 (Real.log q4) 83 rfl rfl
     have q43 := RankCircuits.Tropic.Lin.radd _ _ _ _ q42 _ _ q32 _ _ q39 (@Eq.refl ℝ q7)
     have q44 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q28 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 0)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 4)))
       (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 6)))) q43
     have q45 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 11 q14 83 rfl rfl
     have q46 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 1 (Real.log q3) 83 rfl rfl
     have q47 := RankCircuits.Tropic.Lin.rscale RankCircuits.Mist.kit q28 q14 (RankCircuits.Tropic.Pack.spot (Nat.pow 83 11)) q45 (Real.log q3) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 1)) q46 1 3 (RankCircuits.Mist.Rule.log_pow q3 3)
     have q48 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q28 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 83 11)) 1) (RankCircuits.Tropic.Pack.swap
       (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 83 1)) 3))) q47
     have q49 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 9 q12 83 rfl rfl
     have q50 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 10 q11 83 rfl rfl
     have q51 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q11 q9
     have q52 := RankCircuits.Tropic.Lin.radd _ _ _ _ q49 _ _ q38 _ _ q50 q51
     have q53 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q28 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 9)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 8)))
       (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 10)))) q52
     have q54 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q53 _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q48 3)
     have q55 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q44 _ q41) _ q54
     have q56 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 14 q20 83 rfl rfl
     have q57 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 15 q19 83 rfl rfl
     have q58 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 13 q17 83 rfl rfl
     have q59 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q17 q19
     have q60 := RankCircuits.Tropic.Lin.radd RankCircuits.Mist.kit q28 q20 (RankCircuits.Tropic.Pack.spot (Nat.pow 83 14)) q56 q19 (RankCircuits.Tropic.Pack.spot (Nat.pow 83 15)) q57 q17 (RankCircuits.Tropic.Pack.spot
       (Nat.pow 83 13)) q58 q59
     have q61 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q28 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 14)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 15)))
       (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 13)))) q60
     have q62 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ q28 _ (@RankCircuits.Tropic.Lin.radd _ q28 q16 _ (@RankCircuits.Tropic.spot_intro _ q28 12 q16 83 rfl rfl) q14 _ q45 q17 _
       (@RankCircuits.Tropic.spot_intro _ q28 13 q17 83 rfl rfl) rfl) 2) _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q61 2)
     have q63 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 17 q22 83 rfl rfl
     have q64 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 12 q16 83 rfl rfl
     have q65 := RankCircuits.Tropic.Lin.rscale RankCircuits.Mist.kit q28 q22 (RankCircuits.Tropic.Pack.spot (Nat.pow 83 17)) q63 q16 (RankCircuits.Tropic.Pack.spot (Nat.pow 83 12)) q64 1 2 (RankCircuits.Mist.Rule.log_pow q15 2)
     have q66 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log F.b) q19
     have q67 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 16 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log F.b) q19) 83 rfl rfl
     have q68 := RankCircuits.Tropic.Lin.radd _ _ _ _ q67 _ _ q57 _ _ q30 q66
     have q69 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q68 2) _ q65
     have q70 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 19 q26 83 rfl rfl
     have q71 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 20 q25 83 rfl rfl
     have q72 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 18 q23 83 rfl rfl
     have q73 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q23 q25
     have q74 := RankCircuits.Tropic.Lin.radd RankCircuits.Mist.kit q28 q26 (RankCircuits.Tropic.Pack.spot (Nat.pow 83 19)) q70 q25 (RankCircuits.Tropic.Pack.spot (Nat.pow 83 20)) q71 q23 (RankCircuits.Tropic.Pack.spot
       (Nat.pow 83 18)) q72 q73
     have q75 := RankCircuits.Tropic.Lin.radd _ _ _ _ q50 _ _ q63 _ _ q72 rfl
     have q76 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q28 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 10)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 17)))
       (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 18)))) q75
     have q77 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q25 q14
     have q78 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 21 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q25 q14) 83 rfl rfl
     have q79 := RankCircuits.Tropic.Lin.radd _ _ _ _ q78 _ _ q45 _ _ q71 q77
     have q80 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 23 (Real.log q27) 83 rfl rfl
     have q81 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log q27) (Real.log q3)
     have q82 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ q28 22 _ 83 rfl rfl) _ _ q46 _ _ q80 q81
     have q83 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q76 _ q74) _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q79 _ q82)
     have q84 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q62 _ q69) _ q83
     have q85 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q36 _ q55) _ q84
     have q86 := RankCircuits.Tropic.Lin.ofZero _ _ true q12 _ q85
     have q87 := @Eq.refl ℝ (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
     have q88 := RankCircuits.Tropic.Lin.ofGood RankCircuits.Mist.kit q28 true q12 false (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 5)) q33
       (RankCircuits.Tropic.Step.of_zero _ _ false q87)
     have q89 := RankCircuits.Tropic.Lin.plus RankCircuits.Mist.kit q28 true q12 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
       (RankCircuits.Tropic.Pack.spot (Nat.pow 83 0)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 83 1)) 10))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap
       (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 83 2)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 83 3)) 2))))
       (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 4)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 2))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
       (Nat.pow 83 5)))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 0))
       (RankCircuits.Tropic.Pack.spot (Nat.pow 83 4))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 6))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
       (Nat.pow 83 7)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 8))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 6))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap
       (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 9)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 8))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
       (Nat.pow 83 10))))) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 83 11)) 1) (RankCircuits.Tropic.Pack.swap
       (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 83 1)) 3)))) 3)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
       (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 12)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 11))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
       (Nat.pow 83 13)))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 14)) (RankCircuits.Tropic.Pack.spot
       (Nat.pow 83 15))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 13))))) 2)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
       (RankCircuits.Tropic.Pack.spot (Nat.pow 83 16)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 15))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 3)))) 2) (RankCircuits.Tropic.Pack.plus
       (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 83 17)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 83 12)) 2))))) (RankCircuits.Tropic.Pack.plus
       (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 10)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 17)))
       (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 18))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 19)) (RankCircuits.Tropic.Pack.spot
       (Nat.pow 83 20))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 18))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
       (Nat.pow 83 21)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 11))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 20)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
       (RankCircuits.Tropic.Pack.spot (Nat.pow 83 22)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 1))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 23)))))))) q86 (RankCircuits.Tropic.Pack.spot
       (Nat.pow 83 5)) q88
     have q90 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit q4 q5
     have q92 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q93 := RankCircuits.Mist.Rule.eq_sign _ (RankCircuits.Mist.Rule.nat 2) true (World.loss_inf F.e 2)
     have q94 := RankCircuits.Tropic.Step.pow_odd RankCircuits.Mist.kit q3 q13 1 rfl true
     have q95 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit q3 q13 2 rfl
     have q96 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit q3 q4 9 rfl
     let q100 := World.loss (w F) 2
     have q101 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q100 q3
     have q102 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q100 q3)) q101 (@And.right _ _ (@Geo.slack_basic E _))
     have q105 := fun (q91 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q4) => have q97 := (@Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q4)
       (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q3) q96 q91 :); have q98 := (@Iff.mpr (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q13)
       (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q3) q95 q97 :); have q99 := (Iff.mp q94 (RankCircuits.Tropic.Step.of_zero _ _ true q98) :); have q103 := (RankCircuits.Mist.Rule.bridge_nn q100 q3 true q102 q99 :);
       have q104 := (@Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q100) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Mist.Rule.nat 2)) q93 q103 :); (RankCircuits.Mist.Rule.pos_nat _ q104 :)
     have q107 := RankCircuits.Tropic.Op.ltNot RankCircuits.Mist.kit (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) F.b
     have q110 := fun (q106 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q6) => have q108 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit F.b true (@Iff.mp _ _
       (@RankCircuits.Tropic.Step.pow_zero_link _ _ q5 1 rfl) (@Iff.mp _ _ (@RankCircuits.Tropic.Step.inv_good _ q5 q6 rfl _ _) q106)) :);
       (@Iff.mp (0 < F.b) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true F.b) q107 (@pos E F) q108 :)
     have q111 := RankCircuits.Tropic.Step.prod_nz _ _ _ _ q90 q105 q110
     have q112 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q10 true (RankCircuits.Mist.Rule.log_mul _ _ _ q90 q111)
     have q113 := RankCircuits.Tropic.Lin.ofGood _ _ _ q12 _ _ _ q37 q112
     have q115 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit F.b q18
     have q116 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit F.b q18)) q115 (far _ hx)
     have q118 := RankCircuits.Tropic.Step.pow_odd RankCircuits.Mist.kit q3 q13 1 rfl false
     let q121 := Model.rho E.toModel (w F) Z
     have q122 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q121 q27
     have q123 := @Iff.mp (q121 ≤ 1) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q121 q27)) q122 (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ _ Z)))
     have q125 := fun (q120 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q27) => RankCircuits.Mist.Rule.bridge_np q121 q27 true q123 q120 (@And.left _ _ (@Model.rho_basic _ _ Z))
     have q127 := fun (q119 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q3) => RankCircuits.Mist.Rule.bridge_np q27 q3 true (@Iff.mp _ _ (@RankCircuits.Tropic.Op.leSub _ q27 q3) (@And.left _ _ (@Geo.slack_basic E _))) q119
       (byContradiction q125)
     have q131 := fun (q114 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q15) => have q117 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q15 true q114 :);
       have q128 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q18 rfl _ _ q117 (Iff.mpr q118 (byContradiction q127)) :); have q129 := (RankCircuits.Mist.Rule.bridge_nn F.b q18 true q116 q128 :);
       (@Iff.mp (0 < F.b) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true F.b) q107 (@pos E F) q129 :)
     have q135 := fun (q132 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q13) => have q133 := (RankCircuits.Mist.Rule.bridge_nn q100 q3 true q102 (@Iff.mp _ _ q94 (@RankCircuits.Tropic.Step.of_zero _ q13 _ q132)) :);
       have q134 := (@Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q100) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Mist.Rule.nat 2)) q93 q133 :); (RankCircuits.Mist.Rule.pos_nat _ q134 :)
     have q136 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q15 q13 q18 (@Eq.refl ℝ q18) q131 q135
     have q137 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q20 false (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q136)
     have q138 := RankCircuits.Tropic.Lin.ofGood _ _ _ q12 _ _ _ q56 q137
     have q139 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 83 14)) q138 2
     have q140 := RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 7))) q113 _ q139
     have q141 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q89 _ q140
     have q142 := @Iff.mp (0 < F.b) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true F.b) q107 (@pos E F)
     have q143 := RankCircuits.Mist.Rule.bridge_lr F.b q18 false q116 q142
     have q144 := RankCircuits.Tropic.Lin.ofGood _ _ true q12 true _ _ q67 q143
     have q145 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 16))) q144 2
     have q150 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit q3 q4 5 rfl
     have q151 := RankCircuits.Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q6) true false
     have q152 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit F.b q5 1 rfl
     have q153 := RankCircuits.Tropic.Step.prod_sign _ _ _ _ q90 false _ q150 (Iff.mpr q151 q152)
     have q162 := fun (q157 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q21) => have q158 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q15 true (@Iff.mp _ _
       (@RankCircuits.Tropic.Step.pow_zero_link _ q15 q21 1 rfl) q157) :); have q159 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q18 rfl _ _ q158 (Iff.mpr q118 (byContradiction q127)) :);
       have q160 := (RankCircuits.Mist.Rule.bridge_nn F.b q18 true q116 q159 :); (@Iff.mp (0 < F.b) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true F.b) q107 (@pos E F) q160 :)
     have q168 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit q15 q21 1 rfl
     have q169 := RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q2 q21 q24 rfl false false (@And.left _ _ (@RankCircuits.Mist.Abs.basic _ _ _ _)) q168
     have q174 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (Real.log q27) false Real.log_one
     have q175 := RankCircuits.Tropic.Lin.ofGood RankCircuits.Mist.kit q28 true q12 false (Real.log q27) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 23)) q80 q174
     have q177 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q15 q27
     have q178 := @Iff.mp (q15 ≤ 1) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q15 q27)) q177 (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ _ _)))
     have q183 := fun (q176 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q27) => have q179 := (RankCircuits.Mist.Rule.bridge_nn q15 q27 true q178 q176 :);
       have q180 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q15 q13 q18 (@Eq.refl ℝ q18) true false q179 (Iff.mpr q118 (byContradiction q127)) :); have q181 := (RankCircuits.Mist.Rule.bridge_nn F.b q18 true q116 q180 :);
       (@Iff.mp (0 < F.b) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true F.b) q107 (@pos E F) q181 :)
     have q184 := RankCircuits.Mist.Rule.bridge_lr q27 q3 false (@Iff.mp _ _ (@RankCircuits.Tropic.Op.leSub _ q27 q3) (@And.left _ _ (@Geo.slack_basic E _))) q183
     have q185 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 22 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q27) (Real.log q3)) 83 rfl rfl
     have q186 := RankCircuits.Tropic.Lin.ofGood _ _ true q12 true _ _ q185 q184
     have q187 := RankCircuits.Tropic.Lin.plus RankCircuits.Mist.kit q28 true q12 (RankCircuits.Tropic.Pack.spot (Nat.pow 83 23)) q175 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 22))) q186
     have q193 := fun (q191 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q8) => RankCircuits.Tropic.Step.prod_nz _ _ _ _ q90 q105 q110 (RankCircuits.Tropic.Step.sign_zero _ _ q153 q191)
     have q196 := fun (q1 : ¬q2 ≤ outer F) => have q149 := (fun (q147 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q2 q8)) => q1 (@Iff.mpr _ _
       (@RankCircuits.Tropic.Op.leSub _ q2 q8) q147) :); have q156 := (fun (q146 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q2) => have q154 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q2 true q146 :);
       (RankCircuits.Mist.Rule.bridge_pn q2 q8 false q149 q153 q154 :) :); have q163 := (RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q2 q21 q24 (@Eq.refl ℝ q24) q156 q162 :);
       have q164 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q26 true (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q163) :); have q165 := (RankCircuits.Tropic.Lin.ofGood _ _ _ q12 _ _ _ q70 q164 :);
       have q166 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q145 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 19))) q165 :); have q171 := (fun
       (q167 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q24) => RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q2 q21 q24 (@Eq.refl ℝ q24) q156 q162 (RankCircuits.Tropic.Step.sign_zero _ _ q169 q167) :);
       have q172 := (RankCircuits.Mist.Rule.bridge_lr q24 q13 false (@Iff.mp _ _ (@RankCircuits.Tropic.Op.leSub _ q24 q13) (@x_upper E _ _)) q171 :); have q173 := (RankCircuits.Tropic.Lin.ofGood _ _ true q12 true _ _ q78 q172 :);
       have q188 := (RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 21))) q173 _ q187 :); have q189 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q166 _ q188 :);
       have q190 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q141 _ q189 :); have q194 := (RankCircuits.Mist.Rule.bridge_s q2 q8 false q149 q193 :);
       (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit q28 true q12 true (RankCircuits.Tropic.Pack.spot (Nat.pow 83 9)) (@RankCircuits.Tropic.spot_intro _ _ 9 _ 83 rfl rfl) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
          (Nat.pow 83 0)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 83 1)) 10))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 83 2)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 83 3)) 2)))) (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 4)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 2))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 5))))))
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 0))
          (RankCircuits.Tropic.Pack.spot (Nat.pow 83 4))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 6))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
          (Nat.pow 83 7)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 8))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 6))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 9)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 8))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
          (Nat.pow 83 10))))) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 83 11)) 1) (RankCircuits.Tropic.Pack.swap
          (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 83 1)) 3)))) 3)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 12)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 11))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
          (Nat.pow 83 13)))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 14)) (RankCircuits.Tropic.Pack.spot
          (Nat.pow 83 15))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 13))))) 2)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.spot (Nat.pow 83 16)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 15))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 3)))) 2) (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 83 17)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 83 12)) 2)))))
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 10))
          (RankCircuits.Tropic.Pack.spot (Nat.pow 83 17))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 18))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
          (Nat.pow 83 19)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 20))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 18))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 21)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 11))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 20))))
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 22)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 1))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
          (Nat.pow 83 23)))))))) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 5))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 7))) (RankCircuits.Tropic.Pack.times
          (RankCircuits.Tropic.Pack.spot (Nat.pow 83 14)) 2))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 16))) 2)
          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 19)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 21))) (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.spot (Nat.pow 83 23)) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 22))))))) q190 0 (@RankCircuits.Tropic.checked _ q28 _ 83 rfl rfl) q194 :)
     exact byContradiction q196)

set_option maxHeartbeats 4000000 in
lemma inner_bound (hz : Z ∈ F.disk Q) (hp : E.rho F.w (P-Q) ≤ F.r) :
    (F.disk P).Holds (shift (-Z) (x E))⁻¹ F.inner := by
  rw [← map_inv₀]
  have both X (hx : X ∈ F.disk P) :
      (x E)⁻¹.Reg (X+-Z) ∧ F.w.v ((x E)⁻¹.eval (X+-Z)) ≤ F.inner := by
    rcases eq_or_ne (X+-Z) 0 with e|hne
    · rw [e]
      have hv := (jump_x E).inv.van
      exact ⟨hv.reg (by decide), by
        rw [(hv.mono (by decide : (1:ℤ) ≤ - -2)).eval_eq]
        (set_option backward.isDefEq.respectTransparency false in
         let q2 := DFunLike.coe (World.v (w F)) 0
         let q4 := RankCircuits.Tropic.Op.div RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit F.b 2) (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit (Geo.slack E (w F)) 20)
         have q7 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit F.b 2) (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit (Geo.slack E (w F)) 20)
         have q8 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit F.b (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit F.b 2) 1 rfl
         have q9 := @Eq.refl ℝ (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit (Geo.slack E (w F)) 20))
         have q10 := RankCircuits.Tropic.Step.inv_good _ _ _ q9 true false
         have q11 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit (Geo.slack E (w F)) (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit (Geo.slack E (w F)) 20) 10 rfl
         have q12 := RankCircuits.Tropic.Step.prod_sign _ _ _ _ q7 false _ q8 (Iff.mpr q10 q11)
         have q13 := @RankCircuits.Mist.Abs.zero ℂ Complex.instField (World.v (w F))
         have q14 := RankCircuits.Mist.Rule.eq_sign _ (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) true q13
         have q15 := @Eq.refl ℝ (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
         have q16 := @Iff.mpr (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q2) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)) q14
           (RankCircuits.Tropic.Step.of_zero _ _ true q15)
         have q18 := fun (q1 : ¬q2 ≤ inner F) => have q6 := (fun (q3 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q2 q4)) => q1 (@Iff.mpr _ _
           (@RankCircuits.Tropic.Op.leSub _ q2 q4) q3) :); (RankCircuits.Mist.Rule.bridge_pn q2 q4 false q6 q12 q16 :)
         exact byContradiction q18)⟩
    have h : E.rho F.w (X+-Z) * F.s ^ 38 ≤ F.b := by
      change E.rho F.w (X-P) < F.r at hx
      change E.rho F.w (Z-Q) < F.r at hz
      rw [show X+-Z = (X-P) + (P-Q) - (Z-Q) by abel]
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := Model.rho E.toModel (w F) (X - P + (P - Q) - (Z - Q))
       let q3 := Geo.slack E (w F)
       let q4 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit q3 38
       let q5 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q2 q4
       let q6 := Real.log q5
       let q7 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q6 (Real.log F.b)
       let q8 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit q3 40
       let q9 : ℝ := RankCircuits.Tropic.Op.div RankCircuits.Mist.kit F.b q8
       let q10 := Model.rho E.toModel (w F) (X - P)
       let q11 := Model.rho E.toModel (w F) (X - P + (P - Q))
       let q12 := Model.rho E.toModel (w F) (Z - Q)
       let q13 : ℝ := RankCircuits.Tropic.Op.sup RankCircuits.Mist.kit q11 q12
       have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q15 := World.loss (w F) 2
       let q16 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q15 q13
       let q17 := Model.rho E.toModel (w F) (P - Q)
       let q18 : ℝ := RankCircuits.Tropic.Op.sup RankCircuits.Mist.kit q10 q17
       let q19 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q15 q18
       let q20 : (RankCircuits.Tropic.Basis RankCircuits.Mist.kit) := { base := 9622892967, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10
                                                                          (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h =>
                                                                          Real.log q4) fun h => Real.log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => Real.log q2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                          (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                          (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) q6))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7
                                                                          (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => q7) fun h => Real.log F.b))
                                                                          (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => Real.log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => Real.log
                                                                          (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit))))
                                                                          (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h =>
                                                                          RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log F.b) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log F.b) (Real.log
                                                                          (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) (Real.log q9)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => Real.log q9)
                                                                          (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q9) (Real.log q10)) fun h => Real.log q10)))
                                                                          (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                          (Real.log (RankCircuits.Mist.Rule.nat 2)) (Real.log q3)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => Real.log (RankCircuits.Mist.Rule.nat 2))
                                                                          fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q13) (Real.log q11))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => Real.log q11)
                                                                          (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (fun h => Real.log q13) fun h => Real.log q15))))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32
         (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q15)
         (Real.log q13)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q15) (Real.log q13)) (Real.log q16)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h =>
         Real.log q16) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log q16)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q18)
         (Real.log q10)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (fun h => Real.log q18) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h =>
         RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q15) (Real.log q18)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q15) (Real.log q18))
         (Real.log q19))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (fun h => Real.log q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q11)
         (Real.log q19)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q17) (Real.log q9))))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34
         (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => Real.log q17) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q18) (Real.log q17)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35 (fun h =>
         RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q9) (Real.log q12)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => Real.log q12) fun h => RankCircuits.Mist.Rule.scale 100000 (Real.log
         (RankCircuits.Mist.Rule.nat 2))))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38 (fun h => RankCircuits.Mist.Rule.scale 69314
         (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h => RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
         (RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2))) (RankCircuits.Mist.Rule.scale 69314 (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 41
         (fun h => RankCircuits.Mist.Rule.scale 69315 (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 42 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
         (RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2))) (RankCircuits.Mist.Rule.scale 69315 (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit))) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
         (Real.log q13) (Real.log q12)))))) }
       have q21 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 0 (Real.log q4) 9622892967 rfl rfl
       have q22 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 1 (Real.log q3) 9622892967 rfl rfl
       have q23 := RankCircuits.Tropic.Lin.rscale _ _ _ _ q21 _ _ q22 _ _ (RankCircuits.Mist.Rule.log_pow q3 38)
       have q24 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ q20 2 _ 9622892967 rfl rfl) _ _ q21 _ _ (@RankCircuits.Tropic.spot_intro _ q20 3 _ 9622892967 rfl rfl) rfl
       have q25 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q23) _ q24
       have q26 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 5 q6 9622892967 rfl rfl
       have q27 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 4 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) q6) 9622892967 rfl rfl
       have q28 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 3 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) 9622892967 rfl rfl
       have q29 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) q6
       have q30 := RankCircuits.Tropic.Lin.radd _ _ _ _ q27 _ _ q26 _ _ q28 q29
       have q31 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 6 q7 9622892967 rfl rfl
       have q32 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 7 (Real.log F.b) 9622892967 rfl rfl
       have q33 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q6 (Real.log F.b)
       have q34 := RankCircuits.Tropic.Lin.radd _ _ _ _ q31 _ _ q32 _ _ q26 q33
       have q35 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q30) _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q34)
       have q36 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 8 (Real.log q8) 9622892967 rfl rfl
       have q37 := RankCircuits.Tropic.Lin.rscale _ _ _ _ q36 _ _ q22 _ _ (RankCircuits.Mist.Rule.log_pow q3 40)
       have q38 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q37 _ (@RankCircuits.Tropic.Lin.rzNeg _ q20 _ (@RankCircuits.Tropic.Lin.radd _ q20 _ _ (@RankCircuits.Tropic.spot_intro _ q20 9 _ 9622892967 rfl rfl) _ _ q36 _ _
         (@RankCircuits.Tropic.spot_intro _ q20 10 _ 9622892967 rfl rfl) (@RankCircuits.Mist.Rule.log_inv q8)))
       have q39 := RankCircuits.Tropic.Lin.rzNeg _ _ _ (@RankCircuits.Tropic.Lin.radd _ q20 _ _ (@RankCircuits.Tropic.spot_intro _ q20 12 _ 9622892967 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q20 13 _ 9622892967 rfl rfl) _ _
         (@RankCircuits.Tropic.spot_intro _ q20 11 _ 9622892967 rfl rfl) (@RankCircuits.Tropic.Op.subRow _ _ _))
       have q40 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 14 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q9) (Real.log q10)) 9622892967 rfl rfl
       have q41 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 15 (Real.log q10) 9622892967 rfl rfl
       have q42 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 13 (Real.log q9) 9622892967 rfl rfl
       have q43 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log q9) (Real.log q10)
       have q44 := RankCircuits.Tropic.Lin.radd _ _ _ _ q40 _ _ q41 _ _ q42 q43
       have q45 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q39 _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q44)
       have q46 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.radd _ q20 _ _ q32 _ _ (@RankCircuits.Tropic.spot_intro _ q20 9 _ 9622892967 rfl rfl) _ _
         (@RankCircuits.Tropic.spot_intro _ q20 11 _ 9622892967 rfl rfl) rfl) _ q45
       have q47 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q25 _ q35) _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q38 _ q46)
       have q48 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 17 (Real.log (RankCircuits.Mist.Rule.nat 2)) 9622892967 rfl rfl
       have q49 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log (RankCircuits.Mist.Rule.nat 2)) (Real.log q3)
       have q50 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ q20 16 _ 9622892967 rfl rfl) _ _ q22 _ _ q48 q49
       have q51 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 18 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q13) (Real.log q11)) 9622892967 rfl rfl
       have q52 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 19 (Real.log q11) 9622892967 rfl rfl
       have q53 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 20 (Real.log q13) 9622892967 rfl rfl
       have q54 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log q13) (Real.log q11)
       have q55 := RankCircuits.Tropic.Lin.radd _ _ _ _ q51 _ _ q52 _ _ q53 q54
       have q56 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q50 2) _ q55
       have q57 := RankCircuits.Tropic.Lin.rzNeg _ _ _ (@RankCircuits.Tropic.Lin.radd _ q20 _ _ (@RankCircuits.Tropic.spot_intro _ q20 23 _ 9622892967 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q20 24 _ 9622892967 rfl rfl) _ _
         (@RankCircuits.Tropic.spot_intro _ q20 22 _ 9622892967 rfl rfl) (@RankCircuits.Tropic.Op.subRow _ _ _))
       have q58 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 25 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log q16)) 9622892967 rfl rfl
       have q59 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 24 (Real.log q16) 9622892967 rfl rfl
       have q60 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 2 (Real.log q2) 9622892967 rfl rfl
       have q61 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log q2) (Real.log q16)
       have q62 := RankCircuits.Tropic.Lin.radd _ _ _ _ q58 _ _ q59 _ _ q60 q61
       have q63 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.radd _ q20 _ _ (@RankCircuits.Tropic.spot_intro _ q20 21 _ 9622892967 rfl rfl) _ _ q53 _ _
         (@RankCircuits.Tropic.spot_intro _ q20 22 _ 9622892967 rfl rfl) rfl) _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q57 _ q62)
       have q64 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 21 (Real.log q15) 9622892967 rfl rfl
       have q65 := RankCircuits.Mist.Rule.eq_log _ (RankCircuits.Mist.Rule.nat 2) (World.loss_inf F.e 2)
       have q66 := RankCircuits.Tropic.Lin.req _ _ _ _ q64 _ _ q48 q65
       have q67 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q66) 2
       have q68 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 26 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q18) (Real.log q10)) 9622892967 rfl rfl
       have q69 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 27 (Real.log q18) 9622892967 rfl rfl
       have q70 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log q18) (Real.log q10)
       have q71 := RankCircuits.Tropic.Lin.radd _ _ _ _ q68 _ _ q41 _ _ q69 q70
       have q72 := RankCircuits.Tropic.Lin.rzNeg _ _ _ (@RankCircuits.Tropic.Lin.radd _ q20 _ _ (@RankCircuits.Tropic.spot_intro _ q20 29 _ 9622892967 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q20 30 _ 9622892967 rfl rfl) _ _
         (@RankCircuits.Tropic.spot_intro _ q20 28 _ 9622892967 rfl rfl) (@RankCircuits.Tropic.Op.subRow _ _ _))
       have q73 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 31 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q11) (Real.log q19)) 9622892967 rfl rfl
       have q74 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 30 (Real.log q19) 9622892967 rfl rfl
       have q75 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log q11) (Real.log q19)
       have q76 := RankCircuits.Tropic.Lin.radd _ _ _ _ q73 _ _ q74 _ _ q52 q75
       have q77 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.radd _ q20 _ _ q64 _ _ q69 _ _ (@RankCircuits.Tropic.spot_intro _ q20 28 _ 9622892967 rfl rfl) rfl) _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q72 _ q76)
       have q78 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q67 _ q71) _ q77
       have q79 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q56 _ q63) _ q78
       have q80 := RankCircuits.Tropic.Lin.ofZero _ _ true q7 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q47 _ q79)
       have q81 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 10 (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) 9622892967 rfl rfl
       have q82 := @Eq.refl ℝ (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
       have q83 := RankCircuits.Tropic.Lin.ofGood _ _ _ q7 _ _ _ q81 (RankCircuits.Tropic.Step.of_zero _ _ true q82)
       have q86 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q5 F.b
       let q91 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q9 q12
       have q92 := RankCircuits.Tropic.Op.ltNot RankCircuits.Mist.kit q12 q9
       have q93 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q9 q12
       have q95 := fun (q90 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q91) => have q94 := (@Iff.mpr _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q91) q93 q90 :); (@Iff.mp (q12 < r F) _ q92 hz q94 :)
       have q96 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit F.b q8
       have q97 := @Eq.refl ℝ (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)
       have q98 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q8 (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8) q97 true false
       have q99 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit q3 q8 20 rfl
       have q102 := fun (q89 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false F.b) => have q100 := (RankCircuits.Tropic.Step.prod_sign _ F.b _ q9 q96 true _ (RankCircuits.Tropic.Step.sign_cover _ _ q89) (Iff.mpr q98 q99) :);
         (RankCircuits.Mist.Rule.bridge_pn q9 q12 false q95 (@And.left _ _ (@Model.rho_basic _ _ _)) q100 :)
       have q112 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit q3 q4 37 rfl
       have q115 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit (RankCircuits.Mist.Rule.nat 2) q3
       have q116 := @Iff.mp (2 ≤ s F) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Mist.Rule.nat 2) q3)) q115 (@two E F)
       have q118 := fun (q111 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q4) => have q113 := (@Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q4)
         (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q3) q112 q111 :); have q114 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q3 true q113 :); have q117 := (RankCircuits.Mist.Rule.bridge_nn
         (RankCircuits.Mist.Rule.nat 2) q3 true q116 q114 :); (RankCircuits.Mist.Rule.pos_nat _ q117 :)
       have q127 := fun (q124 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q9) => have q125 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q9 true q124 :);
         (RankCircuits.Mist.Rule.bridge_pn q9 q12 false q95 (@And.left _ _ (@Model.rho_basic _ _ _)) q125 :)
       have q128 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log F.b) (Real.log
         (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) (Real.log q9)) false (RankCircuits.Mist.Rule.log_mul _ _ _ q96 q127)
       have q129 := RankCircuits.Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@RankCircuits.Tropic.spot_intro _ q20 12 _ 9622892967 rfl rfl) q128
       have q131 := RankCircuits.Tropic.Op.ltNot RankCircuits.Mist.kit q10 q9
       have q132 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q9 q10
       have q134 := fun (q130 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q9 q10)) => have q133 := (@Iff.mpr _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true
         (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q9 q10)) q132 (@RankCircuits.Tropic.Step.sign_cover _ _ q130) :); (@Iff.mp (q10 < r F) _ q131 hx q133 :)
       have q137 := RankCircuits.Mist.Rule.eq_sign _ (RankCircuits.Mist.Rule.nat 2) true (World.loss_inf F.e 2)
       have q139 := fun (q136 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q15) => have q138 := (@Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q15)
         (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Mist.Rule.nat 2)) q137 (RankCircuits.Tropic.Step.sign_cover _ _ q136) :); (RankCircuits.Mist.Rule.pos_nat _ q138 :)
       have q141 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzPlus _ q20 _ (@RankCircuits.Tropic.Lin.rzTimes _ q20 _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q23) 100000) _
         (@RankCircuits.Tropic.Lin.rzTimes _ q20 _ q24 100000)) _ (@RankCircuits.Tropic.Lin.rzPlus _ q20 _ (@RankCircuits.Tropic.Lin.rzTimes _ q20 _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q30) 100000) _
         (@RankCircuits.Tropic.Lin.rzPlus _ q20 _ (@RankCircuits.Tropic.Lin.rzTimes _ q20 _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q34) 100000) _ (@RankCircuits.Tropic.Lin.rzTimes _ q20 _ q37 100000)))
       have q142 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ q20 _ (@RankCircuits.Tropic.Lin.radd _ q20 _ _ (@RankCircuits.Tropic.spot_intro _ q20 9 _ 9622892967 rfl rfl) _ _ q36 _ _ q81
         (@RankCircuits.Mist.Rule.log_inv q8))) 100000
       have q143 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q142 _ (@RankCircuits.Tropic.Lin.rzTimes _ q20 _ (@RankCircuits.Tropic.Lin.radd _ q20 _ _ q32 _ _ (@RankCircuits.Tropic.spot_intro _ q20 9 _ 9622892967 rfl rfl) _ _
         (@RankCircuits.Tropic.spot_intro _ q20 11 _ 9622892967 rfl rfl) rfl) 100000)
       have q144 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 35 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q9) (Real.log q12)) 9622892967 rfl rfl
       have q145 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 36 (Real.log q12) 9622892967 rfl rfl
       have q146 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log q9) (Real.log q12)
       have q147 := RankCircuits.Tropic.Lin.radd _ _ _ _ q144 _ _ q145 _ _ q42 q146
       have q148 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q147) 100000
       have q149 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q148 _ (@RankCircuits.Tropic.Lin.rzNeg _ q20 _ (@RankCircuits.Tropic.Lin.rscale _ q20 _ _ (@RankCircuits.Tropic.spot_intro _ q20 37 _ 9622892967 rfl rfl) _ _ q48 1 100000
         (@RankCircuits.Mist.Rule.scale_row _ 100000)))
       have q150 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ q20 _ q39 100000) _ q149
       have q151 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q141 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q143 _ q150)
       have q152 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 38 (RankCircuits.Mist.Rule.scale 69314 (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) 9622892967 rfl rfl
       have q153 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 37 (RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2))) 9622892967 rfl rfl
       have q154 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2))) (RankCircuits.Mist.Rule.scale 69314
         (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit))
       have q155 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ q20 40 _ 9622892967 rfl rfl) _ _ q152 _ _ q153 q154
       have q156 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q155) 69315
       have q157 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ q20 _ (@RankCircuits.Tropic.Lin.rscale _ q20 _ _ (@RankCircuits.Tropic.spot_intro _ q20 38 _ 9622892967 rfl rfl) _ _
         (@RankCircuits.Tropic.spot_intro _ q20 39 _ 9622892967 rfl rfl) 1 69314 (@RankCircuits.Mist.Rule.scale_row _ 69314)) 69315) _ q156
       have q158 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ q20 _ (@RankCircuits.Tropic.Lin.rscale _ q20 _ _ (@RankCircuits.Tropic.spot_intro _ q20 41 _ 9622892967 rfl rfl) _ _
         (@RankCircuits.Tropic.spot_intro _ q20 39 _ 9622892967 rfl rfl) 1 69315 (@RankCircuits.Mist.Rule.scale_row _ 69315))) 69314
       have q159 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 41 (RankCircuits.Mist.Rule.scale 69315 (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) 9622892967 rfl rfl
       have q160 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2))) (RankCircuits.Mist.Rule.scale 69315
         (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit))
       have q161 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ q20 42 _ 9622892967 rfl rfl) _ _ q159 _ _ q153 q160
       have q162 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q161 69314) _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q50 200000)
       have q163 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q157 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q158 _ q162)
       have q164 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 43 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q13) (Real.log q12)) 9622892967 rfl rfl
       have q165 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log q13) (Real.log q12)
       have q166 := RankCircuits.Tropic.Lin.radd _ _ _ _ q164 _ _ q145 _ _ q53 q165
       have q167 := RankCircuits.Tropic.Lin.rzTimes _ _ _ q166 100000
       have q168 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.radd _ q20 _ _ q64 _ _ q53 _ _ (@RankCircuits.Tropic.spot_intro _ q20 22 _ 9622892967 rfl rfl) rfl) 100000
       have q169 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q167 _ q168) _ (@RankCircuits.Tropic.Lin.rzPlus _ q20 _ (@RankCircuits.Tropic.Lin.rzTimes _ q20 _ q57 100000) _
         (@RankCircuits.Tropic.Lin.rzPlus _ q20 _ (@RankCircuits.Tropic.Lin.rzTimes _ q20 _ q62 100000) _ (@RankCircuits.Tropic.Lin.rzTimes _ q20 _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q66) 100000)))
       have q170 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q151 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q163 _ q169)
       have q171 := RankCircuits.Tropic.Lin.ofZero _ _ true q7 _ q170
       have q172 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 10))) q83 100000
       have q173 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q171 _ q172
       have q175 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 12)) q129 100000
       have q178 := fun (q176 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q91) => have q177 := (@Iff.mpr _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q91) q93
         (RankCircuits.Tropic.Step.sign_cover _ _ q176) :); (@Iff.mp (q12 < r F) _ q92 hz q177 :)
       have q183 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q2 q16
       have q184 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q2 q16)) q183 (@And.left _ _ (@Model.rho_sub_rules _ _ _ _))
       have q197 := fun (q195 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2)))
         (RankCircuits.Mist.Rule.scale 69314 (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) => RankCircuits.Mist.Rule.log_two_lower (@RankCircuits.Tropic.Step.sign_cover _ _ q195)
       have q198 := RankCircuits.Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@RankCircuits.Tropic.spot_intro _ q20 40 _ 9622892967 rfl rfl) (byContradiction q197)
       have q199 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 40)) q198 69315
       have q200 := RankCircuits.Tropic.Lin.ofGood _ _ true q7 true _ _ (@RankCircuits.Tropic.spot_intro _ q20 42 _ 9622892967 rfl rfl) (@RankCircuits.Tropic.Step.sign_cover _ _ RankCircuits.Mist.Rule.log_two_upper)
       have q201 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 42))) q200 69314
       have q202 := RankCircuits.Mist.Rule.bridge_lr (RankCircuits.Mist.Rule.nat 2) q3 false q116 (RankCircuits.Mist.Rule.pos_nat 0)
       have q203 := RankCircuits.Tropic.Lin.ofGood _ _ true q7 true _ _ (@RankCircuits.Tropic.spot_intro _ q20 16 _ 9622892967 rfl rfl) q202
       have q204 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 16))) q203 200000
       have q205 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q201 _ q204
       have q206 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q199 _ q205
       have q213 := fun (q210 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q15) => have q211 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q15 true q210 :); have q212 := (@Iff.mp
         (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q15) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Mist.Rule.nat 2)) q137 q211 :); (RankCircuits.Mist.Rule.pos_nat _ q212 :)
       have q239 := fun (q236 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true F.b) => have q237 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q9 q96 _ _ q236 (Iff.mpr q98 q99) :);
         (RankCircuits.Mist.Rule.bridge_pn q9 q12 false q95 (@And.left _ _ (@Model.rho_basic _ _ _)) q237 :)
       have q245 := RankCircuits.Tropic.Lin.radd _ _ _ _ q32 _ _ (@RankCircuits.Tropic.spot_intro _ q20 9 _ 9622892967 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q20 11 _ 9622892967 rfl rfl) rfl
       have q246 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 32 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q17) (Real.log q9)) 9622892967 rfl rfl
       have q247 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 33 (Real.log q17) 9622892967 rfl rfl
       have q248 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log q17) (Real.log q9)
       have q249 := RankCircuits.Tropic.Lin.radd _ _ _ _ q246 _ _ q42 _ _ q247 q248
       have q250 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q245 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q39 _ q249)
       have q251 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q25 _ q35) _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q38 _ q250)
       have q252 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 34 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q18) (Real.log q17)) 9622892967 rfl rfl
       have q253 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log q18) (Real.log q17)
       have q254 := RankCircuits.Tropic.Lin.radd _ _ _ _ q252 _ _ q247 _ _ q69 q253
       have q255 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q67 _ q254) _ q77
       have q256 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q56 _ q63) _ q255
       have q257 := RankCircuits.Tropic.Lin.ofZero _ _ true q7 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q251 _ q256)
       have q263 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q11 q19
       have q264 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q11 q19)) q263 (@And.left _ _ (@Model.rho_add_rules _ _ _ _))
       have q272 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q17 q9
       have q273 := @Iff.mp (q17 ≤ r F) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q17 q9)) q272 hp
       have q276 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 16))) q203 2
       have q337 := fun (q1 : (¬q2 * s F ^ 38 ≤ F.b :)) => have q88 := (fun (q85 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q5 F.b)) => have q87 := (@Iff.mpr _
         (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q5 F.b)) q86 q85 :); (q1 q87 :) :); have q107 := (fun
         (q104 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q4) => have q105 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q2 q4 q5 rfl false true (@And.left _ _ (@Model.rho_basic _ _ _))
         (RankCircuits.Tropic.Step.sign_cover _ _ q104) :); (RankCircuits.Mist.Rule.bridge_pn q5 F.b false q88 (byContradiction q102) q105 :) :); have q110 := (fun (q84 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q2) =>
         have q103 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q2 true q84 :); have q108 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q5 rfl _ _ q103 (byContradiction q107) :);
         (RankCircuits.Mist.Rule.bridge_pn q5 F.b false q88 (byContradiction q102) q108 :) :); have q119 := (RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q2 q4 q5 rfl q110 q118 :);
         have q120 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) q6) false
         (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q119) :); have q121 := (RankCircuits.Tropic.Lin.ofGood _ _ _ q7 _ _ _ q27 q120 :); have q122 := (RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.swap
         (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 10))) q83 (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 4)) q121 :); have q123 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q80 _ q122 :);
         have q174 := (RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 4)) q121 100000 :); have q220 := (fun (q214 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q13) =>
         have q215 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q13 true q214 :); have q216 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q16 rfl _ _ (byContradiction q139) q215 :);
         have q217 := (RankCircuits.Mist.Rule.bridge_nn q2 q16 true q184 q216 :); have q218 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q2 q4 q5 (@Eq.refl ℝ q5) true false q217 (byContradiction q107) :);
         (RankCircuits.Mist.Rule.bridge_pn q5 F.b false q88 (byContradiction q102) q218 :) :); have q221 := (RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q15 q13 q16 rfl q213 q220 :);
         have q222 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q15) (Real.log q13)) (Real.log q16)) false
         (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q221) :); have q223 := (RankCircuits.Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@RankCircuits.Tropic.spot_intro _ q20 23 _ 9622892967 rfl rfl) q222 :);
         have q224 := (RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 23)) q223 100000 :); have q228 := (fun (q225 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q2) =>
         have q226 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q5 rfl _ _ q225 (byContradiction q107) :); (RankCircuits.Mist.Rule.bridge_pn q5 F.b false q88 (byContradiction q102) q226 :) :);
         have q229 := (RankCircuits.Mist.Rule.bridge_lr q2 q16 false q184 q228 :); have q230 := (RankCircuits.Tropic.Lin.ofGood _ _ true q7 true _ _ q58 q229 :); have q231 := (RankCircuits.Tropic.Lin.times _ _ _ _
         (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 25))) q230 100000 :); have q232 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q224 _ q231 :);
         have q240 := (RankCircuits.Mist.Rule.bridge_s q5 F.b false q88 q239 :); have q242 := (fun (q140 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit false false (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q13 q11)) =>
         have q180 := (RankCircuits.Tropic.Op.maxComp RankCircuits.Mist.kit q11 q12 q140 :); have q188 := (fun (q179 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q12) =>
         have q181 := (RankCircuits.Mist.Rule.bridge_nn q13 q12 true (RankCircuits.Tropic.Step.of_zero _ _ true q180) q179 :); have q182 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q15 q13 q16 (@Eq.refl ℝ q16) false true
         (byContradiction q139) q181 :); have q185 := (RankCircuits.Mist.Rule.bridge_nn q2 q16 true q184 q182 :); have q186 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q2 q4 q5 (@Eq.refl ℝ q5) true false q185
         (byContradiction q107) :); (RankCircuits.Mist.Rule.bridge_pn q5 F.b false q88 (byContradiction q102) q186 :) :); have q189 := (RankCircuits.Mist.Rule.bridge_l q9 q12 false (byContradiction q178) q188 :);
         have q190 := (RankCircuits.Tropic.Lin.ofGood _ _ true q7 false _ _ q144 q189 :); have q191 := (RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 35)) q190 100000 :);
         have q192 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q175 _ q191 :); have q193 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q174 _ q192 :); have q194 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q173 _ q193 :);
         have q207 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q13) (Real.log q12)) true (RankCircuits.Mist.Rule.bridge_eq _ _ q180) :);
         have q208 := (RankCircuits.Tropic.Lin.ofGood _ _ _ q7 _ _ _ q164 q207 :); have q209 := (RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 43))) q208 100000 :);
         have q233 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q209 _ q232 :); have q234 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q206 _ q233 :); have q235 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q194 _ q234 :);
         (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit q20 true q7 true (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 6)) q31 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
         (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
         (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 0)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 1)) 38)))) 100000)
         (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 2)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 0)))
         (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 3)))) 100000)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
         (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 4)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 5))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
         (Nat.pow 9622892967 3))))) 100000) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
         (Nat.pow 9622892967 6)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 7))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 5))))) 100000) (RankCircuits.Tropic.Pack.times
         (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 8)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
         (Nat.pow 9622892967 1)) 40))) 100000)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
         (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 9)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 8))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 10))))) 100000)
         (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 7)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 9)))
         (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 11)))) 100000)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
         (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 12)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 13))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
         (Nat.pow 9622892967 11))))) 100000) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
         (Nat.pow 9622892967 35)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 36))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 13))))) 100000) (RankCircuits.Tropic.Pack.swap
         (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 37)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
         (Nat.pow 9622892967 17)) 100000)))))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
         (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 38)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 39)) 69314))) 69315) (RankCircuits.Tropic.Pack.times
         (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 40)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 38)))
         (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 37))))) 69315)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
         (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 41)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 39)) 69315)))) 69314)
         (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 42)) (RankCircuits.Tropic.Pack.spot
         (Nat.pow 9622892967 41))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 37)))) 69314) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
         (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 16)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 1))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 17)))) 200000))))
         (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 43))
         (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 36))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 20)))) 100000) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus
         (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 21)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 20))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
         (Nat.pow 9622892967 22)))) 100000)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
         (Nat.pow 9622892967 23)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 24))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 22))))) 100000) (RankCircuits.Tropic.Pack.plus
         (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 25)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 24)))
         (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 2)))) 100000) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
         (Nat.pow 9622892967 21)) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 17))))) 100000)))))) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
         (Nat.pow 9622892967 10))) 100000)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 4)) 100000) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
         (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 12)) 100000) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 35)) 100000)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
         (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 40)) 69315) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
         (Nat.pow 9622892967 42))) 69314) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 16))) 200000))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
         (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 43))) 100000) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 23)) 100000)
         (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 25))) 100000))))) q235 99999 (@RankCircuits.Tropic.checked _ q20 _ 9622892967 rfl rfl) q240 :) :);
         have q243 := (RankCircuits.Tropic.Step.of_zero _ _ true (byContradiction q242) :); have q258 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q257 _ q122 :); have q280 := (RankCircuits.Tropic.Lin.plus _ _ _ _
         (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 23)) q223 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 25))) q230 :); have q281 := (RankCircuits.Mist.Rule.bridge_eq _ _
         (byContradiction q242) :); have q282 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q13) (Real.log q11)) true q281 :);
         have q283 := (RankCircuits.Tropic.Lin.ofGood _ _ _ q7 _ _ _ q51 q282 :); have q284 := (RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 18))) q283 _ q280 :);
         have q294 := (fun (q285 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q18) => have q286 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q18 true q285 :);
         have q287 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q19 rfl _ _ (byContradiction q139) q286 :); have q288 := (RankCircuits.Mist.Rule.bridge_nn q11 q19 true q264 q287 :);
         have q289 := (RankCircuits.Mist.Rule.bridge_nn q13 q11 true q243 q288 :); have q290 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q15 q13 q16 (@Eq.refl ℝ q16) false true (byContradiction q139) q289 :);
         have q291 := (RankCircuits.Mist.Rule.bridge_nn q2 q16 true q184 q290 :); have q292 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q2 q4 q5 (@Eq.refl ℝ q5) true false q291 (byContradiction q107) :);
         (RankCircuits.Mist.Rule.bridge_pn q5 F.b false q88 (byContradiction q102) q292 :) :); have q295 := (RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q15 q18 q19 rfl q213 q294 :);
         have q296 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q15) (Real.log q18)) (Real.log q19)) false
         (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q295) :); have q297 := (RankCircuits.Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@RankCircuits.Tropic.spot_intro _ q20 29 _ 9622892967 rfl rfl) q296 :); have q304 := (fun
         (q298 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q11) => have q299 := (RankCircuits.Mist.Rule.bridge_nn q13 q11 true q243 q298 :); have q300 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q15 q13 q16
         (@Eq.refl ℝ q16) false true (byContradiction q139) q299 :); have q301 := (RankCircuits.Mist.Rule.bridge_nn q2 q16 true q184 q300 :); have q302 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q2 q4 q5
         (@Eq.refl ℝ q5) true false q301 (byContradiction q107) :); (RankCircuits.Mist.Rule.bridge_pn q5 F.b false q88 (byContradiction q102) q302 :) :); have q305 := (RankCircuits.Mist.Rule.bridge_lr q11 q19 false q264 q304 :);
         have q306 := (RankCircuits.Tropic.Lin.ofGood _ _ true q7 true _ _ q73 q305 :); have q307 := (RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 29)) q297 (RankCircuits.Tropic.Pack.swap
         (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 31))) q306 :); have q314 := (fun (q244 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit false false (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q18 q10)) =>
         have q260 := (RankCircuits.Tropic.Op.maxComp RankCircuits.Mist.kit q10 q17 q244 :); have q271 := (fun (q259 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q17) =>
         have q261 := (RankCircuits.Mist.Rule.bridge_nn q18 q17 true (RankCircuits.Tropic.Step.of_zero _ _ true q260) q259 :); have q262 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q15 q18 q19 (@Eq.refl ℝ q19) false true
         (byContradiction q139) q261 :); have q265 := (RankCircuits.Mist.Rule.bridge_nn q11 q19 true q264 q262 :); have q266 := (RankCircuits.Mist.Rule.bridge_nn q13 q11 true q243 q265 :);
         have q267 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q15 q13 q16 (@Eq.refl ℝ q16) false true (byContradiction q139) q266 :); have q268 := (RankCircuits.Mist.Rule.bridge_nn q2 q16 true q184 q267 :);
         have q269 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q2 q4 q5 (@Eq.refl ℝ q5) true false q268 (byContradiction q107) :); (RankCircuits.Mist.Rule.bridge_pn q5 F.b false q88 (byContradiction q102) q269 :) :);
         have q274 := (RankCircuits.Mist.Rule.bridge_lr q17 q9 false q273 q271 :); have q275 := (RankCircuits.Tropic.Lin.ofGood _ _ true q7 true _ _ q246 q274 :); have q277 := (RankCircuits.Tropic.Lin.plus _ _ _ _
         (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 32))) q275 _ q276 :); have q278 := (RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 12)) q129 _ q277 :);
         have q279 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q258 _ q278 :); have q308 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q18) (Real.log q17)) true
         (RankCircuits.Mist.Rule.bridge_eq _ _ q260) :); have q309 := (RankCircuits.Tropic.Lin.ofGood _ _ _ q7 _ _ _ q252 q308 :); have q310 := (RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.swap
         (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 34))) q309 _ q307 :); have q311 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q284 _ q310 :); have q312 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q279 _ q311 :);
         (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit q20 true q7 true (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 6)) q31 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
         (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
         (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 0)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 1)) 38)))) (RankCircuits.Tropic.Pack.plus
         (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 2)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 0))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 3)))))
         (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 4)) (RankCircuits.Tropic.Pack.spot
         (Nat.pow 9622892967 5))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 3))))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
         (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 6)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 7))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 5)))))))
         (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 8)) 1) (RankCircuits.Tropic.Pack.swap
         (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 1)) 40))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
         (Nat.pow 9622892967 9)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 8))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 10)))))) (RankCircuits.Tropic.Pack.plus
         (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 7)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 9))) (RankCircuits.Tropic.Pack.swap
         (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 11)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
         (Nat.pow 9622892967 12)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 13))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 11))))) (RankCircuits.Tropic.Pack.plus
         (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 32)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 13))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
         (Nat.pow 9622892967 33)))))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
         (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 16)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 1))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 17)))) 2)
         (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 18)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 19))) (RankCircuits.Tropic.Pack.swap
         (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 20))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 21))
         (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 20))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 22)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap
         (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 23)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 24))) (RankCircuits.Tropic.Pack.swap
         (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 22))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 25)) (RankCircuits.Tropic.Pack.spot
         (Nat.pow 9622892967 24))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 2))))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
         (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 21)) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 17))))) 2)
         (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 34)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 33))) (RankCircuits.Tropic.Pack.swap
         (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 27))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 21))
         (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 27))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 28)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap
         (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 29)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 30))) (RankCircuits.Tropic.Pack.swap
         (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 28))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 31)) (RankCircuits.Tropic.Pack.spot
         (Nat.pow 9622892967 30))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 19))))))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
         (Nat.pow 9622892967 10))) (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 4)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 12)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap
         (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 32))) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 16))) 2)))) (RankCircuits.Tropic.Pack.plus
         (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 18))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 23))
         (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 25))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 34)))
         (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 29)) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 31))))))) q312 0
         (@RankCircuits.Tropic.checked _ q20 _ 9622892967 rfl rfl) q240 :) :); have q315 := (RankCircuits.Tropic.Step.of_zero _ _ true (byContradiction q314) :); have q324 := (fun
         (q135 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q10) => have q316 := (RankCircuits.Mist.Rule.bridge_nn q18 q10 true q315 q135 :); have q317 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q15 q18 q19
         (@Eq.refl ℝ q19) false true (byContradiction q139) q316 :); have q318 := (RankCircuits.Mist.Rule.bridge_nn q11 q19 true q264 q317 :); have q319 := (RankCircuits.Mist.Rule.bridge_nn q13 q11 true q243 q318 :);
         have q320 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q15 q13 q16 (@Eq.refl ℝ q16) false true (byContradiction q139) q319 :); have q321 := (RankCircuits.Mist.Rule.bridge_nn q2 q16 true q184 q320 :);
         have q322 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q2 q4 q5 (@Eq.refl ℝ q5) true false q321 (byContradiction q107) :); (RankCircuits.Mist.Rule.bridge_pn q5 F.b false q88 (byContradiction q102) q322 :) :);
         have q325 := (RankCircuits.Mist.Rule.bridge_l q9 q10 false (byContradiction q134) q324 :); have q326 := (RankCircuits.Tropic.Lin.ofGood _ _ true q7 false _ _ q40 q325 :); have q327 := (RankCircuits.Tropic.Lin.plus _ _ _ _
         (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 14)) q326 _ q276 :); have q328 := (RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 12)) q129 _ q327 :);
         have q329 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q123 _ q328 :); have q330 := (RankCircuits.Mist.Rule.bridge_eq _ _ (byContradiction q314) :); have q331 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit
         (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q18) (Real.log q10)) true q330 :); have q332 := (RankCircuits.Tropic.Lin.ofGood _ _ _ q7 _ _ _ q68 q331 :); have q333 := (RankCircuits.Tropic.Lin.plus _ _ _ _
         (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 26))) q332 _ q307 :); have q334 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q284 _ q333 :);
         have q335 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q329 _ q334 :); (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit q20 true q7 true (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 6))
                                                                                 (@RankCircuits.Tropic.spot_intro _ _ 6 _ 9622892967 rfl rfl) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap
                                                                                 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 0)) 1) (RankCircuits.Tropic.Pack.swap
                                                                                 (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 1)) 38)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                 (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 2)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 0))) (RankCircuits.Tropic.Pack.swap
                                                                                 (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 3))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                                                                                 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 4)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 5)))
                                                                                 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 3))))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                                                                                 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 6)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 7)))
                                                                                 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 5))))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 8)) 1) (RankCircuits.Tropic.Pack.swap
                                                                                 (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 1)) 40))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                                                                                 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 9)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 8)))
                                                                                 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 10)))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 7)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 9)))
                                                                                 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 11)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap
                                                                                 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 12)) (RankCircuits.Tropic.Pack.spot
                                                                                 (Nat.pow 9622892967 13))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 11))))) (RankCircuits.Tropic.Pack.swap
                                                                                 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 14)) (RankCircuits.Tropic.Pack.spot
                                                                                 (Nat.pow 9622892967 15))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 13))))))))) (RankCircuits.Tropic.Pack.plus
                                                                                 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                 (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 16)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 1))) (RankCircuits.Tropic.Pack.swap
                                                                                 (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 17)))) 2) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                                                                                 (Nat.pow 9622892967 18)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 19))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                 (Nat.pow 9622892967 20))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                                                                                 (Nat.pow 9622892967 21)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 20))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                 (Nat.pow 9622892967 22)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                 (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 23)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 24))) (RankCircuits.Tropic.Pack.swap
                                                                                 (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 22))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                                                                                 (Nat.pow 9622892967 25)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 24))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                 (Nat.pow 9622892967 2))))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                                                                                 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 21)) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                 (Nat.pow 9622892967 17))))) 2) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 26))
                                                                                 (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 15))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 27)))))
                                                                                 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 21))
                                                                                 (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 27))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 28))))
                                                                                 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                                                                                 (Nat.pow 9622892967 29)) (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 30))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                 (Nat.pow 9622892967 28))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 31))
                                                                                 (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 30))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 19)))))))))
                                                                                 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 10))) (RankCircuits.Tropic.Pack.spot
                                                                                 (Nat.pow 9622892967 4)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 12)) (RankCircuits.Tropic.Pack.plus
                                                                                 (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 14)) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                 (Nat.pow 9622892967 16))) 2)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                 (Nat.pow 9622892967 18))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 23)) (RankCircuits.Tropic.Pack.swap
                                                                                 (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 25))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                 (Nat.pow 9622892967 26))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 29)) (RankCircuits.Tropic.Pack.swap
                                                                                 (RankCircuits.Tropic.Pack.spot (Nat.pow 9622892967 31))))))) q335 0 (@RankCircuits.Tropic.checked _ q20 _ 9622892967 rfl rfl) q240 :)
       exact byContradiction q337)
    have ht : E.rho F.w (X+-Z) * E.slack F.w ^ 32 < 1 := by
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := Model.rho E.toModel (w F) (X + -Z)
       let q3 := Geo.slack E (w F)
       let q4 := q2 * q3 ^ 32
       let q5 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit q3 32
       let q6 := Real.log q2
       let q7 : ℝ := RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q6 (Real.log q5)
       let q8 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q2 q5
       let q9 := Real.log q8
       let q10 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q7 q9
       let q11 : ℝ := RankCircuits.Tropic.Step.one RankCircuits.Mist.kit
       let q12 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit q3 38
       let q13 : ℝ := RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q6 (Real.log q12)
       let q14 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q2 q12
       let q15 := Real.log q14
       let q16 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q13 q15
       let q17 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2))) (RankCircuits.Mist.Rule.scale 69314 q11)
       let q18 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2))) (RankCircuits.Mist.Rule.scale 69315 q11)
       let q19 : (RankCircuits.Tropic.Basis RankCircuits.Mist.kit) := { base := 28835478899, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                          (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3)
                                                                          (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => q7) fun h => q10)))
                                                                          (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => q9) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                          (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q11) q9) fun h => Real.log q11)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h =>
                                                                          Real.log q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q13) fun h => q16)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16
         (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => q15) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q15
         (Real.log F.b)) fun h => Real.log F.b)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log F.b) (Real.log q11)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15
         (fun h => RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2))) fun h => Real.log (RankCircuits.Mist.Rule.nat 2)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19
         (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => RankCircuits.Mist.Rule.scale 69314 q11) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => q11) fun h => q17))
         (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (fun h => RankCircuits.Mist.Rule.scale 69315 q11) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => q18) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
         (Real.log (RankCircuits.Mist.Rule.nat 2)) (Real.log q3))))) }
       have q20 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q19 0 (Real.log q5) 28835478899 rfl rfl
       have q21 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q19 1 (Real.log q3) 28835478899 rfl rfl
       have q22 := RankCircuits.Tropic.Lin.rscale _ _ _ _ q20 _ _ q21 _ _ (RankCircuits.Mist.Rule.log_pow q3 32)
       have q23 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q22) 50000
       have q24 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q19 4 q10 28835478899 rfl rfl
       have q25 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q19 5 q9 28835478899 rfl rfl
       have q26 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q19 3 q7 28835478899 rfl rfl
       have q27 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q7 q9
       have q28 := RankCircuits.Tropic.Lin.radd RankCircuits.Mist.kit q19 q10 (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 4)) q24 q9 (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 5)) q25 q7 (RankCircuits.Tropic.Pack.spot
         (Nat.pow 28835478899 3)) q26 q27
       have q29 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q19 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 4)) (RankCircuits.Tropic.Pack.spot
         (Nat.pow 28835478899 5))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 3)))) q28
       have q30 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q19 2 q6 28835478899 rfl rfl
       have q31 := RankCircuits.Tropic.Lin.radd _ _ _ _ q30 _ _ q20 _ _ q26 rfl
       have q32 := RankCircuits.Tropic.Lin.rzTimes RankCircuits.Mist.kit q19 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 2)) (RankCircuits.Tropic.Pack.spot
         (Nat.pow 28835478899 0))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 3)))) q31 50000
       have q33 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q32 _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q29 50000)
       have q34 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q19 7 (Real.log q11) 28835478899 rfl rfl
       have q35 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log q11) q9
       have q36 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q19 6 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q11) q9) 28835478899 rfl rfl
       have q37 := RankCircuits.Tropic.Lin.radd _ _ _ _ q36 _ _ q25 _ _ q34 q35
       have q38 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q19 8 (Real.log q12) 28835478899 rfl rfl
       have q39 := RankCircuits.Tropic.Lin.rscale _ _ _ _ q38 _ _ q21 _ _ (RankCircuits.Mist.Rule.log_pow q3 38)
       have q40 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q37 50000) _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q39 50000)
       have q41 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q19 9 q13 28835478899 rfl rfl
       have q42 := RankCircuits.Tropic.Lin.radd _ _ _ _ q30 _ _ q38 _ _ q41 (@Eq.refl ℝ q13)
       have q43 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q19 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 2)) (RankCircuits.Tropic.Pack.spot
         (Nat.pow 28835478899 8))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 9)))) q42
       have q44 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q19 10 q16 28835478899 rfl rfl
       have q45 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q19 11 q15 28835478899 rfl rfl
       have q46 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q13 q15
       have q47 := RankCircuits.Tropic.Lin.radd _ _ _ _ q44 _ _ q45 _ _ q41 q46
       have q48 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q43 50000) _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q47 50000)
       have q49 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q23 _ q33) _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q40 _ q48)
       have q50 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q19 13 (Real.log F.b) 28835478899 rfl rfl
       have q51 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q15 (Real.log F.b)
       have q52 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q19 12 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q15 (Real.log F.b)) 28835478899 rfl rfl
       have q53 := RankCircuits.Tropic.Lin.radd _ _ _ _ q52 _ _ q50 _ _ q45 q51
       have q54 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log F.b) (Real.log q11)
       have q55 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ q19 14 _ 28835478899 rfl rfl) _ _ q34 _ _ q50 q54
       have q56 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q53 50000) _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q55 50000)
       have q57 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q19 15 (RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2))) 28835478899 rfl rfl
       have q58 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q19 16 (Real.log (RankCircuits.Mist.Rule.nat 2)) 28835478899 rfl rfl
       have q59 := RankCircuits.Mist.Rule.scale_row (Real.log (RankCircuits.Mist.Rule.nat 2)) 100000
       have q60 := RankCircuits.Tropic.Lin.rscale RankCircuits.Mist.kit q19 (RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2))) (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 15)) q57 (Real.log
         (RankCircuits.Mist.Rule.nat 2)) (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 16)) q58 1 100000 q59
       have q61 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q19 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 15)) 1) (RankCircuits.Tropic.Pack.swap
         (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 16)) 100000))) q60
       have q62 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q61 3) _ (@RankCircuits.Tropic.Lin.rzTimes _ q19 _ (@RankCircuits.Tropic.Lin.rscale _ q19 _ _
         (@RankCircuits.Tropic.spot_intro _ q19 17 _ 28835478899 rfl rfl) q11 _ (@RankCircuits.Tropic.spot_intro _ q19 18 q11 28835478899 rfl rfl) 1 69314 (@RankCircuits.Mist.Rule.scale_row q11 69314)) 207945)
       have q63 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q19 19 q17 28835478899 rfl rfl
       have q64 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q19 17 (RankCircuits.Mist.Rule.scale 69314 q11) 28835478899 rfl rfl
       have q65 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2))) (RankCircuits.Mist.Rule.scale 69314 q11)
       have q66 := RankCircuits.Tropic.Lin.radd _ _ _ _ q63 _ _ q64 _ _ q57 q65
       have q67 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q19 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 19)) (RankCircuits.Tropic.Pack.spot
         (Nat.pow 28835478899 17))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 15)))) q66
       have q68 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q19 20 (RankCircuits.Mist.Rule.scale 69315 q11) 28835478899 rfl rfl
       have q69 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q19 18 q11 28835478899 rfl rfl
       have q70 := RankCircuits.Tropic.Lin.rscale RankCircuits.Mist.kit q19 (RankCircuits.Mist.Rule.scale 69315 q11) (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 20)) q68 q11 (RankCircuits.Tropic.Pack.spot
         (Nat.pow 28835478899 18)) q69 1 69315 (RankCircuits.Mist.Rule.scale_row q11 69315)
       have q71 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q19 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 20)) 1) (RankCircuits.Tropic.Pack.swap
         (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 18)) 69315))) q70
       have q72 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q67 207945) _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q71 207942)
       have q73 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q19 21 q18 28835478899 rfl rfl
       have q74 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2))) (RankCircuits.Mist.Rule.scale 69315 q11)
       have q75 := RankCircuits.Tropic.Lin.radd _ _ _ _ q73 _ _ q68 _ _ q57 q74
       have q76 := RankCircuits.Tropic.Lin.rzTimes RankCircuits.Mist.kit q19 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 21)) (RankCircuits.Tropic.Pack.spot
         (Nat.pow 28835478899 20))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 15)))) q75 207942
       have q77 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log (RankCircuits.Mist.Rule.nat 2)) (Real.log q3)
       have q78 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ q19 22 _ 28835478899 rfl rfl) _ _ q21 _ _ q58 q77
       have q79 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q76 _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q78 300000)
       have q80 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q56 _ q62) _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q72 _ q79)
       have q81 := RankCircuits.Tropic.Lin.ofZero _ _ true q17 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q49 _ q80)
       have q83 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q11 q8
       have q85 := RankCircuits.Tropic.Op.ltNot RankCircuits.Mist.kit q8 q11
       have q89 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit q3 q5 16 rfl
       have q94 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit q3 q5 31 rfl
       have q97 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit (RankCircuits.Mist.Rule.nat 2) q3
       have q98 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       have q99 := @Iff.mp (2 ≤ s F) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Mist.Rule.nat 2) q3)) q97 (@two E F)
       have q101 := fun (q93 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q5) => have q95 := (@Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q5)
         (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q3) q94 q93 :); have q96 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q3 true q95 :); have q100 := (RankCircuits.Mist.Rule.bridge_nn
         (RankCircuits.Mist.Rule.nat 2) q3 true q99 q96 :); (RankCircuits.Mist.Rule.pos_nat _ q100 :)
       have q107 := RankCircuits.Tropic.Step.pos_one RankCircuits.Mist.kit
       have q112 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit q3 q12 37 rfl
       have q116 := fun (q111 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q12) => have q113 := (@Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q12)
         (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q3) q112 q111 :); have q114 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q3 true q113 :); have q115 := (RankCircuits.Mist.Rule.bridge_nn
         (RankCircuits.Mist.Rule.nat 2) q3 true q99 q114 :); (RankCircuits.Mist.Rule.pos_nat _ q115 :)
       have q124 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit q3 q12 19 rfl
       have q125 := RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q2 q12 q14 rfl false false (@And.left _ _ (@Model.rho_basic _ _ _)) q124
       have q128 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q14 F.b
       have q129 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q14 F.b)) q128 h
       have q137 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit F.b q11
       have q138 := @Iff.mp (F.b ≤ 1) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit F.b q11)) q137 (@small E F)
       have q140 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q19 14 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log F.b) (Real.log q11)) 28835478899 rfl rfl
       have q144 := RankCircuits.Tropic.Step.sign_cover RankCircuits.Mist.kit q18 RankCircuits.Mist.Rule.log_two_upper
       have q145 := RankCircuits.Tropic.Lin.ofGood RankCircuits.Mist.kit q19 true q17 true q18 (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 21)) q73 q144
       have q146 := RankCircuits.Tropic.Lin.times RankCircuits.Mist.kit q19 true q17 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 21))) q145 207942
       have q147 := RankCircuits.Mist.Rule.bridge_lr (RankCircuits.Mist.Rule.nat 2) q3 false q99 (RankCircuits.Mist.Rule.pos_nat 0)
       have q148 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q19 22 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log (RankCircuits.Mist.Rule.nat 2)) (Real.log q3)) 28835478899 rfl rfl
       have q149 := RankCircuits.Tropic.Lin.ofGood _ _ true q17 true _ _ q148 q147
       have q150 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 22))) q149 300000
       have q151 := RankCircuits.Tropic.Lin.plus RankCircuits.Mist.kit q19 true q17 (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 21))) 207942) q146
         (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 22))) 300000) q150
       have q155 := fun (q1 : ¬q4 < 1) => have q86 := (fun (q84 : ¬RankCircuits.Tropic.Op.le RankCircuits.Mist.kit q11 q8) => q1 (@Iff.mpr (q4 < 1) _ q85 q84) :); have q87 := (@Iff.mp _
         (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q11 q8)) q83 (byContradiction q86) :); have q92 := (fun
         (q82 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q2) => have q88 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q2 true q82 :);
         have q90 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q2 q5 q8 (@Eq.refl ℝ q8) true false q88 q89 :); have q91 := (RankCircuits.Mist.Rule.bridge_nn q11 q8 true q87 q90 :);
         (RankCircuits.Tropic.Step.pos_one _ q91 :) :); have q102 := (RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q2 q5 q8 rfl q92 q101 :); have q103 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q10 false
         (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q102) :); have q104 := (RankCircuits.Tropic.Lin.ofGood _ _ _ q17 _ _ _ q24 q103 :); have q105 := (RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot
         (Nat.pow 28835478899 4)) q104 50000 :); have q106 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q81 _ q105 :); have q108 := (RankCircuits.Mist.Rule.bridge_lr q11 q8 false q87 q107 :);
         have q109 := (RankCircuits.Tropic.Lin.ofGood _ _ true q17 true _ _ q36 q108 :); have q110 := (RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
         (Nat.pow 28835478899 6))) q109 50000 :); have q117 := (RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q2 q12 q14 rfl q92 q116 :); have q118 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q16 true
         (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q117) :); have q119 := (RankCircuits.Tropic.Lin.ofGood RankCircuits.Mist.kit q19 true q17 true q16 (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 10)) q44 q118 :);
         have q120 := (RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 10))) q119 50000 :); have q121 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q110 _ q120 :);
         have q122 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q106 _ q121 :); have q127 := (fun (q123 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q14) =>
         RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q2 q12 q14 rfl q92 q116 (RankCircuits.Tropic.Step.sign_zero _ _ q125 q123) :); have q130 := (RankCircuits.Mist.Rule.bridge_lr q14 F.b false q129 q127 :);
         have q131 := (RankCircuits.Tropic.Lin.ofGood _ _ true q17 true _ _ q52 q130 :); have q132 := (RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
         (Nat.pow 28835478899 12))) q131 50000 :); have q136 := (fun (q133 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true F.b) => have q134 := (RankCircuits.Mist.Rule.bridge_nn q14 F.b true q129 q133 :);
         (RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q2 q12 q14 rfl q92 q116 (RankCircuits.Tropic.Step.sign_zero _ _ q125 q134) :) :); have q139 := (RankCircuits.Mist.Rule.bridge_lr F.b q11 false q138 q136 :);
         have q141 := (RankCircuits.Tropic.Lin.ofGood _ _ true q17 true _ _ q140 q139 :); have q142 := (RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
         (Nat.pow 28835478899 14))) q141 50000 :); have q143 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q132 _ q142 :); have q152 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q143 _ q151 :);
         have q153 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q122 _ q152 :); (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit q19 true q17 true (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 19))
                                                                                 (@RankCircuits.Tropic.spot_intro _ _ 19 _ 28835478899 rfl rfl) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                                                                                 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 0)) 1) (RankCircuits.Tropic.Pack.swap
                                                                                 (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 1)) 32)))) 50000) (RankCircuits.Tropic.Pack.plus
                                                                                 (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 2))
                                                                                 (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 0))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 3)))) 50000)
                                                                                 (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                                                                                 (Nat.pow 28835478899 4)) (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 5))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                 (Nat.pow 28835478899 3))))) 50000))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                                                                                 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 6)) (RankCircuits.Tropic.Pack.spot
                                                                                 (Nat.pow 28835478899 5))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 7)))) 50000) (RankCircuits.Tropic.Pack.times
                                                                                 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 8)) 1) (RankCircuits.Tropic.Pack.swap
                                                                                 (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 1)) 38))) 50000)) (RankCircuits.Tropic.Pack.plus
                                                                                 (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                                                                                 (Nat.pow 28835478899 2)) (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 8))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                 (Nat.pow 28835478899 9))))) 50000) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                                                                                 (Nat.pow 28835478899 10)) (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 11))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                 (Nat.pow 28835478899 9)))) 50000)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                 (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 12))
                                                                                 (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 13))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 11)))) 50000)
                                                                                 (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 14))
                                                                                 (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 7))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 13)))) 50000))
                                                                                 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                                                                                 (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 15)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                                                                                 (Nat.pow 28835478899 16)) 100000)))) 3) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                                                                                 (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 17)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                                                                                 (Nat.pow 28835478899 18)) 69314))) 207945))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                                                                                 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 19))
                                                                                 (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 17))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 15))))) 207945)
                                                                                 (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                                                                                 (Nat.pow 28835478899 20)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                                                                                 (Nat.pow 28835478899 18)) 69315)))) 207942)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus
                                                                                 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 21)) (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 20)))
                                                                                 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 15)))) 207942) (RankCircuits.Tropic.Pack.times
                                                                                 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 22)) (RankCircuits.Tropic.Pack.spot
                                                                                 (Nat.pow 28835478899 1))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 16)))) 300000))))) (RankCircuits.Tropic.Pack.times
                                                                                 (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 4)) 50000)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                                                                                 (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 6))) 50000) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                 (Nat.pow 28835478899 10))) 50000))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                                                                                 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 12))) 50000) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                                                                                 (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 14))) 50000)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                                                                                 (RankCircuits.Tropic.Pack.spot (Nat.pow 28835478899 21))) 207942) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                 (Nat.pow 28835478899 22))) 300000)))) q153 207944 (@RankCircuits.Tropic.checked _ q19 _ 28835478899 rfl rfl) RankCircuits.Mist.Rule.log_two_lower :)
       exact byContradiction q155)
    refine ⟨(xy_jump hne ht).1.inv.reg, ?_⟩
    rw [eval_inv]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := eval (x E) (X + -Z)
     let q3 := DFunLike.coe (World.v (w F)) q2⁻¹
     let q4 := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit F.b 2
     let q5 := Geo.slack E (w F)
     let q6 := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit q5 20
     let q7 := RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q6
     let q8 := RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q4) (Real.log q7)
     let q9 := RankCircuits.Tropic.Op.div RankCircuits.Mist.kit q4 q6
     let q10 := Real.log q9
     let q11 := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q8 q10
     let q12 := Real.log q3
     let q13 := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q12 q10
     let q14 := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit q5 38
     let q15 := Model.rho E.toModel (w F) (X + -Z)
     let q16 := Real.log q15
     let q17 := RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q16 (Real.log q14)
     let q18 := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q15 q14
     let q19 := Real.log q18
     let q20 := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q17 q19
     let q21 := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit q15 2
     let q22 := DFunLike.coe (World.v (w F)) q2
     let q23 := RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q22) (Real.log q21)
     let q24 := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q22 q21
     let q25 := Real.log q24
     let q26 := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q23 q25
     let q27 := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit q5 3
     let q28 := RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q25 (Real.log q27)
     let q29 := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q24 q27
     let q30 := Real.log q29
     let q31 := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q28 q30
     let q32 := RankCircuits.Tropic.Step.one RankCircuits.Mist.kit
     let q33 := RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q22
     let q34 : (RankCircuits.Tropic.Basis RankCircuits.Mist.kit) := { base := 435, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => Real.log F.b) fun h =>
                                                                        Real.log q6)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log q5) fun h => Real.log q7)
                                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => q8)))
                                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => q11)
                                                                        fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q13) fun h => q12)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12
                                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => Real.log q14) fun h => q16) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => q17) fun h =>
                                                                        q20)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15
       (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q19 (Real.log F.b)) fun h => Real.log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19
       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => Real.log q22) fun h => q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (fun h => q26) fun h => q25))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25
       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (fun h => Real.log q27) fun h => q28) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => q31) fun h => q30))
       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q32) q30) fun h => Real.log q32)
       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h => Real.log q33) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q32) (Real.log q5))))) }
     have q35 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q34 0 (Real.log q4) 435 rfl rfl
     have q36 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q34 1 (Real.log F.b) 435 rfl rfl
     have q37 := RankCircuits.Tropic.Lin.rscale _ _ _ _ q35 _ _ q36 _ _ (RankCircuits.Mist.Rule.log_pow F.b 2)
     have q38 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q34 2 (Real.log q6) 435 rfl rfl
     have q39 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q34 3 (Real.log q5) 435 rfl rfl
     have q40 := RankCircuits.Tropic.Lin.rscale RankCircuits.Mist.kit q34 (Real.log q6) (RankCircuits.Tropic.Pack.spot (Nat.pow 435 2)) q38 (Real.log q5) (RankCircuits.Tropic.Pack.spot (Nat.pow 435 3)) q39 1 20
       (RankCircuits.Mist.Rule.log_pow q5 20)
     have q41 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q34 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 435 2)) 1) (RankCircuits.Tropic.Pack.swap
       (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 435 3)) 20))) q40
     have q42 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q34 7 q11 435 rfl rfl
     have q43 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q34 8 q10 435 rfl rfl
     have q44 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q34 6 q8 435 rfl rfl
     have q45 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q8 q10
     have q46 := RankCircuits.Tropic.Lin.radd RankCircuits.Mist.kit q34 q11 (RankCircuits.Tropic.Pack.spot (Nat.pow 435 7)) q42 q10 (RankCircuits.Tropic.Pack.spot (Nat.pow 435 8)) q43 q8 (RankCircuits.Tropic.Pack.spot
       (Nat.pow 435 6)) q44 q45
     have q47 := RankCircuits.Tropic.Lin.rzNeg _ _ _ (@RankCircuits.Tropic.Lin.radd _ q34 _ _ q35 _ _ (@RankCircuits.Tropic.spot_intro _ q34 4 _ 435 rfl rfl) q8 _ q44 rfl)
     have q48 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.radd _ q34 _ _ (@RankCircuits.Tropic.spot_intro _ q34 4 _ 435 rfl rfl) _ _ q38 _ _ (@RankCircuits.Tropic.spot_intro _ q34 5 _ 435 rfl rfl)
       (@RankCircuits.Mist.Rule.log_inv q6)) _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q47 _ q46)
     have q49 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q37 _ q41) _ q48
     have q50 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q34 9 q13 435 rfl rfl
     have q51 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q34 10 q12 435 rfl rfl
     have q52 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q12 q10
     have q53 := RankCircuits.Tropic.Lin.radd RankCircuits.Mist.kit q34 q13 (RankCircuits.Tropic.Pack.spot (Nat.pow 435 9)) q50 q10 (RankCircuits.Tropic.Pack.spot (Nat.pow 435 8)) q43 q12 (RankCircuits.Tropic.Pack.spot
       (Nat.pow 435 10)) q51 q52
     have q54 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q34 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 435 9)) (RankCircuits.Tropic.Pack.spot (Nat.pow 435 8)))
       (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 435 10)))) q53
     have q55 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q34 11 (Real.log q14) 435 rfl rfl
     have q56 := RankCircuits.Tropic.Lin.rscale _ _ _ _ q55 _ _ q39 _ _ (RankCircuits.Mist.Rule.log_pow q5 38)
     have q57 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q54 _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q56 2)
     have q58 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q34 12 q16 435 rfl rfl
     have q59 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q34 13 q17 435 rfl rfl
     have q60 := RankCircuits.Tropic.Lin.radd _ _ _ _ q58 _ _ q55 _ _ q59 (@Eq.refl ℝ q17)
     have q61 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q34 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 435 12)) (RankCircuits.Tropic.Pack.spot (Nat.pow 435 11)))
       (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 435 13)))) q60
     have q62 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q34 14 q20 435 rfl rfl
     have q63 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q34 15 q19 435 rfl rfl
     have q64 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q17 q19
     have q65 := RankCircuits.Tropic.Lin.radd _ _ _ _ q62 _ _ q63 _ _ q59 q64
     have q66 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q19 (Real.log F.b)
     have q67 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q34 16 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q19 (Real.log F.b)) 435 rfl rfl
     have q68 := RankCircuits.Tropic.Lin.radd _ _ _ _ q67 _ _ q36 _ _ q63 q66
     have q69 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q65 2) _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q68 2)
     have q70 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q61 2) _ q69
     have q71 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q49 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q57 _ q70)
     have q72 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ q34 _ (@RankCircuits.Tropic.Lin.rscale _ q34 _ _ (@RankCircuits.Tropic.spot_intro _ q34 17 _ 435 rfl rfl) q16 _ q58 1 2
       (@RankCircuits.Mist.Rule.log_pow q15 2))) _ (@RankCircuits.Tropic.Lin.radd _ q34 _ _ (@RankCircuits.Tropic.spot_intro _ q34 18 _ 435 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q34 17 _ 435 rfl rfl) q23 _
       (@RankCircuits.Tropic.spot_intro _ q34 19 q23 435 rfl rfl) rfl)
     have q73 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q34 21 q25 435 rfl rfl
     have q74 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q34 22 (Real.log q27) 435 rfl rfl
     have q75 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q34 23 q28 435 rfl rfl
     have q76 := RankCircuits.Tropic.Lin.radd _ _ _ _ q73 _ _ q74 _ _ q75 (@Eq.refl ℝ q28)
     have q77 := RankCircuits.Tropic.Lin.rscale _ _ _ _ q74 _ _ q39 _ _ (RankCircuits.Mist.Rule.log_pow q5 3)
     have q78 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q77) _ q76
     have q79 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q34 20 q26 435 rfl rfl
     have q80 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q34 19 q23 435 rfl rfl
     have q81 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q23 q25
     have q82 := RankCircuits.Tropic.Lin.radd RankCircuits.Mist.kit q34 q26 (RankCircuits.Tropic.Pack.spot (Nat.pow 435 20)) q79 q25 (RankCircuits.Tropic.Pack.spot (Nat.pow 435 21)) q73 q23 (RankCircuits.Tropic.Pack.spot
       (Nat.pow 435 19)) q80 q81
     have q83 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q34 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 435 20)) (RankCircuits.Tropic.Pack.spot (Nat.pow 435 21)))
       (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 435 19)))) q82
     have q84 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q72 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q83 _ q78)
     have q85 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q34 24 q31 435 rfl rfl
     have q86 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q34 25 q30 435 rfl rfl
     have q87 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q28 q30
     have q88 := RankCircuits.Tropic.Lin.radd _ _ _ _ q85 _ _ q86 _ _ q75 q87
     have q89 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q34 27 (Real.log q32) 435 rfl rfl
     have q90 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log q32) q30
     have q91 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q34 26 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q32) q30) 435 rfl rfl
     have q92 := RankCircuits.Tropic.Lin.radd _ _ _ _ q91 _ _ q86 _ _ q89 q90
     have q93 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q88) _ q92
     have q94 := RankCircuits.Tropic.Lin.rzNeg _ _ _ (@RankCircuits.Tropic.Lin.req _ q34 q12 _ q51 _ _ (@RankCircuits.Tropic.spot_intro _ q34 28 _ 435 rfl rfl) (@RankCircuits.Mist.Rule.eq_log q3 q33 (@RankCircuits.Mist.Abs.inv _ _ _ q2)))
     have q95 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log q32) (Real.log q5)
     have q96 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ q34 29 _ 435 rfl rfl) _ _ q39 _ _ q89 q95
     have q97 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q94 _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q96 53)
     have q98 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ q34 _ (@RankCircuits.Tropic.Lin.radd _ q34 _ _ (@RankCircuits.Tropic.spot_intro _ q34 28 _ 435 rfl rfl) _ _
       (@RankCircuits.Tropic.spot_intro _ q34 18 _ 435 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q34 5 _ 435 rfl rfl) (@RankCircuits.Mist.Rule.log_inv q22))) _ q97
     have q99 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q84 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q93 _ q98)
     have q100 := RankCircuits.Tropic.Lin.ofZero _ _ true q13 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q71 _ q99)
     have q101 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit q4 q6
     have q104 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit q15 q21 1 rfl
     have q107 := RankCircuits.Tropic.Step.pow_odd RankCircuits.Mist.kit q5 q27 1 rfl false
     let q110 := Model.rho E.toModel (w F) Z
     have q111 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q110 q32
     have q112 := @Iff.mp (q110 ≤ 1) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q110 q32)) q111 (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ _ Z)))
     have q114 := fun (q109 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q32) => RankCircuits.Mist.Rule.bridge_np q110 q32 true q112 q109 (@And.left _ _ (@Model.rho_basic _ _ Z))
     have q116 := fun (q108 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q5) => RankCircuits.Mist.Rule.bridge_np q32 q5 true (@Iff.mp _ _ (@RankCircuits.Tropic.Op.leSub _ q32 q5) (@And.left _ _ (@Geo.slack_basic E _))) q108
       (byContradiction q114)
     have q119 := fun (q103 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q15) => have q105 := (@Iff.mpr (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q21)
       (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q15) q104 q103 :); have q106 := (RankCircuits.Tropic.Step.prod_sign _ q22 _ q24 rfl false _ (@And.left _ _ (@RankCircuits.Mist.Abs.basic _ _ _ q2))
       (RankCircuits.Tropic.Step.of_zero _ _ true q105) :); have q117 := (RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl true _ q106 (Iff.mpr q107 (byContradiction q116)) :); have q118 := (RankCircuits.Mist.Rule.bridge_nn q32 q29 true
       (@Iff.mp _ _ (@RankCircuits.Tropic.Op.leSub _ q32 q29) (@x_lower E _ _ hne ht)) q117 :); (RankCircuits.Tropic.Step.pos_one _ q118 :)
     have q121 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q122 := RankCircuits.Mist.Rule.eq_sign _ (RankCircuits.Mist.Rule.nat 2) true (World.loss_inf F.e 2)
     have q123 := RankCircuits.Tropic.Step.pow_odd RankCircuits.Mist.kit q5 q27 1 rfl true
     have q124 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit q5 q27 2 rfl
     have q125 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit q5 q14 37 rfl
     let q129 := World.loss (w F) 2
     have q130 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q129 q5
     have q131 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q129 q5)) q130 (@And.right _ _ (@Geo.slack_basic E _))
     have q134 := fun (q120 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q14) => have q126 := (@Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q14)
       (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q5) q125 q120 :); have q127 := (@Iff.mpr (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q27)
       (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q5) q124 q126 :); have q128 := (Iff.mp q123 (RankCircuits.Tropic.Step.of_zero _ _ true q127) :); have q132 := (RankCircuits.Mist.Rule.bridge_nn q129 q5 true q131 q128 :);
       have q133 := (@Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q129) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Mist.Rule.nat 2)) q122 q132 :); (RankCircuits.Mist.Rule.pos_nat _ q133 :)
     have q135 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit q5 q14 19 rfl
     have q136 := RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q15 q14 q18 rfl false false (@And.left _ _ (@Model.rho_basic _ _ _)) q135
     have q140 := fun (q102 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q4) => have q137 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit F.b true (@Iff.mp _ _
       (@RankCircuits.Tropic.Step.pow_zero_link _ _ q4 1 rfl) q102) :); have q138 := (RankCircuits.Mist.Rule.bridge_nn q18 F.b true (@Iff.mp _ _ (@RankCircuits.Tropic.Op.leSub _ q18 _) h) q137 :);
       (RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q15 q14 q18 (@Eq.refl ℝ q18) q119 q134 (RankCircuits.Tropic.Step.sign_zero _ _ q136 q138) :)
     have q142 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit q5 q6 19 rfl
     have q148 := fun (q141 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q7) => have q143 := (@Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q6)
       (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q5) q142 (@Iff.mp _ _ (@RankCircuits.Tropic.Step.inv_good _ q6 q7 rfl _ _) q141) :); have q144 := (@Iff.mpr (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q27)
       (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q5) q124 q143 :); have q145 := (Iff.mp q123 (RankCircuits.Tropic.Step.of_zero _ _ true q144) :); have q146 := (RankCircuits.Mist.Rule.bridge_nn q129 q5 true q131 q145 :);
       have q147 := (@Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q129) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Mist.Rule.nat 2)) q122 q146 :); (RankCircuits.Mist.Rule.pos_nat _ q147 :)
     have q149 := RankCircuits.Tropic.Step.prod_nz _ _ _ _ q101 q140 q148
     have q150 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q11 true (RankCircuits.Mist.Rule.log_mul _ _ _ q101 q149)
     have q151 := RankCircuits.Tropic.Lin.ofGood _ _ _ q13 _ _ _ q42 q150
     have q152 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q100 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 435 7))) q151
     have q153 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q15 q14 q18 (@Eq.refl ℝ q18) q119 q134
     have q154 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q20 true (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q153)
     have q155 := RankCircuits.Tropic.Lin.ofGood RankCircuits.Mist.kit q34 true q13 true q20 (RankCircuits.Tropic.Pack.spot (Nat.pow 435 14)) q62 q154
     have q156 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 435 14))) q155 2
     have q159 := fun (q157 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q18) => RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q15 q14 q18 (@Eq.refl ℝ q18) q119 q134 (RankCircuits.Tropic.Step.sign_zero _ _ q136 q157)
     have q160 := RankCircuits.Mist.Rule.bridge_lr q18 F.b false (@Iff.mp _ _ (@RankCircuits.Tropic.Op.leSub _ q18 _) h) q159
     have q161 := RankCircuits.Tropic.Lin.ofGood _ _ true q13 true _ _ q67 q160
     have q162 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 435 16))) q161 2
     have q163 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q156 _ q162
     have q164 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q152 _ q163
     have q169 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit F.b q4 1 rfl
     have q170 := RankCircuits.Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q7) true false
     have q171 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit q5 q6 10 rfl
     have q172 := RankCircuits.Tropic.Step.prod_sign _ _ _ _ q101 false _ q169 (Iff.mpr q170 q171)
     have q173 := @RankCircuits.Mist.Abs.inv ℂ Complex.instField (World.v (w F)) q2
     have q174 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q22 q33 rfl true true
     have q184 := fun (q180 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q21) => have q181 := (RankCircuits.Tropic.Step.prod_sign _ q22 _ q24 rfl false _ (@And.left _ _ (@RankCircuits.Mist.Abs.basic _ _ _ q2))
       (RankCircuits.Tropic.Step.of_zero _ _ true q180) :); have q182 := (RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl true _ q181 (Iff.mpr q107 (byContradiction q116)) :); have q183 := (RankCircuits.Mist.Rule.bridge_nn q32 q29 true
       (@Iff.mp _ _ (@RankCircuits.Tropic.Op.leSub _ q32 q29) (@x_lower E _ _ hne ht)) q182 :); (RankCircuits.Tropic.Step.pos_one _ q183 :)
     have q191 := fun (q188 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q27) => have q189 := (RankCircuits.Mist.Rule.bridge_nn q129 q5 true q131 (@Iff.mp _ _ q123 (@RankCircuits.Tropic.Step.of_zero _ q27 _ q188)) :);
       have q190 := (@Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q129) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Mist.Rule.nat 2)) q122 q189 :); (RankCircuits.Mist.Rule.pos_nat _ q190 :)
     have q196 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (Real.log q32) false Real.log_one
     have q197 := RankCircuits.Tropic.Lin.ofGood _ _ _ q13 _ _ _ q89 q196
     have q198 := RankCircuits.Tropic.Lin.times RankCircuits.Mist.kit q34 true q13 (RankCircuits.Tropic.Pack.spot (Nat.pow 435 27)) q197 54
     have q199 := RankCircuits.Tropic.Step.pos_one RankCircuits.Mist.kit
     have q200 := RankCircuits.Mist.Rule.bridge_lr q32 q29 false (@Iff.mp _ _ (@RankCircuits.Tropic.Op.leSub _ q32 q29) (@x_lower E _ _ hne ht)) q199
     have q201 := RankCircuits.Tropic.Lin.ofGood _ _ true q13 true _ _ q91 q200
     have q202 := RankCircuits.Mist.Rule.bridge_lr q32 q5 false (@Iff.mp _ _ (@RankCircuits.Tropic.Op.leSub _ q32 q5) (@And.left _ _ (@Geo.slack_basic E _))) q199
     have q203 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q34 29 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q32) (Real.log q5)) 435 rfl rfl
     have q204 := RankCircuits.Tropic.Lin.ofGood _ _ true q13 true _ _ q203 q202
     have q205 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 435 29))) q204 53
     have q206 := RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 435 26))) q201 _ q205
     have q207 := RankCircuits.Tropic.Lin.plus RankCircuits.Mist.kit q34 true q13 (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 435 27)) 54) q198 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap
       (RankCircuits.Tropic.Pack.spot (Nat.pow 435 26))) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 435 29))) 53)) q206
     have q212 := fun (q210 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q9) => RankCircuits.Tropic.Step.prod_nz _ _ _ _ q101 q140 q148 (RankCircuits.Tropic.Step.sign_zero _ _ q172 q210)
     have q215 := fun (q1 : ¬q3 ≤ inner F) => have q168 := (fun (q166 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q3 q9)) => q1 (@Iff.mpr _ _
       (@RankCircuits.Tropic.Op.leSub _ q3 q9) q166) :); have q179 := (fun (q165 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q22) => have q175 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q22 true q165 :);
       have q176 := (@Iff.mpr (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q33) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q22) q174 q175 :); have q177 := (@Iff.mpr
       (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q3) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q33) (RankCircuits.Mist.Rule.eq_sign _ _ true q173) q176 :);
       (RankCircuits.Mist.Rule.bridge_pn q3 q9 false q168 q172 q177 :) :); have q185 := (RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q22 q21 q24 (@Eq.refl ℝ q24) q179 q184 :);
       have q186 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q26 false (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q185) :); have q187 := (RankCircuits.Tropic.Lin.ofGood _ _ _ q13 _ _ _ q79 q186 :);
       have q192 := (RankCircuits.Tropic.Step.prod_nz _ _ _ _ rfl q185 q191 :); have q193 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q31 false (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q192) :);
       have q194 := (RankCircuits.Tropic.Lin.ofGood RankCircuits.Mist.kit q34 true q13 false q31 (RankCircuits.Tropic.Pack.spot (Nat.pow 435 24)) q85 q193 :); have q195 := (RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.spot
       (Nat.pow 435 20)) q187 (RankCircuits.Tropic.Pack.spot (Nat.pow 435 24)) q194 :); have q208 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q195 _ q207 :); have q209 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q164 _ q208 :);
       have q213 := (RankCircuits.Mist.Rule.bridge_s q3 q9 false q168 q212 :); (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit q34 true q13 true (RankCircuits.Tropic.Pack.spot (Nat.pow 435 9))
                                                                                  (@RankCircuits.Tropic.spot_intro _ _ 9 _ 435 rfl rfl) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 435 0)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times
                                                                                  (RankCircuits.Tropic.Pack.spot (Nat.pow 435 1)) 2))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                                                                                  (RankCircuits.Tropic.Pack.spot (Nat.pow 435 2)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                                                                                  (Nat.pow 435 3)) 20))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                                                                                  (Nat.pow 435 4)) (RankCircuits.Tropic.Pack.spot (Nat.pow 435 2))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 435 5))))
                                                                                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                                                                                  (Nat.pow 435 0)) (RankCircuits.Tropic.Pack.spot (Nat.pow 435 4))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 435 6)))))
                                                                                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 435 7)) (RankCircuits.Tropic.Pack.spot (Nat.pow 435 8)))
                                                                                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 435 6))))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 435 9))
                                                                                  (RankCircuits.Tropic.Pack.spot (Nat.pow 435 8))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 435 10)))))
                                                                                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 435 11)) 1)
                                                                                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 435 3)) 38))) 2)) (RankCircuits.Tropic.Pack.plus
                                                                                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                                                                                  (Nat.pow 435 12)) (RankCircuits.Tropic.Pack.spot (Nat.pow 435 11))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 435 13))))) 2)
                                                                                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                                                                                  (Nat.pow 435 14)) (RankCircuits.Tropic.Pack.spot (Nat.pow 435 15))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 435 13)))) 2)
                                                                                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 435 16))
                                                                                  (RankCircuits.Tropic.Pack.spot (Nat.pow 435 1))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 435 15)))) 2)))))
                                                                                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                                                                                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 435 17)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times
                                                                                  (RankCircuits.Tropic.Pack.spot (Nat.pow 435 12)) 2)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                                                                                  (Nat.pow 435 18)) (RankCircuits.Tropic.Pack.spot (Nat.pow 435 17))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 435 19)))))
                                                                                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                                                                                  (Nat.pow 435 20)) (RankCircuits.Tropic.Pack.spot (Nat.pow 435 21))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 435 19)))))
                                                                                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                                                                                  (Nat.pow 435 22)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 435 3)) 3))))
                                                                                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 435 21)) (RankCircuits.Tropic.Pack.spot
                                                                                  (Nat.pow 435 22))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 435 23))))))) (RankCircuits.Tropic.Pack.plus
                                                                                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                                                                                  (Nat.pow 435 24)) (RankCircuits.Tropic.Pack.spot (Nat.pow 435 25))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 435 23)))))
                                                                                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 435 26)) (RankCircuits.Tropic.Pack.spot
                                                                                  (Nat.pow 435 25))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 435 27))))) (RankCircuits.Tropic.Pack.plus
                                                                                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 435 28))
                                                                                  (RankCircuits.Tropic.Pack.spot (Nat.pow 435 18))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 435 5)))))
                                                                                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 435 10))
                                                                                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 435 28))))) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus
                                                                                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 435 29)) (RankCircuits.Tropic.Pack.spot (Nat.pow 435 3)))
                                                                                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 435 27)))) 53)))))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                  (Nat.pow 435 7)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                  (Nat.pow 435 14))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 435 16))) 2)))
                                                                                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 435 20)) (RankCircuits.Tropic.Pack.spot
                                                                                  (Nat.pow 435 24))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 435 27)) 54)
                                                                                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 435 26))) (RankCircuits.Tropic.Pack.times
                                                                                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 435 29))) 53))))) q209 0 (@RankCircuits.Tropic.checked _ q34 _ 435 rfl rfl) q213 :)
     exact byContradiction q215)
  exact ⟨fun hx => (reg_shift ..).mpr (both _ hx).1,
    fun hx => by rw [eval_shift]; exact (both _ hx).2⟩

variable (m : ℕ) [NeZero m]

def cost (m : ℕ) := (F.s ^ 14 / F.r) * m

lemma cost_big : E.slack F.w ^ 14 / F.r ≤ F.cost m := by
  have : (1:ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Geo.slack E (w F)
   let q3 := q2 ^ 14 / r F
   let q4 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit q2 14
   let q5 : ℝ := RankCircuits.Tropic.Op.div RankCircuits.Mist.kit q4 (r F)
   let q6 := Real.log q5
   let q7 : ℝ := RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q6 (Real.log (Nat.cast m))
   let q8 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q5 (@Nat.cast Real Real.instNatCast m)
   let q9 := Real.log q8
   let q10 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q7 q9
   let q11 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q6 q9
   let q12 : (RankCircuits.Tropic.Basis RankCircuits.Mist.kit) := { base := 17, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                      (fun h => q6) fun h => Real.log (Nat.cast m)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => q7) fun h => q10))
                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => q9) fun h => q11)
     (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (Real.log (Nat.cast m))) fun h => Real.log
     (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit))) }
   have q13 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q12 0 q6 17 rfl rfl
   have q14 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q12 1 (Real.log (Nat.cast m)) 17 rfl rfl
   have q15 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q12 2 q7 17 rfl rfl
   have q16 := RankCircuits.Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 (@Eq.refl ℝ q7)
   have q17 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q12 3 q10 17 rfl rfl
   have q18 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q12 4 q9 17 rfl rfl
   have q19 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q7 q9
   have q20 := RankCircuits.Tropic.Lin.radd RankCircuits.Mist.kit q12 q10 (RankCircuits.Tropic.Pack.spot (Nat.pow 17 3)) q17 q9 (RankCircuits.Tropic.Pack.spot (Nat.pow 17 4)) q18 q7 (RankCircuits.Tropic.Pack.spot (Nat.pow 17 2)) q15 q19
   have q21 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q16) _ q20
   have q22 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q12 5 q11 17 rfl rfl
   have q23 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q6 q9
   have q24 := RankCircuits.Tropic.Lin.radd _ _ _ _ q22 _ _ q18 _ _ q13 q23
   have q25 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q12 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 17 5)) (RankCircuits.Tropic.Pack.spot (Nat.pow 17 4)))
     (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 17 0)))) q24
   have q26 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q12 7 (Real.log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) 17 rfl rfl
   have q27 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (Real.log (Nat.cast m))
   have q28 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ q12 6 _ 17 rfl rfl) _ _ q14 _ _ q26 q27
   have q29 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q21 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q25 _ q28)
   have q30 := RankCircuits.Tropic.Lin.ofZero _ _ true q11 _ q29
   have q31 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit q4 (r F)
   have q33 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q34 := RankCircuits.Mist.Rule.eq_sign _ (RankCircuits.Mist.Rule.nat 2) true (World.loss_inf F.e 2)
   have q35 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit q2 q4 13 rfl
   let q38 := World.loss (w F) 2
   have q39 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q38 q2
   have q40 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q38 q2)) q39 (@And.right _ _ (@Geo.slack_basic E _))
   have q43 := fun (q32 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q4) => have q36 := (@Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q4)
     (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q2) q35 q32 :); have q37 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q2 true q36 :); have q41 := (RankCircuits.Mist.Rule.bridge_nn q38 q2 true q40 q37 :);
     have q42 := (@Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q38) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Mist.Rule.nat 2)) q34 q41 :); (RankCircuits.Mist.Rule.pos_nat _ q42 :)
   let q45 : ℝ := RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (r F)
   have q46 := RankCircuits.Tropic.Op.ltNot RankCircuits.Mist.kit (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (r F)
   have q47 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit (r F) q45 rfl true true
   have q50 := fun (q44 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q45) => have q48 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q45 true q44 :);
     (@Iff.mp (0 < r F) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (r F)) q46 (@r_pos E F) (Iff.mp q47 q48) :)
   have q51 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q4 q45 q5 q31 q43 q50
   have q55 := fun (q52 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false (@Nat.cast Real Real.instNatCast m)) => have q53 := (RankCircuits.Tropic.Step.of_zero (RankCircuits.Mist.kit : RankCircuits.Tropic.Kit) ((Nat.cast m) : ℝ)
     (true : Bool) q52 :); have q54 := (RankCircuits.Mist.Rule.bridge_nn (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) (Nat.cast m) true (@Iff.mp _ _ (@RankCircuits.Tropic.Op.leSub _ _ _) this) q53 :);
     (RankCircuits.Tropic.Step.pos_one _ q54 :)
   have q56 := @Eq.refl ℝ q8
   have q57 := RankCircuits.Tropic.Step.prod_nz (RankCircuits.Mist.kit : RankCircuits.Tropic.Kit) (q5 : RankCircuits.Mist.kit.K) ((Nat.cast m) : ℝ) (q8 : RankCircuits.Mist.kit.K) q56 q51 q55
   have q58 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q10 true (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q57)
   have q59 := RankCircuits.Tropic.Lin.ofGood _ _ _ q11 _ _ _ q17 q58
   have q60 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q30 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 17 3))) q59
   have q61 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) false Real.log_one
   have q62 := RankCircuits.Tropic.Lin.ofGood RankCircuits.Mist.kit q12 true q11 false (Real.log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (RankCircuits.Tropic.Pack.spot (Nat.pow 17 7)) q26 q61
   have q63 := RankCircuits.Tropic.Step.pos_one RankCircuits.Mist.kit
   have q64 := RankCircuits.Mist.Rule.bridge_lr (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) (Nat.cast m) false (@Iff.mp _ _ (@RankCircuits.Tropic.Op.leSub _ _ _) this) q63
   have q65 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q12 6 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (Real.log (Nat.cast m))) 17 rfl rfl
   have q66 := RankCircuits.Tropic.Lin.ofGood _ _ true q11 true _ _ q65 q64
   have q67 := RankCircuits.Tropic.Lin.plus RankCircuits.Mist.kit q12 true q11 (RankCircuits.Tropic.Pack.spot (Nat.pow 17 7)) q62 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 17 6))) q66
   let q69 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q5 q8
   have q70 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q5 q8
   have q74 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit q2 q4 7 rfl
   have q78 := fun (q75 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q45) => have q76 := (Iff.mp q47 (RankCircuits.Tropic.Step.sign_cover _ _ q75) :);
     (@Iff.mp (0 < r F) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (r F)) q46 (@r_pos E F) q76 :)
   have q79 := RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q4 q45 q5 q31 false false q74 (byContradiction q78)
   have q80 := RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl false false q79 (RankCircuits.Mist.nnonneg m)
   have q83 := fun (q73 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q8) => have q81 := (RankCircuits.Tropic.Step.sign_zero _ _ q80 q73 :);
     (RankCircuits.Tropic.Step.prod_nz (RankCircuits.Mist.kit : RankCircuits.Tropic.Kit) (q5 : RankCircuits.Mist.kit.K) ((Nat.cast m) : ℝ) (q8 : RankCircuits.Mist.kit.K) q56 q51 q55 q81 :)
   have q86 := fun (q1 : ¬q3 ≤ cost F m) => have q72 := (fun (q68 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q69) => have q71 := (@Iff.mpr (q3 ≤ cost F m)
     (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q69) q70 q68 :); (q1 q71 :) :); have q84 := (RankCircuits.Mist.Rule.bridge_s q5 q8 false q72 q83 :);
     (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit q12 true q11 true (RankCircuits.Tropic.Pack.spot (Nat.pow 17 5)) (@RankCircuits.Tropic.spot_intro _ _ 5 _ 17 rfl rfl) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
        (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 17 0)) (RankCircuits.Tropic.Pack.spot
        (Nat.pow 17 1))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 17 2))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 17 3))
        (RankCircuits.Tropic.Pack.spot (Nat.pow 17 4))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 17 2))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
        (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 17 5)) (RankCircuits.Tropic.Pack.spot (Nat.pow 17 4))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 17 0)))))
        (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 17 6)) (RankCircuits.Tropic.Pack.spot (Nat.pow 17 1))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
        (Nat.pow 17 7)))))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 17 3)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 17 7)) (RankCircuits.Tropic.Pack.swap
        (RankCircuits.Tropic.Pack.spot (Nat.pow 17 6))))) (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q60 _ q67) 0 (@RankCircuits.Tropic.checked _ q12 _ 17 rfl rfl) q84 :)
   exact byContradiction q86)

lemma cost_one : 1 ≤ F.cost m := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := cost F m
   let q3 := RankCircuits.Tropic.Step.one RankCircuits.Mist.kit
   let q4 := Real.log q2
   have q5 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log q3) q4
   let q6 := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q3) q4
   let q7 := Geo.slack E (w F)
   let q8 := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit q7 14
   let q9 := RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (r F)
   let q10 := RankCircuits.Tropic.Op.div RankCircuits.Mist.kit q8 (r F)
   let q11 := Real.log q10
   let q12 := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) q11
   let q13 := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit q7 32
   let q14 := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit (r F) q13
   let q15 := Real.log q14
   let q16 := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (r F)) (Real.log q13)) q15
   let q17 : (RankCircuits.Tropic.Basis RankCircuits.Mist.kit) := { base := 307, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1
                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => q6) fun h => q4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => Real.log q3) fun h =>
                                                                      Real.log q8)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => Real.log q7) fun h => Real.log q9)
                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log (r F)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h =>
                                                                      RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q8) (Real.log q9)))))
                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q12)
     fun h => q11) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q11 q4) fun h => Real.log q13)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
     (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (r F)) (Real.log q13)) fun h => q16) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => q15)
     (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q15 (Real.log q3)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q3) (Real.log q7))))) }
   have q18 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q17 0 q6 307 rfl rfl
   have q19 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q17 1 q4 307 rfl rfl
   have q20 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q17 2 (Real.log q3) 307 rfl rfl
   have q21 := RankCircuits.Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ q20 q5
   have q22 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q17 3 (Real.log q8) 307 rfl rfl
   have q23 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q17 4 (Real.log q7) 307 rfl rfl
   have q24 := RankCircuits.Tropic.Lin.rscale RankCircuits.Mist.kit q17 (Real.log q8) (RankCircuits.Tropic.Pack.spot (Nat.pow 307 3)) q22 (Real.log q7) (RankCircuits.Tropic.Pack.spot (Nat.pow 307 4)) q23 1 14
     (RankCircuits.Mist.Rule.log_pow q7 14)
   have q25 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q21) _ q24
   have q26 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q17 5 (Real.log q9) 307 rfl rfl
   have q27 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q17 6 (Real.log (r F)) 307 rfl rfl
   have q28 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q17 7 (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) 307 rfl rfl
   have q29 := RankCircuits.Tropic.Lin.radd _ _ _ _ q26 _ _ q27 _ _ q28 (RankCircuits.Mist.Rule.log_inv (r F))
   have q30 := RankCircuits.Tropic.Lin.rzNeg _ _ _ (@RankCircuits.Tropic.Lin.radd _ q17 _ _ q22 _ _ q26 _ _ (@RankCircuits.Tropic.spot_intro _ q17 8 _ 307 rfl rfl) rfl)
   have q31 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q17 9 q12 307 rfl rfl
   have q32 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q17 10 q11 307 rfl rfl
   have q33 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q17 8 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) 307 rfl rfl
   have q34 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) q11
   have q35 := RankCircuits.Tropic.Lin.radd _ _ _ _ q31 _ _ q32 _ _ q33 q34
   have q36 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q29 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q30 _ q35)
   have q37 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q17 12 (Real.log q13) 307 rfl rfl
   have q38 := RankCircuits.Tropic.Lin.rscale _ _ _ _ q37 _ _ q23 _ _ (RankCircuits.Mist.Rule.log_pow q7 32)
   have q39 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q38 _ (@RankCircuits.Tropic.Lin.rzNeg _ q17 _ (@RankCircuits.Tropic.Lin.radd _ q17 _ _ q27 _ _ q37 _ _ (@RankCircuits.Tropic.spot_intro _ q17 13 _ 307 rfl rfl) rfl))
   have q40 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q11 q4
   have q41 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q17 11 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q11 q4) 307 rfl rfl
   have q42 := RankCircuits.Tropic.Lin.radd _ _ _ _ q41 _ _ q19 _ _ q32 q40
   have q43 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q17 15 q15 307 rfl rfl
   have q44 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q15 (Real.log q3)
   have q45 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q17 16 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q15 (Real.log q3)) 307 rfl rfl
   have q46 := RankCircuits.Tropic.Lin.radd _ _ _ _ q45 _ _ q20 _ _ q43 q44
   have q47 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log q3) (Real.log q7)
   have q48 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ q17 17 _ 307 rfl rfl) _ _ q23 _ _ q20 q47
   have q49 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q46 _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q48 46)
   have q50 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q17 14 q16 307 rfl rfl
   have q51 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q17 13 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (r F)) (Real.log q13)) 307 rfl rfl
   have q52 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (r F)) (Real.log q13)) q15
   have q53 := RankCircuits.Tropic.Lin.radd _ _ _ _ q50 _ _ q43 _ _ q51 q52
   have q54 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q42 _ q39) _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q53 _ q49)
   have q55 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q25 _ q36) _ q54
   have q56 := @Eq.refl ℝ (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
   have q57 := RankCircuits.Tropic.Lin.ofGood RankCircuits.Mist.kit q17 true q6 false (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (RankCircuits.Tropic.Pack.spot (Nat.pow 307 7)) q28 (RankCircuits.Tropic.Step.of_zero _ _ false q56)
   have q58 := RankCircuits.Tropic.Lin.plus RankCircuits.Mist.kit q17 true q6 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 307 0)) (RankCircuits.Tropic.Pack.spot (Nat.pow 307 1))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 307 2)))))
     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 307 3)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 307 4)) 14))))
     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 307 5)) (RankCircuits.Tropic.Pack.spot (Nat.pow 307 6))) (RankCircuits.Tropic.Pack.swap
     (RankCircuits.Tropic.Pack.spot (Nat.pow 307 7)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 307 3))
     (RankCircuits.Tropic.Pack.spot (Nat.pow 307 5))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 307 8))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
     (Nat.pow 307 9)) (RankCircuits.Tropic.Pack.spot (Nat.pow 307 10))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 307 8))))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 307 11)) (RankCircuits.Tropic.Pack.spot (Nat.pow 307 1))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
     (Nat.pow 307 10)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 307 12)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times
     (RankCircuits.Tropic.Pack.spot (Nat.pow 307 4)) 32))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 307 6)) (RankCircuits.Tropic.Pack.spot
     (Nat.pow 307 12))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 307 13))))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
     (Nat.pow 307 14)) (RankCircuits.Tropic.Pack.spot (Nat.pow 307 15))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 307 13)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 307 16)) (RankCircuits.Tropic.Pack.spot (Nat.pow 307 2))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 307 15))))
     (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 307 17)) (RankCircuits.Tropic.Pack.spot (Nat.pow 307 4))) (RankCircuits.Tropic.Pack.swap
     (RankCircuits.Tropic.Pack.spot (Nat.pow 307 2)))) 46))))) (RankCircuits.Tropic.Lin.ofZero _ _ true q6 _ q55) (RankCircuits.Tropic.Pack.spot (Nat.pow 307 7)) q57
   have q59 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (Real.log q3) false Real.log_one
   have q60 := RankCircuits.Tropic.Lin.ofGood _ _ _ q6 _ _ _ q20 q59
   have q61 := RankCircuits.Tropic.Lin.times RankCircuits.Mist.kit q17 true q6 (RankCircuits.Tropic.Pack.spot (Nat.pow 307 2)) q60 44
   have q62 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit q8 (r F)
   have q64 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q65 := RankCircuits.Mist.Rule.eq_sign _ (RankCircuits.Mist.Rule.nat 2) true (World.loss_inf F.e 2)
   have q66 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit q7 q8 13 rfl
   let q69 := World.loss (w F) 2
   have q70 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q69 q7
   have q71 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q69 q7)) q70 (@And.right _ _ (@Geo.slack_basic E _))
   have q74 := fun (q63 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q8) => have q67 := (@Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q8)
     (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q7) q66 q63 :); have q68 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q7 true q67 :); have q72 := (RankCircuits.Mist.Rule.bridge_nn q69 q7 true q71 q68 :);
     have q73 := (@Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q69) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Mist.Rule.nat 2)) q65 q72 :); (RankCircuits.Mist.Rule.pos_nat _ q73 :)
   have q76 := RankCircuits.Tropic.Op.ltNot RankCircuits.Mist.kit (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (r F)
   have q78 := fun (q75 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q9) => @Iff.mp (0 < r F) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (r F)) q76 (@r_pos E F) (@Iff.mp _ _
     (@RankCircuits.Tropic.Step.inv_good _ _ q9 rfl _ _) (@RankCircuits.Tropic.Step.of_zero _ q9 _ q75))
   have q79 := RankCircuits.Tropic.Step.prod_nz _ _ _ _ q62 q74 q78
   have q80 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q12 true (RankCircuits.Mist.Rule.log_mul _ _ _ q62 q79)
   have q81 := RankCircuits.Tropic.Lin.ofGood RankCircuits.Mist.kit q17 true q6 true q12 (RankCircuits.Tropic.Pack.spot (Nat.pow 307 9)) q31 q80
   have q82 := RankCircuits.Tropic.Lin.plus RankCircuits.Mist.kit q17 true q6 (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 307 2)) 44) q61 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
     (Nat.pow 307 9))) q81
   have q84 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit q7 q8 7 rfl
   have q87 := fun (q85 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q9) => @Iff.mp (0 < r F) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (r F)) q76 (@r_pos E F) (@Iff.mp _ _
     (@RankCircuits.Tropic.Step.inv_good _ _ q9 rfl _ _) (@RankCircuits.Tropic.Step.sign_cover _ q9 q85))
   have q88 := RankCircuits.Tropic.Step.prod_sign _ _ _ _ q62 false _ q84 (byContradiction q87)
   have q90 := fun (q83 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q10) => RankCircuits.Tropic.Step.prod_nz _ _ _ _ q62 q74 q78 (RankCircuits.Tropic.Step.sign_zero _ _ q88 q83)
   have q91 := RankCircuits.Mist.Rule.bridge_lr q10 q2 false (@Iff.mp _ _ (@RankCircuits.Tropic.Op.leSub _ q10 q2) (@cost_big E F m qi1)) q90
   have q92 := RankCircuits.Tropic.Lin.ofGood _ _ true q6 true _ _ q41 q91
   have q94 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit (r F) q9 rfl true true
   have q95 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit (r F) q9 rfl false false
   have q98 := fun (q93 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false (r F)) => have q96 := (RankCircuits.Tropic.Step.of_zero _ _ true (Iff.mpr q95 q93) :);
     (@Iff.mp (0 < r F) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (r F)) q76 (@r_pos E F) (Iff.mp q94 q96) :)
   have q100 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit q7 q13 31 rfl
   have q105 := fun (q99 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q13) => have q101 := (@Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q13)
     (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q7) q100 q99 :); have q102 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q7 true q101 :); have q103 := (RankCircuits.Mist.Rule.bridge_nn q69 q7 true q71 q102 :);
     have q104 := (@Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q69) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Mist.Rule.nat 2)) q65 q103 :); (RankCircuits.Mist.Rule.pos_nat _ q104 :)
   have q106 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit (r F) q13 q14 (@Eq.refl ℝ q14) q98 q105
   have q107 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q16 true (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q106)
   have q108 := RankCircuits.Tropic.Lin.ofGood RankCircuits.Mist.kit q17 true q6 true q16 (RankCircuits.Tropic.Pack.spot (Nat.pow 307 14)) q50 q107
   have q109 := RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 307 11))) q92 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 307 14))) q108
   have q111 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit q7 q13 16 rfl
   have q112 := RankCircuits.Tropic.Step.prod_sign _ _ q13 q14 rfl _ false (@Iff.mp _ _ (@RankCircuits.Tropic.Step.inv_good _ _ q9 rfl _ _) (byContradiction q87)) q111
   have q114 := fun (q110 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q14) => RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit (r F) q13 q14 (@Eq.refl ℝ q14) q98 q105 (RankCircuits.Tropic.Step.sign_zero _ _ q112 q110)
   have q115 := RankCircuits.Mist.Rule.bridge_lr q14 q3 false (@Iff.mp _ _ (@RankCircuits.Tropic.Op.leSub _ q14 q3) (@r_tiny E F)) q114
   have q116 := RankCircuits.Tropic.Lin.ofGood _ _ true q6 true _ _ q45 q115
   have q120 := fun (q117 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q3) => have q118 := (RankCircuits.Mist.Rule.bridge_nn q14 q3 true (@Iff.mp _ _ (@RankCircuits.Tropic.Op.leSub _ q14 q3) (@r_tiny E F)) q117 :);
     (RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit (r F) q13 q14 (@Eq.refl ℝ q14) q98 q105 (RankCircuits.Tropic.Step.sign_zero _ _ q112 q118) :)
   have q121 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q3 q7
   have q122 := @Iff.mp (1 ≤ q7) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q3 q7)) q121 (@And.left _ _ (@Geo.slack_basic E _))
   have q123 := RankCircuits.Mist.Rule.bridge_lr q3 q7 false q122 q120
   have q124 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q17 17 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q3) (Real.log q7)) 307 rfl rfl
   have q125 := RankCircuits.Tropic.Lin.ofGood _ _ true q6 true _ _ q124 q123
   have q126 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 307 17))) q125 46
   have q127 := RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 307 16))) q116 _ q126
   have q128 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q109 _ q127
   have q129 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q58 _ q82) _ q128
   have q131 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q3 q2
   have q137 := fun (q134 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q2) => have q135 := (RankCircuits.Mist.Rule.bridge_nn q10 q2 true (@Iff.mp _ _ (@RankCircuits.Tropic.Op.leSub _ q10 q2) (@cost_big E F m qi1)) q134 :);
     (RankCircuits.Tropic.Step.prod_nz _ _ _ _ q62 q74 q78 (RankCircuits.Tropic.Step.sign_zero _ _ q88 q135) :)
   have q140 := fun (q1 : ¬1 ≤ q2) => have q133 := (fun (q130 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q3 q2)) => have q132 := (@Iff.mpr (1 ≤ q2)
     (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q3 q2)) q131 q130 :); (q1 q132 :) :); have q138 := (RankCircuits.Mist.Rule.bridge_s q3 q2 false q133 q137 :);
     (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit q17 true q6 true (RankCircuits.Tropic.Pack.spot (Nat.pow 307 0)) (@RankCircuits.Tropic.spot_intro _ _ 0 _ 307 rfl rfl) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
        (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
        (RankCircuits.Tropic.Pack.spot (Nat.pow 307 0)) (RankCircuits.Tropic.Pack.spot (Nat.pow 307 1))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 307 2))))) (RankCircuits.Tropic.Pack.plus
        (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 307 3)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 307 4)) 14)))) (RankCircuits.Tropic.Pack.plus
        (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 307 5)) (RankCircuits.Tropic.Pack.spot (Nat.pow 307 6))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
        (Nat.pow 307 7)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 307 3)) (RankCircuits.Tropic.Pack.spot
        (Nat.pow 307 5))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 307 8))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 307 9))
        (RankCircuits.Tropic.Pack.spot (Nat.pow 307 10))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 307 8))))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
        (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 307 11)) (RankCircuits.Tropic.Pack.spot (Nat.pow 307 1))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 307 10))))
        (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 307 12)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times
        (RankCircuits.Tropic.Pack.spot (Nat.pow 307 4)) 32))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 307 6)) (RankCircuits.Tropic.Pack.spot
        (Nat.pow 307 12))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 307 13))))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
        (Nat.pow 307 14)) (RankCircuits.Tropic.Pack.spot (Nat.pow 307 15))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 307 13)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
        (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 307 16)) (RankCircuits.Tropic.Pack.spot (Nat.pow 307 2))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 307 15))))
        (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 307 17)) (RankCircuits.Tropic.Pack.spot (Nat.pow 307 4))) (RankCircuits.Tropic.Pack.swap
        (RankCircuits.Tropic.Pack.spot (Nat.pow 307 2)))) 46))))) (RankCircuits.Tropic.Pack.spot (Nat.pow 307 7))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 307 2)) 44)
        (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 307 9))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 307 11)))
        (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 307 14)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 307 16))) (RankCircuits.Tropic.Pack.times
        (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 307 17))) 46)))) q129 0 (@RankCircuits.Tropic.checked _ q17 _ 307 rfl rfl) q138 :)
   exact byContradiction q140)

lemma gain (P) : (F.disk P).half.Gain ((Chart.scaled E P m).jet k) (F.cost m ^ k) := by
  apply Disk.Price.gain _ (F.cost_one m)
  apply (Chart.scaled_price m (F.tiny P).half).mono
  rw [Disk.half_r, World.inf_nat]
  change E.slack F.w ^ 13 / (F.r / F.w.loss 2) * _ ≤ _
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Geo.slack E (w F)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 := World.loss (w F) 2
   let q5 := q2 ^ 13 / (r F / q4) * Nat.cast m
   let q6 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit q2 13
   let q7 : ℝ := RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4
   let q8 := Real.log q4
   let q9 : ℝ := RankCircuits.Tropic.Op.div RankCircuits.Mist.kit (r F) q4
   let q10 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (r F)) (Real.log q7)) (Real.log q9)
   let q11 : ℝ := RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q9
   let q12 : ℝ := RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log q11)
   let q13 : ℝ := RankCircuits.Tropic.Op.div RankCircuits.Mist.kit q6 q9
   let q14 := Real.log q13
   let q15 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q12 q14
   let q16 : ℝ := RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q14 (Real.log (Nat.cast m))
   let q17 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q13 (@Nat.cast Real Real.instNatCast m)
   let q18 := Real.log q17
   let q19 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q16 q18
   let q20 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit q2 14
   let q21 : ℝ := RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (r F)
   let q22 : ℝ := RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q20) (Real.log q21)
   let q23 : ℝ := RankCircuits.Tropic.Op.div RankCircuits.Mist.kit q20 (r F)
   let q24 := Real.log q23
   let q25 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q22 q24
   let q26 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q23 (@Nat.cast Real Real.instNatCast m)
   let q27 := Real.log q26
   let q28 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q24 (Real.log (Nat.cast m))) q27
   let q29 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q18 q27
   let q30 : (RankCircuits.Tropic.Basis RankCircuits.Mist.kit) := { base := 83, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => Real.log q2) fun h => Real.log q7))
                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h =>
                                                                      RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => Real.log (r F)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (r F)) (Real.log q7))
                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => q10) fun h => Real.log q9)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10
                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => Real.log q11) fun h => q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => q15) fun h => q14))))
                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h =>
     Real.log (Nat.cast m)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q16) fun h => q19)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => q18) fun h =>
     Real.log q20) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => Real.log q21) fun h => q22))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (fun h => q25)
     (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => q24) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q24 (Real.log (Nat.cast m)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24
     (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q28) fun h => q27) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25 (fun h => q29) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q8 (Real.log q2))))) }
   have q31 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q30 0 (Real.log q6) 83 rfl rfl
   have q32 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q30 1 (Real.log q2) 83 rfl rfl
   have q33 := RankCircuits.Tropic.Lin.rscale _ _ _ _ q31 _ _ q32 _ _ (RankCircuits.Mist.Rule.log_pow q2 13)
   have q34 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q30 3 q8 83 rfl rfl
   have q35 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q30 4 (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) 83 rfl rfl
   have q36 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q30 2 (Real.log q7) 83 rfl rfl
   have q37 := RankCircuits.Tropic.Lin.radd _ _ _ _ q36 _ _ q34 _ _ q35 (RankCircuits.Mist.Rule.log_inv q4)
   have q38 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q33) _ q37
   have q39 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ q30 _ (@RankCircuits.Tropic.Lin.radd _ q30 _ _ (@RankCircuits.Tropic.spot_intro _ q30 5 _ 83 rfl rfl) _ _ q36 _ _
     (@RankCircuits.Tropic.spot_intro _ q30 6 _ 83 rfl rfl) rfl)) _ (@RankCircuits.Tropic.Lin.radd _ q30 q10 _ (@RankCircuits.Tropic.spot_intro _ q30 7 q10 83 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q30 8 _ 83 rfl rfl) _ _
     (@RankCircuits.Tropic.spot_intro _ q30 6 _ 83 rfl rfl) (@RankCircuits.Tropic.Op.subRow _ _ _))
   have q40 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ q30 _ (@RankCircuits.Tropic.Lin.radd _ q30 _ _ (@RankCircuits.Tropic.spot_intro _ q30 9 _ 83 rfl rfl) _ _
     (@RankCircuits.Tropic.spot_intro _ q30 8 _ 83 rfl rfl) _ _ q35 (@RankCircuits.Mist.Rule.log_inv q9))) _ (@RankCircuits.Tropic.Lin.radd _ q30 _ _ q31 _ _ (@RankCircuits.Tropic.spot_intro _ q30 9 _ 83 rfl rfl) q12 _
     (@RankCircuits.Tropic.spot_intro _ q30 10 q12 83 rfl rfl) rfl)
   have q41 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q30 12 q14 83 rfl rfl
   have q42 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q30 13 (Real.log (Nat.cast m)) 83 rfl rfl
   have q43 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q30 14 q16 83 rfl rfl
   have q44 := RankCircuits.Tropic.Lin.radd _ _ _ _ q41 _ _ q42 _ _ q43 rfl
   have q45 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q30 11 q15 83 rfl rfl
   have q46 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q30 10 q12 83 rfl rfl
   have q47 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q12 q14
   have q48 := RankCircuits.Tropic.Lin.radd RankCircuits.Mist.kit q30 q15 (RankCircuits.Tropic.Pack.spot (Nat.pow 83 11)) q45 q14 (RankCircuits.Tropic.Pack.spot (Nat.pow 83 12)) q41 q12 (RankCircuits.Tropic.Pack.spot
     (Nat.pow 83 10)) q46 q47
   have q49 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q30 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 11)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 12)))
     (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 10)))) q48
   have q50 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q40 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q49 _ q44)
   have q51 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q38 _ q39) _ q50
   have q52 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q30 17 (Real.log q20) 83 rfl rfl
   have q53 := RankCircuits.Tropic.Lin.rscale _ _ _ _ q52 _ _ q32 _ _ (RankCircuits.Mist.Rule.log_pow q2 14)
   have q54 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q30 15 q19 83 rfl rfl
   have q55 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q30 16 q18 83 rfl rfl
   have q56 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q16 q18
   have q57 := RankCircuits.Tropic.Lin.radd RankCircuits.Mist.kit q30 q19 (RankCircuits.Tropic.Pack.spot (Nat.pow 83 15)) q54 q18 (RankCircuits.Tropic.Pack.spot (Nat.pow 83 16)) q55 q16 (RankCircuits.Tropic.Pack.spot
     (Nat.pow 83 14)) q43 q56
   have q58 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q30 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 15)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 16)))
     (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 14)))) q57
   have q59 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q30 18 (Real.log q21) 83 rfl rfl
   have q60 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q30 5 (Real.log (r F)) 83 rfl rfl
   have q61 := RankCircuits.Tropic.Lin.radd _ _ _ _ q59 _ _ q60 _ _ q35 (RankCircuits.Mist.Rule.log_inv (r F))
   have q62 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q61 _ (@RankCircuits.Tropic.Lin.rzNeg _ q30 _ (@RankCircuits.Tropic.Lin.radd _ q30 _ _ q52 _ _ q59 q22 _ (@RankCircuits.Tropic.spot_intro _ q30 19 q22 83 rfl rfl) rfl))
   have q63 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q58 _ q53) _ q62
   have q64 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q30 20 q25 83 rfl rfl
   have q65 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q30 21 q24 83 rfl rfl
   have q66 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q30 19 q22 83 rfl rfl
   have q67 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q22 q24
   have q68 := RankCircuits.Tropic.Lin.radd RankCircuits.Mist.kit q30 q25 (RankCircuits.Tropic.Pack.spot (Nat.pow 83 20)) q64 q24 (RankCircuits.Tropic.Pack.spot (Nat.pow 83 21)) q65 q22 (RankCircuits.Tropic.Pack.spot
     (Nat.pow 83 19)) q66 q67
   have q69 := RankCircuits.Tropic.Lin.rzNeg _ _ _ (@RankCircuits.Tropic.Lin.radd _ q30 q24 _ q65 _ _ q42 _ _ (@RankCircuits.Tropic.spot_intro _ q30 22 _ 83 rfl rfl) rfl)
   have q70 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q30 25 q29 83 rfl rfl
   have q71 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q30 24 q27 83 rfl rfl
   have q72 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q18 q27
   have q73 := RankCircuits.Tropic.Lin.radd RankCircuits.Mist.kit q30 q29 (RankCircuits.Tropic.Pack.spot (Nat.pow 83 25)) q70 q27 (RankCircuits.Tropic.Pack.spot (Nat.pow 83 24)) q71 q18 (RankCircuits.Tropic.Pack.spot
     (Nat.pow 83 16)) q55 q72
   have q74 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q30 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 25)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 24)))
     (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 16)))) q73
   have q75 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q8 (Real.log q2)
   have q76 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ q30 26 _ 83 rfl rfl) _ _ q32 _ _ q34 q75
   have q77 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q30 23 q28 83 rfl rfl
   have q78 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q30 22 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q24 (Real.log (Nat.cast m))) 83 rfl rfl
   have q79 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q24 (Real.log (Nat.cast m))) q27
   have q80 := RankCircuits.Tropic.Lin.radd _ _ _ _ q77 _ _ q71 _ _ q78 q79
   have q81 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q80 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q74 _ q76)
   have q82 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q68 _ q69) _ q81
   have q83 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q51 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q63 _ q82)
   have q84 := RankCircuits.Tropic.Lin.ofZero _ _ true q29 _ q83
   have q85 := @Eq.refl ℝ (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
   have q86 := RankCircuits.Tropic.Lin.ofGood _ _ _ q29 _ _ _ q35 (RankCircuits.Tropic.Step.of_zero _ _ false q85)
   have q87 := RankCircuits.Tropic.Lin.plus RankCircuits.Mist.kit q30 true q29 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap
     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 83 0)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 83 1)) 13))))
     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 2)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 3))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
     (Nat.pow 83 4))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 5)) (RankCircuits.Tropic.Pack.spot
     (Nat.pow 83 2))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 6))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 7))
     (RankCircuits.Tropic.Pack.spot (Nat.pow 83 8))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 6)))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap
     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 9)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 8))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
     (Nat.pow 83 4))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 0)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 9))) (RankCircuits.Tropic.Pack.swap
     (RankCircuits.Tropic.Pack.spot (Nat.pow 83 10))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 11))
     (RankCircuits.Tropic.Pack.spot (Nat.pow 83 12))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 10))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
     (Nat.pow 83 12)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 13))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 14))))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 15)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 16)))
     (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 14))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 83 17)) 1) (RankCircuits.Tropic.Pack.swap
     (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 83 1)) 14)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 18))
     (RankCircuits.Tropic.Pack.spot (Nat.pow 83 5))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 4)))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
     (RankCircuits.Tropic.Pack.spot (Nat.pow 83 17)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 18))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 19))))))) (RankCircuits.Tropic.Pack.plus
     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 20)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 21))) (RankCircuits.Tropic.Pack.swap
     (RankCircuits.Tropic.Pack.spot (Nat.pow 83 19)))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 21)) (RankCircuits.Tropic.Pack.spot
     (Nat.pow 83 13))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 22)))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
     (Nat.pow 83 23)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 24))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 22)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap
     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 25)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 24))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
     (Nat.pow 83 16))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 26)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 1))) (RankCircuits.Tropic.Pack.swap
     (RankCircuits.Tropic.Pack.spot (Nat.pow 83 3))))))))) q84 (RankCircuits.Tropic.Pack.spot (Nat.pow 83 4)) q86
   have q88 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q30 7 q10 83 rfl rfl
   have q89 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit (r F) q4
   have q91 := RankCircuits.Tropic.Op.ltNot RankCircuits.Mist.kit (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (r F)
   have q92 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit (r F) q21 rfl true true
   have q93 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit (r F) q21 rfl false false
   have q96 := fun (q90 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false (r F)) => have q94 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q21 true (Iff.mpr q93 q90) :);
     (@Iff.mp (0 < r F) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (r F)) q91 (@r_pos E F) (Iff.mp q92 q94) :)
   have q98 := RankCircuits.Mist.Rule.eq_sign _ (RankCircuits.Mist.Rule.nat 2) true (World.loss_inf F.e 2)
   have q99 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q4 q7 rfl true true
   have q102 := fun (q97 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q7) => have q100 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q7 true q97 :); have q101 := (@Iff.mp
     (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q4) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Mist.Rule.nat 2)) q98 (Iff.mp q99 q100) :); (RankCircuits.Mist.Rule.pos_nat _ q101 :)
   have q103 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit (r F) q7 q9 q89 q96 q102
   have q104 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q10 true (RankCircuits.Mist.Rule.log_mul _ _ _ q89 q103)
   have q105 := RankCircuits.Tropic.Lin.ofGood RankCircuits.Mist.kit q30 true q29 true q10 (RankCircuits.Tropic.Pack.spot (Nat.pow 83 7)) q88 q104
   have q106 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit q6 q9
   have q108 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q4 q2
   have q109 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q4 q2)) q108 (@And.right _ _ (@Geo.slack_basic E _))
   have q110 := RankCircuits.Tropic.Step.pow_odd RankCircuits.Mist.kit q2 q6 6 rfl true
   have q114 := fun (q107 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q6) => have q111 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q6 true q107 :);
     have q112 := (RankCircuits.Mist.Rule.bridge_nn q4 q2 true q109 (Iff.mp q110 q111) :); have q113 := (@Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q4) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true
     (RankCircuits.Mist.Rule.nat 2)) q98 q112 :); (RankCircuits.Mist.Rule.pos_nat _ q113 :)
   have q116 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q9 q11 (@Eq.refl ℝ q11) false false
   have q118 := fun (q115 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q11) => RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit (r F) q7 q9 q89 q96 q102 (Iff.mp q116 q115)
   have q119 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q6 q11 q13 q106 q114 q118
   have q120 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q15 false (RankCircuits.Mist.Rule.log_mul _ _ _ q106 q119)
   have q121 := RankCircuits.Tropic.Lin.ofGood _ _ _ q29 _ _ _ q45 q120
   have q122 := RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 7))) q105 (RankCircuits.Tropic.Pack.spot (Nat.pow 83 11)) q121
   have q123 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q87 _ q122
   let q126 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q17 q26
   have q127 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q17 q26
   have q130 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit q20 (r F)
   have q131 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit q2 q20 7 rfl
   have q135 := fun (q132 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q21) => have q133 := (Iff.mp q92 (RankCircuits.Tropic.Step.sign_cover _ _ q132) :);
     (@Iff.mp (0 < r F) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (r F)) q91 (@r_pos E F) q133 :)
   have q136 := RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q20 q21 q23 q130 false false q131 (byContradiction q135)
   have q137 := RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl false false q136 (RankCircuits.Mist.nnonneg m)
   have q142 := fun (q138 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q6) => have q139 := (Iff.mp q110 (RankCircuits.Tropic.Step.sign_cover _ _ q138) :);
     have q140 := (RankCircuits.Mist.Rule.bridge_nn q4 q2 true q109 q139 :); have q141 := (@Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q4) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true
     (RankCircuits.Mist.Rule.nat 2)) q98 q140 :); (RankCircuits.Mist.Rule.pos_nat _ q141 :)
   have q143 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q9 q11 (@Eq.refl ℝ q11) true false
   have q147 := fun (q144 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q7) => have q145 := (Iff.mp q99 (RankCircuits.Tropic.Step.sign_cover _ _ q144) :); have q146 := (@Iff.mp
     (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q4) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Mist.Rule.nat 2)) q98 q145 :); (RankCircuits.Mist.Rule.pos_nat _ q146 :)
   have q148 := RankCircuits.Tropic.Step.prod_sign _ _ _ q9 q89 _ _ (@Iff.mp _ _ (@RankCircuits.Tropic.Step.inv_good _ _ q21 rfl _ _) (byContradiction q135)) (byContradiction q147)
   have q149 := RankCircuits.Tropic.Step.prod_sign _ _ _ q13 q106 _ _ (byContradiction q142) (Iff.mpr q143 q148)
   have q154 := @Eq.refl ℝ q17
   have q159 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit q2 q6 12 rfl
   have q160 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit q2 q20 13 rfl
   have q166 := fun (q158 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q20) => have q161 := (@Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q20)
     (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q2) q160 q158 :); have q162 := (@Iff.mpr (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q6)
     (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q2) q159 q161 :); have q163 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q6 true q162 :); have q164 := (RankCircuits.Mist.Rule.bridge_nn q4 q2 true q109
     (Iff.mp q110 q163) :); have q165 := (@Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q4) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Mist.Rule.nat 2)) q98 q164 :);
     (RankCircuits.Mist.Rule.pos_nat _ q165 :)
   have q170 := fun (q167 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q21) => have q168 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q21 true q167 :);
     (@Iff.mp (0 < r F) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (r F)) q91 (@r_pos E F) (Iff.mp q92 q168) :)
   have q171 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q20 q21 q23 q130 q166 q170
   have q172 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q25 true (RankCircuits.Mist.Rule.log_mul _ _ _ q130 q171)
   have q173 := RankCircuits.Tropic.Lin.ofGood _ _ _ q29 _ _ _ q64 q172
   have q175 := @Eq.refl ℝ q26
   have q181 := fun (q179 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q4) => RankCircuits.Mist.Rule.pos_nat _ (@Iff.mp _ _ q98 q179)
   have q182 := RankCircuits.Mist.Rule.bridge_lr q4 q2 false q109 q181
   have q183 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q30 26 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q8 (Real.log q2)) 83 rfl rfl
   have q184 := RankCircuits.Tropic.Lin.ofGood _ _ true q29 true _ _ q183 q182
   have q194 := fun (q1 : ¬q5 ≤ cost F m) => have q129 := (fun (q125 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q126) => have q128 := (@Iff.mpr (q5 ≤ cost F m)
     (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q126) q127 q125 :); (q1 q128 :) :); have q153 := (fun (q124 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false (@Nat.cast Real Real.instNatCast m)) =>
     have q150 := (RankCircuits.Tropic.Step.of_zero (RankCircuits.Mist.kit : RankCircuits.Tropic.Kit) ((Nat.cast m) : ℝ) (true : Bool) q124 :); have q151 := (RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl false _ q149 q150 :);
     (RankCircuits.Mist.Rule.bridge_pn q17 q26 false q129 q137 q151 :) :); have q155 := (RankCircuits.Tropic.Step.prod_nz (RankCircuits.Mist.kit : RankCircuits.Tropic.Kit) (q13 : RankCircuits.Mist.kit.K) ((Nat.cast m) : ℝ)
     (q17 : RankCircuits.Mist.kit.K) q154 q119 q153 :); have q156 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q19 false (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q155) :);
     have q157 := (RankCircuits.Tropic.Lin.ofGood _ _ _ q29 _ _ _ q54 q156 :); have q174 := (RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 83 15)) q157 (RankCircuits.Tropic.Pack.swap
     (RankCircuits.Tropic.Pack.spot (Nat.pow 83 20))) q173 :); have q176 := (RankCircuits.Tropic.Step.prod_nz (RankCircuits.Mist.kit : RankCircuits.Tropic.Kit) (q23 : RankCircuits.Mist.kit.K) ((Nat.cast m) : ℝ)
     (q26 : RankCircuits.Mist.kit.K) q175 q171 q153 :); have q177 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q28 true (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q176) :);
     have q178 := (RankCircuits.Tropic.Lin.ofGood RankCircuits.Mist.kit q30 true q29 true q28 (RankCircuits.Tropic.Pack.spot (Nat.pow 83 23)) q77 q177 :); have q185 := (RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.swap
     (RankCircuits.Tropic.Pack.spot (Nat.pow 83 23))) q178 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 26))) q184 :); have q186 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q174 _ q185 :);
     have q187 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q123 _ q186 :); have q191 := (fun (q188 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q26) => have q189 := (RankCircuits.Tropic.Step.sign_zero _ _ q137 q188 :);
     (RankCircuits.Tropic.Step.prod_nz (RankCircuits.Mist.kit : RankCircuits.Tropic.Kit) (q23 : RankCircuits.Mist.kit.K) ((Nat.cast m) : ℝ) (q26 : RankCircuits.Mist.kit.K) q175 q171 q153 q189 :) :);
     have q192 := (RankCircuits.Mist.Rule.bridge_s q17 q26 false q129 q191 :); (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit q30 true q29 true (RankCircuits.Tropic.Pack.spot (Nat.pow 83 25))
                                                                                  (@RankCircuits.Tropic.spot_intro _ _ 25 _ 83 rfl rfl) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap
                                                                                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 83 0)) 1) (RankCircuits.Tropic.Pack.swap
                                                                                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 83 1)) 13)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                  (RankCircuits.Tropic.Pack.spot (Nat.pow 83 2)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 3))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                  (Nat.pow 83 4))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                  (RankCircuits.Tropic.Pack.spot (Nat.pow 83 5)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 2))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                  (Nat.pow 83 6))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 7)) (RankCircuits.Tropic.Pack.spot
                                                                                  (Nat.pow 83 8))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 6)))))) (RankCircuits.Tropic.Pack.plus
                                                                                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                                                                                  (Nat.pow 83 9)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 8))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 4)))))
                                                                                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 0)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 9)))
                                                                                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 10))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap
                                                                                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 11)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 12)))
                                                                                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 10))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                  (RankCircuits.Tropic.Pack.spot (Nat.pow 83 12)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 13))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                  (Nat.pow 83 14))))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap
                                                                                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 15)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 16)))
                                                                                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 14))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                                                                                  (RankCircuits.Tropic.Pack.spot (Nat.pow 83 17)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                                                                                  (Nat.pow 83 1)) 14)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                                                                                  (Nat.pow 83 18)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 5))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 4))))
                                                                                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 17))
                                                                                  (RankCircuits.Tropic.Pack.spot (Nat.pow 83 18))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 19)))))))
                                                                                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                                                                                  (Nat.pow 83 20)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 21))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 19))))
                                                                                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 21))
                                                                                  (RankCircuits.Tropic.Pack.spot (Nat.pow 83 13))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 22))))))
                                                                                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 23))
                                                                                  (RankCircuits.Tropic.Pack.spot (Nat.pow 83 24))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 22))))
                                                                                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                                                                                  (Nat.pow 83 25)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 24))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 16)))))
                                                                                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 26)) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 1)))
                                                                                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 3))))))))) (RankCircuits.Tropic.Pack.spot (Nat.pow 83 4)))
                                                                                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 7))) (RankCircuits.Tropic.Pack.spot
                                                                                  (Nat.pow 83 11)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 83 15))
                                                                                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 20)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap
                                                                                  (RankCircuits.Tropic.Pack.spot (Nat.pow 83 23))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 83 26)))))) q187 0
                                                                                  (@RankCircuits.Tropic.checked _ q30 _ 83 rfl rfl) q192 :)
   exact byContradiction q194)

lemma shift_bound (P T) {f : FF E} {B} (hf : (F.disk (P+T)).Holds f B) :
    (F.disk P).Holds (shift T f) B := by
  apply hf.shift
  simp [Disk.mem_iff,disk]

private lemma product {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (i j)
    {a b : ℝ} (ha : ∀ k, F.w.v (A i k) ≤ a) (hb : ∀ k, F.w.v (B k j) ≤ b) :
    F.w.v ((A*B) i j) ≤ Fintype.card ι * (a*b) := by
  have ha0 := (F.w.v.nonneg _).trans (ha i)
  have hb0 := (F.w.v.nonneg _).trans (hb i)
  rw [Matrix.mul_apply, ← Finset.card_univ]
  exact F.w.v_sum _ _ (mul_nonneg ha0 hb0) (fun k _ =>
    by rw [map_mul]; exact mul_le_mul (ha k) (hb k) (F.w.v.nonneg _) ha0)

def error (m j k n : ℕ) (N C : ℝ) :=
  N * ((N * ((F.inner ^ n * F.cost m ^ j * F.cost m ^ k) * C)) *
    (F.outer ^ n * F.cost m ^ j * 1))

lemma approximate (h : H.Clear P) (Q) (n : ℕ) {C : ℝ}
    (hc : ∀ i j, F.w.v (H.test P m k i j) ≤ C) :
    ∃ M : Matrix (Leaf d j k) (Leaf d j k) ℂ,
      M.rank ≤ (n*2)*k ∧
      ∀ i l, E.rho F.w (P + i.1.1.val - Q) ≤ F.r →
        F.b / 2 ≤ E.rho F.w (l.1.1.val - Q) →
        F.w.v (H.test P m k i l - M i l) ≤ F.error m j k n (Fintype.card (Leaf d j k)) C := by
  obtain ⟨Z,hz,hP,h0⟩ := F.pole P Q d
  let f := (shift (-Z) (x E)) ^ n
  have hf : f.Fits (n • (2 : ℕ) • Divisor.atom Z) := by
    apply Fits.pow
    intro T
    rw [van_shift]
    simpa [Divisor.atom_apply, ← sub_eq_add_neg, sub_eq_zero] using fits_x E (T-Z)
  have hfP : UnitGrid d P f := fun t => ((hP t).pow n).congr (mul_zero _)
  have hd := Packet.test_displace (k := k) m h (fun t => (h0 t).reg.power n) hfP
    (smul_nonneg (Nat.zero_le _) (smul_nonneg (Nat.zero_le _) (Divisor.atom_nonneg _))) hf
  have he : (Divisor.degree (n • (2:ℕ) • Divisor.atom Z)).toNat = n * 2 := by
    rw [map_nsmul, map_nsmul, Divisor.degree_atom, nsmul_eq_mul, nsmul_eq_mul, mul_one,
      ← Nat.cast_mul, Int.toNat_natCast]
  rw [he] at hd
  refine ⟨_,hd,?_⟩
  intro i l hi hl
  rw [Matrix.sub_apply, sub_sub_cancel]
  apply F.product
  · intro p
    apply F.product _ _ _ _ _ (fun k => hc k p)
    intro q
    apply (F.gain m P).mult (F.tiny P) (F.cost_big m)
    left
    apply F.shift_bound
    rw [show f⁻¹ = _ from (inv_pow _ n).symm]
    exact (F.inner_bound hz hi).pow n
  · intro p
    apply (Disk.gain_constant (F.disk 0).half.mem).mult (F.tiny 0) (F.cost_big m)
    right
    apply F.shift_bound
    rw [zero_add]
    exact (F.outer_bound hz hl).pow n

end Focus
end OAI.NumberTheory.ShaFiniteness.Jets
