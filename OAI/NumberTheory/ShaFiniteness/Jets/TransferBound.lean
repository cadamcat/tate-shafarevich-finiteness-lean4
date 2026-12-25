-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Jets.ColumnBound
public import OAI.NumberTheory.ShaFiniteness.Jets.Transfer

/-!
## Sharp local heights of transfers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits.EC FF Jet

variable {E : Geo} {w : World} {d j k : ℕ} [NeZero d] {H : Packet E d j}
  {P : Pt} {M : ℝ}

lemma pow_raise {x y : ℝ} {m n : ℕ} (hx : 0 ≤ x) (hle : x ≤ y) (hy : 1 ≤ y) (hm : m ≤ n) :
    x ^ m ≤ y ^ n :=
  (pow_le_pow_left₀ hx hle _).trans (pow_le_pow_right₀ hy hm)

namespace Chart

/-- Chart used to realize `u = mX`. -/
def scaled (E : Geo) (P : Pt) (m : ℕ) [NeZero m] : Chart E P :=
  ⟨(m:ℂ)⁻¹ • param E P, (jump_param E P).smul (by simp [NeZero.ne m])⟩

variable (m : ℕ) [NeZero m]

lemma based_scaled {K : Amb} (hP : P ∈ Defined E K) : (scaled E P m).Based K :=
  ⟨hP, fun s hs => by simp only [scaled, galois_smul, map_inv₀, map_natCast, based_param hP s hs]⟩

@[simp] lemma scaled_atPoint (Q) : (scaled E P m).atPoint Q = scaled E Q m := by
  ext; simp [scaled]

lemma scaled_price {D : Disk E w} (h : D.Tiny) :
    D.Price (scaled E D.center m) (E.slack w ^ 13 / D.r * w.v m) := by
  apply h.price.change
  have eq : (std E D.center).t / (scaled E D.center m).t = constant (m:ℂ) := by
    rw [div_eq_iff (scaled E D.center m).jump.ne]
    simp only [std_t, scaled, smul_def, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ (NeZero.ne (m:ℂ)), map_one, one_mul]
  rw [eq]
  exact Disk.holds_constant le_rfl

end Chart

namespace Packet.Budget

lemma shift_column (h : H.Budget w P M) (t : Grid d) (i : Coord d j) :
    h.disk.Holds (shift t.val (H.column i)) ((M ^ j) ^ 600) := by
  apply ((h.grid t).column i).shift
  simp [Disk.mem_iff]

lemma function (h : H.Budget w P M) (x y : Coord d j) :
    h.disk.half.Holds (H.function x y) ((M ^ 650) ^ j) := by
  apply ((h.shift_column x.1 y).moving h.tiny x.2).mono
  rw [r, pow_right_comm M, show (650:ℕ) = 600 + 50 from rfl, pow_add, mul_pow]
  have m := one_pos.trans_le h.one
  exact mul_le_mul_of_nonneg_left (pow_raise (by (set_option backward.isDefEq.respectTransparency false in
                                                  have q2 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit (Geo.slack E w) 14) (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                    (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32))
                                                  have q3 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit (Geo.slack E w) (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit (Geo.slack E w) 14) 7 rfl
                                                  have q4 := @Eq.refl ℝ (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32)))
                                                  have q5 := RankCircuits.Tropic.Step.inv_good _ _ _ q4 true false
                                                  have q6 := @Eq.refl ℝ (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32))
                                                  have q7 := RankCircuits.Tropic.Step.inv_good _ _ _ q6 true false
                                                  have q8 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit M (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32) 16 rfl
                                                  have q9 := RankCircuits.Tropic.Step.prod_sign _ _ _ _ q2 false _ q3 (Iff.mpr q5 (Iff.mpr q7 q8))
                                                  have q10 := fun (q1 : (¬0 ≤ Geo.slack E w ^ 14 / (M ^ 32)⁻¹ :)) => q1 q9
                                                  exact Classical.byContradiction q10))
    (by (set_option backward.isDefEq.respectTransparency false in
         rename_i qi1
         let q2 := Geo.slack E w
         let q3 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit q2 14
         let q4 : ℝ := RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32)
         let q5 : ℝ := RankCircuits.Tropic.Op.div RankCircuits.Mist.kit q3 q4
         let q6 := Real.log q5
         let q7 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 50
         let q8 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q6 (Real.log q7)
         have q9 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 209, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                              (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => Real.log q2) fun h =>
                                                                              Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                              (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log M) fun h => Real.log q4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h =>
                                                                              RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))))
                                                                              (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h =>
           RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
           (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q6) fun h => Real.log q7))
           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => q8) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M))
           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (Real.log q2)) fun h => Real.log
           (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) 0 (Real.log q3) 209 rfl rfl
         have q10 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 209, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => Real.log q2) fun h =>
                                                                               Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log M) fun h => Real.log q4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h =>
                                                                               RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))))
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h =>
           RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
           (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q6) fun h => Real.log q7))
           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => q8) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M))
           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (Real.log q2)) fun h => Real.log
           (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) 1 (Real.log q2) 209 rfl rfl
         have q11 := RankCircuits.Tropic.Lin.rscale _ _ _ _ q9 _ _ q10 _ _ (RankCircuits.Mist.Rule.log_pow q2 14)
         have q12 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 209, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => Real.log q2) fun h =>
                                                                               Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log M) fun h => Real.log q4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h =>
                                                                               RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))))
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h =>
           RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
           (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q6) fun h => Real.log q7))
           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => q8) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M))
           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (Real.log q2)) fun h => Real.log
           (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) 2 (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32)) 209 rfl rfl
         have q13 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 209, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => Real.log q2) fun h =>
                                                                               Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log M) fun h => Real.log q4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h =>
                                                                               RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))))
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h =>
           RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
           (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q6) fun h => Real.log q7))
           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => q8) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M))
           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (Real.log q2)) fun h => Real.log
           (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) 3 (Real.log M) 209 rfl rfl
         have q14 := RankCircuits.Tropic.Lin.rscale _ _ _ _ q12 _ _ q13 _ _ (RankCircuits.Mist.Rule.log_pow M 32)
         have q15 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q11) _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q14)
         have q16 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ _ _ (@RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 6 _ 209 rfl rfl) _ _
           (@RankCircuits.Tropic.spot_intro _ _ 4 _ 209 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ _ 5 _ 209 rfl rfl) (@RankCircuits.Mist.Rule.log_inv q4))) _ (@RankCircuits.Tropic.Lin.radd _ _ _ _ q9 _ _
           (@RankCircuits.Tropic.spot_intro _ _ 6 _ 209 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ _ 7 _ 209 rfl rfl) rfl)
         have q17 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 4 _ 209 rfl rfl) _ _ q12 _ _ (@RankCircuits.Tropic.spot_intro _ _ 5 _ 209 rfl rfl)
           (@RankCircuits.Mist.Rule.log_inv _)) _ q16
         have q18 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 209, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => Real.log q2) fun h =>
                                                                               Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log M) fun h => Real.log q4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h =>
                                                                               RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))))
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h =>
           RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
           (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q6) fun h => Real.log q7))
           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => q8) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M))
           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (Real.log q2)) fun h => Real.log
           (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) 8 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log
           (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q6) 209 rfl rfl
         have q19 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 209, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => Real.log q2) fun h =>
                                                                               Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log M) fun h => Real.log q4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h =>
                                                                               RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))))
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h =>
           RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
           (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q6) fun h => Real.log q7))
           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => q8) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M))
           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (Real.log q2)) fun h => Real.log
           (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) 9 q6 209 rfl rfl
         have q20 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 209, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => Real.log q2) fun h =>
                                                                               Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log M) fun h => Real.log q4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h =>
                                                                               RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))))
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h =>
           RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
           (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q6) fun h => Real.log q7))
           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => q8) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M))
           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (Real.log q2)) fun h => Real.log
           (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) 7 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) 209 rfl rfl
         have q21 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q6
         have q22 := RankCircuits.Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ q20 q21
         have q23 := RankCircuits.Tropic.Lin.rscale _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 10 _ 209 rfl rfl) _ _ q13 _ _ (RankCircuits.Mist.Rule.log_pow M 50)
         have q24 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q22) _ q23
         have q25 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log q2) (Real.log M)
         have q26 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 12 _ 209 rfl rfl) _ _ q13 _ _ q10 q25
         have q27 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (Real.log q2)
         have q28 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 13 _ 209 rfl rfl) _ _ q10 _ _ (@RankCircuits.Tropic.spot_intro _ _ 14 _ 209 rfl rfl) q27
         have q29 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q26 18) _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q28 4)
         have q30 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q6 (Real.log q7)
         have q31 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 11 q8 209 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ _ 10 _ 209 rfl rfl) _ _ q19 q30
         have q32 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q31) _ q29
         have q33 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q15 _ q17) _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q24 _ q32)
         have q34 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit q3 q4
         have q37 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q5 q7
         have q40 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit M q7 25 rfl
         have q48 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) q2
         have q49 := @Iff.mp (1 ≤ q2) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) q2)) q48 (And.left (Geo.slack_basic E w))
         have q51 := fun (q47 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q2) => have q50 := (RankCircuits.Mist.Rule.bridge_nn (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) q2 true q49 q47 :);
           (RankCircuits.Tropic.Step.pos_one _ q50 :)
         have q52 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q2 M
         have q53 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q2 M)) q52 (@slack _ _ _ qi1 _ _ _ _ h)
         have q54 := RankCircuits.Mist.Rule.bridge_lr q2 M false q53 q51
         have q55 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 209, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => Real.log q2) fun h =>
                                                                               Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log M) fun h => Real.log q4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h =>
                                                                               RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))))
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h =>
           RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
           (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q6) fun h => Real.log q7))
           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => q8) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M))
           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (Real.log q2)) fun h => Real.log
           (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) 12 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M)) 209 rfl rfl
         have q56 := RankCircuits.Tropic.Lin.ofGood _ _ true q8 true _ _ q55 q54
         have q57 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 209 12))) q56 18
         have q58 := RankCircuits.Tropic.Step.pos_one RankCircuits.Mist.kit
         have q59 := RankCircuits.Mist.Rule.bridge_lr (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) q2 false q49 q58
         have q60 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 209, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => Real.log q2) fun h =>
                                                                               Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log M) fun h => Real.log q4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h =>
                                                                               RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))))
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h =>
           RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
           (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q6) fun h => Real.log q7))
           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => q8) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M))
           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (Real.log q2)) fun h => Real.log
           (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) 13 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (Real.log q2)) 209 rfl rfl
         have q61 := RankCircuits.Tropic.Lin.ofGood _ _ true q8 true _ _ q60 q59
         have q62 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 209 13))) q61 4
         have q63 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) false Real.log_one
         have q64 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 209, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => Real.log q2) fun h =>
                                                                               Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log M) fun h => Real.log q4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h =>
                                                                               RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))))
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h =>
           RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
           (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q6) fun h => Real.log q7))
           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => q8) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M))
           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (Real.log q2)) fun h => Real.log
           (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) 14 (Real.log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) 209 rfl rfl
         have q65 := RankCircuits.Tropic.Lin.ofGood _ _ _ q8 _ _ _ q64 q63
         have q66 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 209 14)) q65 4
         have q67 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q57 _ (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q66 _ q62)
         have q69 := @Eq.refl ℝ (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)
         have q70 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q4 (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4) q69 false false
         have q71 := RankCircuits.Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q4) false false
         have q72 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit M (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32) 31 rfl
         have q73 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit M q7 49 rfl
         have q82 := fun (q1 : (¬q2 ^ 14 / (M ^ 32)⁻¹ ≤ M ^ 50 :)) => have q39 := (fun (q36 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q5 q7)) => have q38 := (@Iff.mpr _
           (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q5 q7)) q37 q36 :); (q1 q38 :) :); have q43 := (fun
           (q35 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q5) => have q41 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q5 true q35 :); (RankCircuits.Mist.Rule.bridge_pn q5 q7 false q39 q40 q41 :) :);
           have q44 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log
           (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q6) false (RankCircuits.Mist.Rule.log_mul _ _ _ q34 q43) :); have q45 := (RankCircuits.Tropic.Lin.ofGood _ _ _ q8 _ _ _ q18 q44 :);
           have q46 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ (RankCircuits.Tropic.Lin.ofZero _ _ true q8 _ q33) (RankCircuits.Tropic.Pack.spot (Nat.pow 209 8)) q45 :); have q79 := (fun
           (q68 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q7) => have q74 := (@Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q7) (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false M) q73
           (RankCircuits.Tropic.Step.sign_zero _ _ q40 q68) :); have q75 := (@Iff.mpr (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32))
           (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false M) q72 q74 :); have q76 := (RankCircuits.Tropic.Step.prod_right _ q3 _ q5 q34 (Iff.mpr q70 (Iff.mpr q71 q75)) :);
           have q77 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q5 true q76 :); (RankCircuits.Mist.Rule.bridge_pn q5 q7 false q39 q40 q77 :) :); have q80 := (RankCircuits.Mist.Rule.bridge_s q5 q7 false q39 q79 :);
           (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit ({ base := 209, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                      (fun h => Real.log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => Real.log q2) fun h => Real.log
                                                                      (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h =>
                                                                      Real.log M) fun h => Real.log q4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => Real.log
                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
              (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
              RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q6)
              (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q6) fun h => Real.log q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => q8) fun h =>
              RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log
              (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (Real.log q2)) fun h => Real.log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) true q8 true (RankCircuits.Tropic.Pack.spot (Nat.pow 209 11))
              (@RankCircuits.Tropic.spot_intro _ _ 11 _ 209 rfl rfl) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
              (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 209 0)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times
              (RankCircuits.Tropic.Pack.spot (Nat.pow 209 1)) 14)))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 209 2)) 1)
              (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 209 3)) 32))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
              (RankCircuits.Tropic.Pack.spot (Nat.pow 209 4)) (RankCircuits.Tropic.Pack.spot (Nat.pow 209 2))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 209 5)))) (RankCircuits.Tropic.Pack.plus
              (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 209 6)) (RankCircuits.Tropic.Pack.spot (Nat.pow 209 4))) (RankCircuits.Tropic.Pack.swap
              (RankCircuits.Tropic.Pack.spot (Nat.pow 209 5))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 209 0)) (RankCircuits.Tropic.Pack.spot (Nat.pow 209 6)))
              (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 209 7))))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
              (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 209 8)) (RankCircuits.Tropic.Pack.spot (Nat.pow 209 9))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 209 7)))))
              (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 209 10)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
              (Nat.pow 209 3)) 50)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 209 11))
              (RankCircuits.Tropic.Pack.spot (Nat.pow 209 10))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 209 9))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus
              (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 209 12)) (RankCircuits.Tropic.Pack.spot (Nat.pow 209 3))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 209 1)))) 18)
              (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 209 13)) (RankCircuits.Tropic.Pack.spot (Nat.pow 209 1))) (RankCircuits.Tropic.Pack.swap
              (RankCircuits.Tropic.Pack.spot (Nat.pow 209 14)))) 4))))) (RankCircuits.Tropic.Pack.spot (Nat.pow 209 8))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
              (RankCircuits.Tropic.Pack.spot (Nat.pow 209 12))) 18) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 209 14)) 4) (RankCircuits.Tropic.Pack.times
              (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 209 13))) 4)))) (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q46 _ q67) 0 (@RankCircuits.Tropic.checked _ _ _ 209 rfl rfl) q80 :)
         exact Classical.byContradiction q82)) (by (set_option backward.isDefEq.respectTransparency false in
                                                    rename_i qi1
                                                    let q2 : ℝ := RankCircuits.Tropic.Step.one RankCircuits.Mist.kit
                                                    let q3 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 50
                                                    have q4 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log q2) (Real.log q3)
                                                    let q5 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log q3)
                                                    have q6 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 305, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                                                         (fun h => Real.log q3) fun h => Real.log M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => q5)
                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log q2) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M))) }) 2 q5 305 rfl rfl
                                                    have q7 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 305, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                                                         (fun h => Real.log q3) fun h => Real.log M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => q5)
                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log q2) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M))) }) 0
                                                      (Real.log q3) 305 rfl rfl
                                                    have q8 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 305, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                                                         (fun h => Real.log q3) fun h => Real.log M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => q5)
                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log q2) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M))) }) 3
                                                      (Real.log q2) 305 rfl rfl
                                                    have q9 := RankCircuits.Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 q4
                                                    have q10 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log q2) (Real.log M)
                                                    have q11 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 4 _ 305 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ _ 1 _ 305 rfl rfl) _ _ q8 q10
                                                    have q12 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q9) _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q11 50)
                                                    have q13 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rscale _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 0 _ 305 rfl rfl) _ _
                                                      (@RankCircuits.Tropic.spot_intro _ _ 1 _ 305 rfl rfl) 1 50 (@RankCircuits.Mist.Rule.log_pow M 50)) _ q12
                                                    have q15 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q2 q3
                                                    have q18 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit M q3 25 rfl
                                                    have q20 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q2 M
                                                    have q21 := @Iff.mp (1 ≤ M) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q2 M)) q20 (@one _ _ _ _ qi1 _ _ _ h)
                                                    have q23 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 305, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                                                          (fun h => Real.log q3) fun h => Real.log M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => q5)
                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log q2) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M))) }) 4
                                                      (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M)) 305 rfl rfl
                                                    have q26 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (Real.log q2) false Real.log_one
                                                    have q27 := RankCircuits.Tropic.Lin.ofGood _ _ _ q5 _ _ _ q8 q26
                                                    have q28 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 305 3)) q27 49
                                                    have q31 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit M q3 49 rfl
                                                    have q39 := fun (q1 : (¬1 ≤ M ^ 50 :)) => have q17 := (fun (q14 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q2 q3)) =>
                                                      have q16 := (@Iff.mpr (1 ≤ M ^ 50 :) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q2 q3)) q15 q14 :); (q1 q16 :) :);
                                                      have q19 := (RankCircuits.Mist.Rule.bridge_pn q2 q3 false q17 q18 :); have q22 := (RankCircuits.Mist.Rule.bridge_lr q2 M false q21 q19 :);
                                                      have q24 := (RankCircuits.Tropic.Lin.ofGood _ _ true q5 true _ _ q23 q22 :); have q25 := (RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap
                                                      (RankCircuits.Tropic.Pack.spot (Nat.pow 305 4))) q24 50 :); have q29 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ (RankCircuits.Tropic.Lin.ofZero _ _ true q5 _ q13) _
                                                      (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q28 _ q25) :); have q36 := (fun (q30 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q3) => have q32 := (@Iff.mp
                                                      (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q3) (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false M) q31 (RankCircuits.Tropic.Step.sign_zero _ _ q18 q30) :);
                                                      have q33 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit M true q32 :); have q34 := (RankCircuits.Mist.Rule.bridge_nn q2 M true q21 q33 :);
                                                      (RankCircuits.Mist.Rule.bridge_pn q2 q3 false q17 q18 q34 :) :); have q37 := (RankCircuits.Mist.Rule.bridge_s q2 q3 false q17 q36 :);
                                                      (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit ({ base := 305, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h =>
                                                                                                                 Real.log q3) fun h => Real.log M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => q5)
                                                         (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log q2) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M))) }) true q5 true
                                                         (RankCircuits.Tropic.Pack.spot (Nat.pow 305 2)) (@RankCircuits.Tropic.spot_intro _ _ 2 _ 305 rfl rfl) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                         (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 305 0)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times
                                                         (RankCircuits.Tropic.Pack.spot (Nat.pow 305 1)) 50))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                         (RankCircuits.Tropic.Pack.spot (Nat.pow 305 2)) (RankCircuits.Tropic.Pack.spot (Nat.pow 305 0))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 305 3)))))
                                                         (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 305 4)) (RankCircuits.Tropic.Pack.spot
                                                         (Nat.pow 305 1))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 305 3)))) 50))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                                                         (RankCircuits.Tropic.Pack.spot (Nat.pow 305 3)) 49) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 305 4))) 50))) q29 0
                                                         (@RankCircuits.Tropic.checked _ _ _ 305 rfl rfl) q37 :)
                                                    exact Classical.byContradiction q39)) x.2.isLt.le) (by positivity)

lemma bound (h : H.Budget w P M) (x y : Coord d j) :
    w.v (H.center P x y) ≤ (M ^ 650) ^ j := by
  rw [← H.function_eval h.clear]
  exact (h.function x y).center

lemma scaled (h : H.Budget w P M) (m : ℕ) [NeZero m] (x y : Coord d j) (i : Fin k) :
    w.v (cf i (H.transfer ((Chart.scaled E P m).jet k) x y)) ≤
      (M ^ 650) ^ j * (M ^ 46 * w.v m) ^ i.val := by
  rw [H.transfer_eq h.clear]
  have hp := (Chart.scaled_price m h.tiny.half).mono
    (show _ ≤ M ^ 46 * w.v m by rw [Disk.half_r, r]; (set_option backward.isDefEq.respectTransparency false in
                                                      rename_i qi1 _
                                                      let q2 := Geo.slack E w
                                                      have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                      let q4 := World.loss w 2
                                                      let q5 := DFunLike.coe (World.v w) (Nat.cast m)
                                                      let q6 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit q2 13
                                                      let q7 : ℝ := RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32)
                                                      let q8 : ℝ := RankCircuits.Tropic.Op.div RankCircuits.Mist.kit q7 q4
                                                      let q9 : ℝ := RankCircuits.Tropic.Op.div RankCircuits.Mist.kit q6 q8
                                                      let q10 := Real.log q9
                                                      let q11 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q9 q5
                                                      let q12 := Real.log q11
                                                      let q13 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46) q5
                                                      let q14 := Real.log q13
                                                      let q15 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q12 q14
                                                      have q16 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                        ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => Real.log q2) fun h => Real.log
                                                             (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                             (fun h => Real.log q7) fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7
                                                             (fun h => Real.log q4) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) (Real.log q8)) fun h => Real.log q8)
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h =>
                                                             RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10) fun h => Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                                        RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) q12) fun h => q12))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20
                                                        (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (Real.log q5)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46))
                                                        (Real.log q5)) q14)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (fun h => q14) fun h => q15)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q4) (Real.log q2))))) }) 0 (Real.log q6) 197 rfl rfl
                                                      have q17 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                        ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => Real.log q2) fun h => Real.log
                                                             (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                             (fun h => Real.log q7) fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7
                                                             (fun h => Real.log q4) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) (Real.log q8)) fun h => Real.log q8)
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h =>
                                                             RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10) fun h => Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                                        RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) q12) fun h => q12))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20
                                                        (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (Real.log q5)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46))
                                                        (Real.log q5)) q14)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (fun h => q14) fun h => q15)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q4) (Real.log q2))))) }) 1 (Real.log q2) 197 rfl rfl
                                                      have q18 := RankCircuits.Tropic.Lin.rscale _ _ _ _ q16 _ _ q17 _ _ (RankCircuits.Mist.Rule.log_pow q2 13)
                                                      have q19 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                        ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => Real.log q2) fun h => Real.log
                                                             (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                             (fun h => Real.log q7) fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7
                                                             (fun h => Real.log q4) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) (Real.log q8)) fun h => Real.log q8)
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h =>
                                                             RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10) fun h => Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                                        RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) q12) fun h => q12))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20
                                                        (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (Real.log q5)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46))
                                                        (Real.log q5)) q14)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (fun h => q14) fun h => q15)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q4) (Real.log q2))))) }) 2 (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32)) 197 rfl rfl
                                                      have q20 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                        ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => Real.log q2) fun h => Real.log
                                                             (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                             (fun h => Real.log q7) fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7
                                                             (fun h => Real.log q4) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) (Real.log q8)) fun h => Real.log q8)
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h =>
                                                             RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10) fun h => Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                                        RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) q12) fun h => q12))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20
                                                        (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (Real.log q5)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46))
                                                        (Real.log q5)) q14)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (fun h => q14) fun h => q15)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q4) (Real.log q2))))) }) 3 (Real.log M) 197 rfl rfl
                                                      have q21 := RankCircuits.Tropic.Lin.rscale _ _ _ _ q19 _ _ q20 _ _ (RankCircuits.Mist.Rule.log_pow M 32)
                                                      have q22 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q18) _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q21)
                                                      have q23 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q22 _ (@RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.radd _ _ _ _
                                                        (@RankCircuits.Tropic.spot_intro _ _ 4 _ 197 rfl rfl) _ _ q19 _ _ (@RankCircuits.Tropic.spot_intro _ _ 5 _ 197 rfl rfl) (@RankCircuits.Mist.Rule.log_inv _)) _
                                                        (@RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 6 _ 197 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ _ 7 _ 197 rfl rfl) _ _
                                                        (@RankCircuits.Tropic.spot_intro _ _ 5 _ 197 rfl rfl) (@RankCircuits.Mist.Rule.log_inv q4)))
                                                      have q24 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                        ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => Real.log q2) fun h => Real.log
                                                             (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                             (fun h => Real.log q7) fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7
                                                             (fun h => Real.log q4) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) (Real.log q8)) fun h => Real.log q8)
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h =>
                                                             RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10) fun h => Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                                        RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) q12) fun h => q12))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20
                                                        (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (Real.log q5)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46))
                                                        (Real.log q5)) q14)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (fun h => q14) fun h => q15)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q4) (Real.log q2))))) }) 4 (Real.log q7) 197 rfl rfl
                                                      have q25 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                        ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => Real.log q2) fun h => Real.log
                                                             (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                             (fun h => Real.log q7) fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7
                                                             (fun h => Real.log q4) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) (Real.log q8)) fun h => Real.log q8)
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h =>
                                                             RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10) fun h => Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                                        RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) q12) fun h => q12))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20
                                                        (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (Real.log q5)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46))
                                                        (Real.log q5)) q14)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (fun h => q14) fun h => q15)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q4) (Real.log q2))))) }) 6 (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) 197 rfl rfl
                                                      have q26 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                        ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => Real.log q2) fun h => Real.log
                                                             (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                             (fun h => Real.log q7) fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7
                                                             (fun h => Real.log q4) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) (Real.log q8)) fun h => Real.log q8)
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h =>
                                                             RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10) fun h => Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                                        RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) q12) fun h => q12))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20
                                                        (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (Real.log q5)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46))
                                                        (Real.log q5)) q14)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (fun h => q14) fun h => q15)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q4) (Real.log q2))))) }) 8 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log
                                                        (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) 197 rfl rfl
                                                      have q27 := @Eq.refl ℝ (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)))
                                                      have q28 := RankCircuits.Tropic.Lin.radd _ _ _ _ q24 _ _ q25 _ _ q26 q27
                                                      have q29 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 9 _ 197 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ _ 10 _ 197 rfl rfl) _ _ q26
                                                        (@RankCircuits.Tropic.Op.subRow _ _ _)
                                                      have q30 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q28) _ q29
                                                      have q31 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ _ _ (@RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 11 _ 197 rfl rfl) _ _
                                                        (@RankCircuits.Tropic.spot_intro _ _ 10 _ 197 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ _ 5 _ 197 rfl rfl) (@RankCircuits.Mist.Rule.log_inv q8))) _
                                                        (@RankCircuits.Tropic.Lin.radd _ _ _ _ q16 _ _ (@RankCircuits.Tropic.spot_intro _ _ 11 _ 197 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ _ 12 _ 197 rfl rfl) rfl)
                                                      have q32 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q23 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q30 _ q31)
                                                      have q33 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                        ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => Real.log q2) fun h => Real.log
                                                             (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                             (fun h => Real.log q7) fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7
                                                             (fun h => Real.log q4) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) (Real.log q8)) fun h => Real.log q8)
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h =>
                                                             RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10) fun h => Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                                        RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) q12) fun h => q12))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20
                                                        (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (Real.log q5)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46))
                                                        (Real.log q5)) q14)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (fun h => q14) fun h => q15)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q4) (Real.log q2))))) }) 13 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10) 197 rfl rfl
                                                      have q34 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                        ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => Real.log q2) fun h => Real.log
                                                             (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                             (fun h => Real.log q7) fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7
                                                             (fun h => Real.log q4) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) (Real.log q8)) fun h => Real.log q8)
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h =>
                                                             RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10) fun h => Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                                        RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) q12) fun h => q12))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20
                                                        (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (Real.log q5)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46))
                                                        (Real.log q5)) q14)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (fun h => q14) fun h => q15)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q4) (Real.log q2))))) }) 14 q10 197 rfl rfl
                                                      have q35 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                        ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => Real.log q2) fun h => Real.log
                                                             (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                             (fun h => Real.log q7) fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7
                                                             (fun h => Real.log q4) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) (Real.log q8)) fun h => Real.log q8)
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h =>
                                                             RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10) fun h => Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                                        RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) q12) fun h => q12))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20
                                                        (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (Real.log q5)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46))
                                                        (Real.log q5)) q14)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (fun h => q14) fun h => q15)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q4) (Real.log q2))))) }) 12 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log
                                                        (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) 197 rfl rfl
                                                      have q36 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log
                                                        (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10
                                                      have q37 := RankCircuits.Tropic.Lin.radd _ _ _ _ q33 _ _ q34 _ _ q35 q36
                                                      have q38 := RankCircuits.Tropic.Lin.radd _ _ _ _ q34 _ _ (@RankCircuits.Tropic.spot_intro _ _ 15 _ 197 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ _ 16 _ 197 rfl rfl) rfl
                                                      have q39 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q37) _ q38
                                                      have q40 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                        ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => Real.log q2) fun h => Real.log
                                                             (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                             (fun h => Real.log q7) fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7
                                                             (fun h => Real.log q4) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) (Real.log q8)) fun h => Real.log q8)
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h =>
                                                             RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10) fun h => Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                                        RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) q12) fun h => q12))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20
                                                        (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (Real.log q5)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46))
                                                        (Real.log q5)) q14)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (fun h => q14) fun h => q15)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q4) (Real.log q2))))) }) 17 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) q12) 197 rfl rfl
                                                      have q41 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                        ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => Real.log q2) fun h => Real.log
                                                             (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                             (fun h => Real.log q7) fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7
                                                             (fun h => Real.log q4) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) (Real.log q8)) fun h => Real.log q8)
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h =>
                                                             RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10) fun h => Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                                        RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) q12) fun h => q12))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20
                                                        (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (Real.log q5)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46))
                                                        (Real.log q5)) q14)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (fun h => q14) fun h => q15)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q4) (Real.log q2))))) }) 18 q12 197 rfl rfl
                                                      have q42 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                        ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => Real.log q2) fun h => Real.log
                                                             (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                             (fun h => Real.log q7) fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7
                                                             (fun h => Real.log q4) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) (Real.log q8)) fun h => Real.log q8)
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h =>
                                                             RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10) fun h => Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                                        RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) q12) fun h => q12))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20
                                                        (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (Real.log q5)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46))
                                                        (Real.log q5)) q14)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (fun h => q14) fun h => q15)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q4) (Real.log q2))))) }) 16 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) 197 rfl rfl
                                                      have q43 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) q12
                                                      have q44 := RankCircuits.Tropic.Lin.radd _ _ _ _ q40 _ _ q41 _ _ q42 q43
                                                      have q45 := RankCircuits.Tropic.Lin.rscale _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 19 _ 197 rfl rfl) _ _ q20 _ _ (RankCircuits.Mist.Rule.log_pow M 46)
                                                      have q46 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q44) _ q45
                                                      have q47 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                        ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => Real.log q2) fun h => Real.log
                                                             (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                             (fun h => Real.log q7) fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7
                                                             (fun h => Real.log q4) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) (Real.log q8)) fun h => Real.log q8)
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h =>
                                                             RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10) fun h => Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                                        RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) q12) fun h => q12))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20
                                                        (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (Real.log q5)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46))
                                                        (Real.log q5)) q14)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (fun h => q14) fun h => q15)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q4) (Real.log q2))))) }) 19 (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) 197 rfl rfl
                                                      have q48 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                        ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => Real.log q2) fun h => Real.log
                                                             (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                             (fun h => Real.log q7) fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7
                                                             (fun h => Real.log q4) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) (Real.log q8)) fun h => Real.log q8)
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h =>
                                                             RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10) fun h => Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                                        RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) q12) fun h => q12))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20
                                                        (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (Real.log q5)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46))
                                                        (Real.log q5)) q14)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (fun h => q14) fun h => q15)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q4) (Real.log q2))))) }) 15 (Real.log q5) 197 rfl rfl
                                                      have q49 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                        ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => Real.log q2) fun h => Real.log
                                                             (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                             (fun h => Real.log q7) fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7
                                                             (fun h => Real.log q4) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) (Real.log q8)) fun h => Real.log q8)
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h =>
                                                             RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10) fun h => Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                                        RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) q12) fun h => q12))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20
                                                        (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (Real.log q5)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46))
                                                        (Real.log q5)) q14)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (fun h => q14) fun h => q15)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q4) (Real.log q2))))) }) 20 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log
                                                        (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (Real.log q5)) 197 rfl rfl
                                                      have q50 := @Eq.refl ℝ (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (Real.log q5))
                                                      have q51 := RankCircuits.Tropic.Lin.radd _ _ _ _ q47 _ _ q48 _ _ q49 q50
                                                      have q52 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                        ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => Real.log q2) fun h => Real.log
                                                             (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                             (fun h => Real.log q7) fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7
                                                             (fun h => Real.log q4) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) (Real.log q8)) fun h => Real.log q8)
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h =>
                                                             RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10) fun h => Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                                        RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) q12) fun h => q12))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20
                                                        (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (Real.log q5)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46))
                                                        (Real.log q5)) q14)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (fun h => q14) fun h => q15)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q4) (Real.log q2))))) }) 21 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (Real.log q5)) q14) 197 rfl rfl
                                                      have q53 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                        ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => Real.log q2) fun h => Real.log
                                                             (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                             (fun h => Real.log q7) fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7
                                                             (fun h => Real.log q4) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) (Real.log q8)) fun h => Real.log q8)
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h =>
                                                             RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10) fun h => Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                                        RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) q12) fun h => q12))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20
                                                        (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (Real.log q5)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46))
                                                        (Real.log q5)) q14)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (fun h => q14) fun h => q15)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q4) (Real.log q2))))) }) 22 q14 197 rfl rfl
                                                      have q54 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46))
                                                        (Real.log q5)) q14
                                                      have q55 := RankCircuits.Tropic.Lin.radd _ _ _ _ q52 _ _ q53 _ _ q49 q54
                                                      have q56 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q51) _ q55
                                                      have q57 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log q2) (Real.log M)
                                                      have q58 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 24 _ 197 rfl rfl) _ _ q20 _ _ q17 q57
                                                      have q59 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log q4) (Real.log q2)
                                                      have q60 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 25 _ 197 rfl rfl) _ _ q17 _ _ (@RankCircuits.Tropic.spot_intro _ _ 7 _ 197 rfl rfl) q59
                                                      have q61 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q58 14) _ q60
                                                      have q62 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q12 q14
                                                      have q63 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 23 q15 197 rfl rfl) _ _ q53 _ _ q41 q62
                                                      have q64 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q63) _ q61
                                                      have q65 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q39 _ q46) _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q56 _ q64)
                                                      have q66 := RankCircuits.Tropic.Lin.ofZero _ _ true q15 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q32 _ q65)
                                                      have q67 := @Eq.refl ℝ (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                                                      have q68 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                        ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => Real.log q2) fun h => Real.log
                                                             (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                             (fun h => Real.log q7) fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7
                                                             (fun h => Real.log q4) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) (Real.log q8)) fun h => Real.log q8)
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h =>
                                                             RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10) fun h => Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                                        RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) q12) fun h => q12))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20
                                                        (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (Real.log q5)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46))
                                                        (Real.log q5)) q14)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (fun h => q14) fun h => q15)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q4) (Real.log q2))))) }) 5 (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) 197 rfl rfl
                                                      have q69 := RankCircuits.Tropic.Lin.ofGood _ _ _ q15 _ _ _ q68 (RankCircuits.Tropic.Step.of_zero _ _ false q67)
                                                      have q70 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q66 (RankCircuits.Tropic.Pack.spot (Nat.pow 197 5)) q69
                                                      have q71 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit q7 q4
                                                      have q74 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q11 q13
                                                      have q77 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit M (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46) 23 rfl
                                                      have q78 := @RankCircuits.Mist.Abs.basic ℂ Complex.instField (World.v w) (Nat.cast m)
                                                      have q79 := RankCircuits.Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q13) false false q77 (And.left q78)
                                                      have q80 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit q6 q8
                                                      have q81 := @Eq.refl ℝ (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)
                                                      have q82 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q8 (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8) q81 false false
                                                      have q89 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                        ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => Real.log q2) fun h => Real.log
                                                             (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                             (fun h => Real.log q7) fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7
                                                             (fun h => Real.log q4) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) (Real.log q8)) fun h => Real.log q8)
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h =>
                                                             RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10) fun h => Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                                        RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) q12) fun h => q12))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20
                                                        (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (Real.log q5)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46))
                                                        (Real.log q5)) q14)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (fun h => q14) fun h => q15)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q4) (Real.log q2))))) }) 9 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) (Real.log q8)) 197 rfl rfl
                                                      have q112 := RankCircuits.Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q7) false false
                                                      have q113 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit M (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32) 31 rfl
                                                      have q114 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit M (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46) 45 rfl
                                                      have q128 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) q2
                                                      have q129 := @Iff.mp (1 ≤ q2) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                        (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) q2)) q128 (And.left (Geo.slack_basic E w))
                                                      have q131 := fun (q127 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q2) => have q130 := (RankCircuits.Mist.Rule.bridge_nn
                                                        (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) q2 true q129 q127 :); (RankCircuits.Tropic.Step.pos_one _ q130 :)
                                                      have q132 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q2 M
                                                      have q133 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q2 M)) q132 (@slack _ _ _ qi1 _ _ _ _ h)
                                                      have q134 := RankCircuits.Mist.Rule.bridge_lr q2 M false q133 q131
                                                      have q135 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                        ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => Real.log q2) fun h => Real.log
                                                             (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                             (fun h => Real.log q7) fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7
                                                             (fun h => Real.log q4) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) (Real.log q8)) fun h => Real.log q8)
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h =>
                                                             RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10) fun h => Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                                        RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) q12) fun h => q12))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20
                                                        (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (Real.log q5)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46))
                                                        (Real.log q5)) q14)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (fun h => q14) fun h => q15)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q4) (Real.log q2))))) }) 24 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M)) 197 rfl rfl
                                                      have q136 := RankCircuits.Tropic.Lin.ofGood _ _ true q15 true _ _ q135 q134
                                                      have q137 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 24))) q136 14
                                                      have q140 := RankCircuits.Tropic.Step.pow_odd RankCircuits.Mist.kit q2 q6 6 rfl true
                                                      have q143 := fun (q139 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q6) => have q141 := (Iff.mp q140 (RankCircuits.Tropic.Step.sign_cover _ _ q139) :);
                                                        have q142 := (RankCircuits.Mist.Rule.bridge_nn (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) q2 true q129 q141 :); (RankCircuits.Tropic.Step.pos_one _ q142 :)
                                                      have q144 := RankCircuits.Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q7) true false
                                                      have q145 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit M (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32) 16 rfl
                                                      have q146 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q4 (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4) rfl true true
                                                      have q148 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q8 (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8) q81 true true
                                                      have q153 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q4 q2
                                                      have q154 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q4 q2)) q153 (And.right (Geo.slack_basic E w))
                                                      have q156 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                        ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => Real.log q2) fun h => Real.log
                                                             (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                             (fun h => Real.log q7) fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7
                                                             (fun h => Real.log q4) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) (Real.log q8)) fun h => Real.log q8)
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h =>
                                                             RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))))))
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10) fun h => Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                                        RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) q12) fun h => q12))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20
                                                        (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (Real.log q5)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46))
                                                        (Real.log q5)) q14)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (fun h => q14) fun h => q15)
                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M)) fun h =>
                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q4) (Real.log q2))))) }) 25 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q4) (Real.log q2)) 197 rfl rfl
                                                      have q166 := fun (q1 : (¬q2 ^ 13 / ((M ^ 32)⁻¹ / q4) * q5 ≤ M ^ 46 * q5 :)) => have q76 := (fun (q73 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true
                                                        (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q11 q13)) => have q75 := (@Iff.mpr _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true
                                                        (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q11 q13)) q74 q73 :); (q1 q75 :) :); have q87 := (fun (q72 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q8) =>
                                                        have q83 := (RankCircuits.Tropic.Step.prod_right _ q6 _ q9 q80 (Iff.mpr q82 q72) :); have q84 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q9 true q83 :);
                                                        have q85 := (RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl _ false q84 (And.left q78) :); (RankCircuits.Mist.Rule.bridge_pn q11 q13 false q76 q79 q85 :) :);
                                                        have q88 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7)
                                                        (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) (Real.log q8)) true (RankCircuits.Mist.Rule.log_mul _ _ _ q71 q87) :);
                                                        have q90 := (RankCircuits.Tropic.Lin.ofGood _ _ _ q15 _ _ _ q89 q88 :); have q95 := (fun (q91 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q9) =>
                                                        have q92 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q9 true q91 :); have q93 := (RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl _ false q92 (And.left q78) :);
                                                        (RankCircuits.Mist.Rule.bridge_pn q11 q13 false q76 q79 q93 :) :); have q96 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10) false
                                                        (RankCircuits.Mist.Rule.log_mul _ _ _ q80 q95) :); have q97 := (RankCircuits.Tropic.Lin.ofGood _ _ _ q15 _ _ _ q33 q96 :); have q98 := (RankCircuits.Tropic.Lin.plus _ _ _ _
                                                        (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 9))) q90 (RankCircuits.Tropic.Pack.spot (Nat.pow 197 13)) q97 :); have q103 := (fun
                                                        (q100 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q9) => have q101 := (RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl true false
                                                        (RankCircuits.Tropic.Step.sign_cover _ _ q100) (And.left q78) :); (RankCircuits.Mist.Rule.bridge_pn q11 q13 false q76 q79 q101 :) :); have q107 := (fun
                                                        (q99 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q5) => have q104 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q5 true q99 :);
                                                        have q105 := (RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q103) q104 :); (RankCircuits.Mist.Rule.bridge_pn q11 q13 false q76 q79 q105 :) :);
                                                        have q108 := (RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q9 q5 q11 (@Eq.refl ℝ q11) q95 q107 :); have q109 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit
                                                        (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) q12) false (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q108) :);
                                                        have q110 := (RankCircuits.Tropic.Lin.ofGood _ _ _ q15 _ _ _ q40 q109 :); have q122 := (fun (q111 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false
                                                        (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) => have q115 := (@Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false
                                                        (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false M) q114 q111 :); have q116 := (@Iff.mpr
                                                        (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32))
                                                        (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false M) q113 q115 :); have q117 := (RankCircuits.Tropic.Step.prod_left RankCircuits.Mist.kit q7
                                                        (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4) q8 q71 (Iff.mpr q112 q116) :); have q118 := (RankCircuits.Tropic.Step.prod_right _ q6 _ q9 q80 (Iff.mpr q82 q117) :);
                                                        have q119 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q9 true q118 :); have q120 := (RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl _ false q119 (And.left q78) :);
                                                        (RankCircuits.Mist.Rule.bridge_pn q11 q13 false q76 q79 q120 :) :); have q123 := (RankCircuits.Tropic.Step.prod_nz _ _ _ _ rfl q122 q107 :);
                                                        have q124 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log
                                                        (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (Real.log q5)) q14) true (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q123) :);
                                                        have q125 := (RankCircuits.Tropic.Lin.ofGood _ _ _ q15 _ _ _ q52 q124 :); have q126 := (RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 197 17)) q110
                                                        (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 21))) q125 :); have q152 := (fun (q138 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q4) =>
                                                        have q147 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q8 q71 _ _ (Iff.mpr q144 q145) (Iff.mpr q146 q138) :); have q149 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q9 q80 _ _
                                                        (Classical.byContradiction q143) (Iff.mpr q148 q147) :); have q150 := (RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl true false q149 (And.left q78) :);
                                                        (RankCircuits.Mist.Rule.bridge_pn q11 q13 false q76 q79 q150 :) :); have q155 := (RankCircuits.Mist.Rule.bridge_lr q4 q2 false q154 q152 :);
                                                        have q157 := (RankCircuits.Tropic.Lin.ofGood _ _ true q15 true _ _ q156 q155 :); have q158 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q137 (RankCircuits.Tropic.Pack.swap
                                                        (RankCircuits.Tropic.Pack.spot (Nat.pow 197 25))) q157 :); have q159 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q126 _ q158 :); have q160 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _
                                                        (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q70 _ q98) _ q159 :); have q163 := (fun (q161 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q13) =>
                                                        RankCircuits.Tropic.Step.prod_nz _ _ _ _ rfl q122 q107 (RankCircuits.Tropic.Step.sign_zero _ _ q79 q161) :); have q164 := (RankCircuits.Mist.Rule.bridge_s q11 q13 false q76 q163 :);
                                                        (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5
                                                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q6)
                                                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => Real.log q2) fun h => Real.log
                                                                                                                   (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h =>
                                                                                                                   Real.log M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => Real.log q7) fun h =>
                                                                                                                   RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))
                                                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => Real.log q4) fun h =>
                                                                                                                   RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log
                                                                                                                   (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10
                                                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                                                   (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q7) (Real.log
                                                                                                                   (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) (Real.log q8)) fun h => Real.log q8)
                                                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))
                                                                                                                   fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log
                                                                                                                   (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)))))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18
                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                           (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10)
                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10) fun h => Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                                           RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                           (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (Real.log q5)) q12) fun h => q12))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21
                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20
                                                           (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46)) (Real.log q5)) fun h =>
                                                           RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit M 46))
                                                           (Real.log q5)) q14)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (fun h => q14) fun h => q15)
                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log M)) fun h =>
                                                           RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q4) (Real.log q2))))) }) true q15 true (RankCircuits.Tropic.Pack.spot (Nat.pow 197 23))
                                                           (@RankCircuits.Tropic.spot_intro _ _ 23 _ 197 rfl rfl) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                           (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                                                           (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 197 0)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                                                           (Nat.pow 197 1)) 13)))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 197 2)) 1)
                                                           (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 197 3)) 32))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                           (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 197 4)) (RankCircuits.Tropic.Pack.spot (Nat.pow 197 2))) (RankCircuits.Tropic.Pack.swap
                                                           (RankCircuits.Tropic.Pack.spot (Nat.pow 197 5)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 197 6))
                                                           (RankCircuits.Tropic.Pack.spot (Nat.pow 197 7))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 5)))))) (RankCircuits.Tropic.Pack.plus
                                                           (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 197 4))
                                                           (RankCircuits.Tropic.Pack.spot (Nat.pow 197 6))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 8))))) (RankCircuits.Tropic.Pack.plus
                                                           (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 197 9)) (RankCircuits.Tropic.Pack.spot (Nat.pow 197 10))) (RankCircuits.Tropic.Pack.swap
                                                           (RankCircuits.Tropic.Pack.spot (Nat.pow 197 8))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                           (RankCircuits.Tropic.Pack.spot (Nat.pow 197 11)) (RankCircuits.Tropic.Pack.spot (Nat.pow 197 10))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 5)))))
                                                           (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 197 0)) (RankCircuits.Tropic.Pack.spot (Nat.pow 197 11)))
                                                           (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 12))))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                           (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 197 13)) (RankCircuits.Tropic.Pack.spot
                                                           (Nat.pow 197 14))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 12))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                           (RankCircuits.Tropic.Pack.spot (Nat.pow 197 14)) (RankCircuits.Tropic.Pack.spot (Nat.pow 197 15))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 16)))))
                                                           (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 197 17))
                                                           (RankCircuits.Tropic.Pack.spot (Nat.pow 197 18))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 16))))) (RankCircuits.Tropic.Pack.plus
                                                           (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 197 19)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                                                           (Nat.pow 197 3)) 46))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                           (RankCircuits.Tropic.Pack.spot (Nat.pow 197 19)) (RankCircuits.Tropic.Pack.spot (Nat.pow 197 15))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 20)))))
                                                           (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 197 21)) (RankCircuits.Tropic.Pack.spot (Nat.pow 197 22)))
                                                           (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 20))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                                                           (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 197 23)) (RankCircuits.Tropic.Pack.spot (Nat.pow 197 22))) (RankCircuits.Tropic.Pack.swap
                                                           (RankCircuits.Tropic.Pack.spot (Nat.pow 197 18))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                           (RankCircuits.Tropic.Pack.spot (Nat.pow 197 24)) (RankCircuits.Tropic.Pack.spot (Nat.pow 197 3))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                           (Nat.pow 197 1)))) 14) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 197 25)) (RankCircuits.Tropic.Pack.spot
                                                           (Nat.pow 197 1))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 7))))))))) (RankCircuits.Tropic.Pack.spot (Nat.pow 197 5)))
                                                           (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 9))) (RankCircuits.Tropic.Pack.spot (Nat.pow 197 13))))
                                                           (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 197 17)) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                           (Nat.pow 197 21)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 24))) 14)
                                                           (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 25)))))) q160 0 (@RankCircuits.Tropic.checked _ _ _ 197 rfl rfl) q164 :)
                                                      exact Classical.byContradiction q166))
  exact (h.function x y).cauchy hp i

end Packet.Budget

end OAI.NumberTheory.ShaFiniteness.Jets
