-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Jets.TransferBound

/-!
## Bounds on multiplication matrices from the disk norm
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits.EC Jet FF Classical

lemma flat_mem {ι R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] {k : ℕ}
    {S : Type*} [SetLike S R] [SubringClass S R] {s : S} {M : Matrix ι ι (Jet k R)}
    (h : ∀ x y, (M x y).Based s) (x y) :
    flat M x y ∈ s := by
  rw [flat_apply,toe_coeff]
  split
  · exact h _ _ _
  · exact zero_mem _

abbrev Leaf (d j k : ℕ) := Coord d j × Fin k

lemma card_leaf {d j k : ℕ} [NeZero d] : Fintype.card (Leaf d j k) = j*d^2*k := by
  rw [Fintype.card_prod, card_coord, Fintype.card_fin]

namespace Disk

variable {E : Geo} {w : World} {d j k : ℕ} [NeZero d] {P : Pt} {D : Disk E w}
  {A : Read E P (Jet k ℂ)} {B C M : ℝ} {f : FF E}

/-- A read at a point has gain `C` if it sends the unit ball of
disk-bounded functions into `C` in coefficient max norm.
Used even when the disk reductions have high residue degree. -/
structure Gain (D : Disk E w) (A : Read E P (Jet k ℂ)) (C : ℝ) : Prop where
  mem : P ∈ D
  one : 1 ≤ C
  le {B : ℝ} {f : FF E} : D.Holds f B → ∀ i, w.v (cf i (A.get f)) ≤ B * C

lemma Gain.mono (h : D.Gain A B) (hle : B ≤ C) : D.Gain A C :=
  ⟨h.mem, h.one.trans hle, fun hf i =>
    (h.le hf i).trans (mul_le_mul_of_nonneg_left hle hf.nonneg)⟩

lemma gain_constant (hp : P ∈ D) : D.Gain (Read.constantAt E P (Jet k ℂ)) 1 := by
  refine ⟨hp, le_rfl, ?_⟩
  intro B f hf i
  rw [Read.constantAt_get, Jet.algebraMap_eq, cf_con, mul_one]
  split
  · exact hf.le hp
  · rw [map_zero]; exact hf.nonneg

lemma Price.gain {L : Chart E P} (h : D.Price L C) (hc : 1 ≤ C) :
    D.Gain (L.jet k) (C ^ k) :=
  ⟨h.mem, one_le_pow₀ hc, fun hf i =>
    (hf.cauchy h i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc i.isLt.le) hf.nonneg)⟩

omit [NeZero d] in
lemma Gain.obs (h : D.half.Gain A C) (ht : D.Tiny) (hm : E.slack w ^ 14 / D.r ≤ M)
    (x : Coord d j) (hf : D.Holds (shift x.1.val f) B) (i) :
    w.v (cf i (A.obs d j f x)) ≤ B * M ^ j * C := by
  rw [Read.obs, A.cf_move (hf.reg (D.half_sub _ h.mem))]
  have ha : 1 ≤ E.slack w ^ 14 / D.r := by (set_option backward.isDefEq.respectTransparency false in
                                            let q2 := Geo.slack E w
                                            let q3 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit q2 14
                                            let q4 : ℝ := RankCircuits.Tropic.Op.div RankCircuits.Mist.kit q3 D.r
                                            let q5 := Real.log q4
                                            let q6 : ℝ := RankCircuits.Tropic.Step.one RankCircuits.Mist.kit
                                            let q7 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q6) q5
                                            have q8 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 103, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                                                                 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1
                                                                                                                 (fun h => Real.log q2) fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r)))
                                                                                                                 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log D.r) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                                                                 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit
                                                                                                                 (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r)))))
                                                                                                                 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                              RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r))) q5)
                                              (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => q5) fun h => q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => Real.log q6)
                                              (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log D.r) (Real.log q6)) fun h =>
                                              RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q6) (Real.log q2)))) }) 2 (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r)) 103 rfl rfl
                                            have q9 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 103, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                                                                 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1
                                                                                                                 (fun h => Real.log q2) fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r)))
                                                                                                                 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log D.r) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                                                                 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit
                                                                                                                 (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r)))))
                                                                                                                 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                              RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r))) q5)
                                              (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => q5) fun h => q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => Real.log q6)
                                              (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log D.r) (Real.log q6)) fun h =>
                                              RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q6) (Real.log q2)))) }) 3 (Real.log D.r) 103 rfl rfl
                                            have q10 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 103, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1
                                                                                                                  (fun h => Real.log q2) fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r)))
                                                                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log D.r) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                                                                  (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit
                                                                                                                  (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r)))))
                                                                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                              RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r))) q5)
                                              (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => q5) fun h => q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => Real.log q6)
                                              (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log D.r) (Real.log q6)) fun h =>
                                              RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q6) (Real.log q2)))) }) 4 (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) 103 rfl rfl
                                            have q11 := RankCircuits.Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 (RankCircuits.Mist.Rule.log_inv D.r)
                                            have q12 := RankCircuits.Tropic.Lin.rzNeg _ _ _ (@RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 0 _ 103 rfl rfl) _ _ q8 _ _
                                              (@RankCircuits.Tropic.spot_intro _ _ 5 _ 103 rfl rfl) rfl)
                                            have q13 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rscale _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 0 _ 103 rfl rfl) _ _
                                              (@RankCircuits.Tropic.spot_intro _ _ 1 _ 103 rfl rfl) 1 14 (@RankCircuits.Mist.Rule.log_pow q2 14)) _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q11 _ q12)
                                            have q14 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 103, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1
                                                                                                                  (fun h => Real.log q2) fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r)))
                                                                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log D.r) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                                                                  (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit
                                                                                                                  (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r)))))
                                                                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                              RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r))) q5)
                                              (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => q5) fun h => q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => Real.log q6)
                                              (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log D.r) (Real.log q6)) fun h =>
                                              RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q6) (Real.log q2)))) }) 6 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit
                                              (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r))) q5) 103 rfl rfl
                                            have q15 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 103, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1
                                                                                                                  (fun h => Real.log q2) fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r)))
                                                                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log D.r) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                                                                  (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit
                                                                                                                  (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r)))))
                                                                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                              RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r))) q5)
                                              (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => q5) fun h => q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => Real.log q6)
                                              (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log D.r) (Real.log q6)) fun h =>
                                              RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q6) (Real.log q2)))) }) 7 q5 103 rfl rfl
                                            have q16 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 103, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1
                                                                                                                  (fun h => Real.log q2) fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r)))
                                                                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log D.r) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                                                                  (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit
                                                                                                                  (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r)))))
                                                                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                              RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r))) q5)
                                              (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => q5) fun h => q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => Real.log q6)
                                              (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log D.r) (Real.log q6)) fun h =>
                                              RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q6) (Real.log q2)))) }) 5 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log
                                              (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r))) 103 rfl rfl
                                            have q17 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log
                                              (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r))) q5
                                            have q18 := RankCircuits.Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ q16 q17
                                            have q19 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log q6) q5
                                            have q20 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 8 q7 103 rfl rfl) _ _ q15 _ _ (@RankCircuits.Tropic.spot_intro _ _ 9 _ 103 rfl rfl) q19
                                            have q21 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q18 _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q20)
                                            have q22 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log D.r) (Real.log q6)
                                            have q23 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 10 _ 103 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ _ 9 _ 103 rfl rfl) _ _ q9 q22
                                            have q24 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log q6) (Real.log q2)
                                            have q25 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 103, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1
                                                                                                                  (fun h => Real.log q2) fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r)))
                                                                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log D.r) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                                                                  (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit
                                                                                                                  (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r)))))
                                                                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                              RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r))) q5)
                                              (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => q5) fun h => q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => Real.log q6)
                                              (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log D.r) (Real.log q6)) fun h =>
                                              RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q6) (Real.log q2)))) }) 11 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q6) (Real.log q2)) 103 rfl rfl
                                            have q26 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 103, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1
                                                                                                                  (fun h => Real.log q2) fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r)))
                                                                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log D.r) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                                                                  (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit
                                                                                                                  (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r)))))
                                                                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                              RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r))) q5)
                                              (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => q5) fun h => q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => Real.log q6)
                                              (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log D.r) (Real.log q6)) fun h =>
                                              RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q6) (Real.log q2)))) }) 1 (Real.log q2) 103 rfl rfl
                                            have q27 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 103, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1
                                                                                                                  (fun h => Real.log q2) fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r)))
                                                                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log D.r) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                                                                  (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit
                                                                                                                  (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r)))))
                                                                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                              RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r))) q5)
                                              (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => q5) fun h => q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => Real.log q6)
                                              (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log D.r) (Real.log q6)) fun h =>
                                              RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q6) (Real.log q2)))) }) 9 (Real.log q6) 103 rfl rfl
                                            have q28 := RankCircuits.Tropic.Lin.radd _ _ _ _ q25 _ _ q26 _ _ q27 q24
                                            have q29 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q23 _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q28 14)
                                            have q30 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q13 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q21 _ q29)
                                            have q31 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit q3 D.r
                                            have q33 := RankCircuits.Tropic.Op.ltNot RankCircuits.Mist.kit (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) D.r
                                            have q34 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit q2 q3 13 rfl
                                            have q37 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q6 q2
                                            have q38 := @Iff.mp (1 ≤ q2) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q6 q2)) q37 (And.left (Geo.slack_basic E w))
                                            have q40 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit D.r q6
                                            have q41 := @Iff.mp (D.r ≤ 1) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit D.r q6)) q40 (@le_one E w D)
                                            have q44 := fun (q32 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q3) => have q35 := (@Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q3)
                                              (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q2) q34 q32 :); have q36 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q2 true q35 :);
                                              have q39 := (RankCircuits.Mist.Rule.bridge_nn q6 q2 true q38 q36 :); have q42 := (RankCircuits.Mist.Rule.bridge_nn D.r q6 true q41 q39 :);
                                              (@Iff.mp (0 < D.r) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true D.r) q33 (@pos E w D) q42 :)
                                            have q47 := fun (q45 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r)) => @Iff.mp (0 < D.r)
                                              (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true D.r) q33 (@pos E w D) (@Iff.mp _ _ (@RankCircuits.Tropic.Step.inv_good _ _ _ rfl _ _) (@RankCircuits.Tropic.Step.of_zero _ _ _ q45))
                                            have q48 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q3 (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r) q4 q31 q44 q47
                                            have q49 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log
                                              (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r))) q5) true (RankCircuits.Mist.Rule.log_mul _ _ _ q31 q48)
                                            have q50 := RankCircuits.Tropic.Lin.ofGood _ _ _ q7 _ _ _ q14 q49
                                            have q51 := @Eq.refl ℝ (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                                            have q52 := RankCircuits.Tropic.Lin.ofGood _ _ _ q7 _ _ _ q10 (RankCircuits.Tropic.Step.of_zero _ _ false q51)
                                            have q53 := RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 103 4)) q52 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 103 6))) q50
                                            have q54 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ (RankCircuits.Tropic.Lin.ofZero _ _ true q7 _ q30) _ q53
                                            have q58 := fun (q55 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q6) => have q56 := (RankCircuits.Mist.Rule.bridge_nn D.r q6 true q41 q55 :);
                                              (@Iff.mp (0 < D.r) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true D.r) q33 (@pos E w D) q56 :)
                                            have q59 := RankCircuits.Mist.Rule.bridge_lr q6 q2 false q38 q58
                                            have q60 := RankCircuits.Tropic.Lin.ofGood _ _ true q7 true _ _ q25 q59
                                            have q61 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 103 11))) q60 14
                                            have q62 := @Iff.mp (0 < D.r) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true D.r) q33 (@pos E w D)
                                            have q63 := RankCircuits.Mist.Rule.bridge_lr D.r q6 false q41 q62
                                            have q64 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 103, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1
                                                                                                                  (fun h => Real.log q2) fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r)))
                                                                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log D.r) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                                                                  (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit
                                                                                                                  (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r)))))
                                                                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                              RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r))) q5)
                                              (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => q5) fun h => q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => Real.log q6)
                                              (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log D.r) (Real.log q6)) fun h =>
                                              RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q6) (Real.log q2)))) }) 10 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log D.r) (Real.log q6)) 103 rfl rfl
                                            have q65 := RankCircuits.Tropic.Lin.ofGood _ _ true q7 true _ _ q64 q63
                                            have q66 := RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 103 10))) q65 _ q61
                                            have q67 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (Real.log q6) false Real.log_one
                                            have q68 := RankCircuits.Tropic.Lin.ofGood _ _ _ q7 _ _ _ q27 q67
                                            have q69 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 103 9)) q68 12
                                            have q70 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q54 _ (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q69 _ q66)
                                            have q72 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q6 q4
                                            have q76 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit q2 q3 7 rfl
                                            have q79 := fun (q77 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r)) => @Iff.mp (0 < D.r)
                                              (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true D.r) q33 (@pos E w D) (@Iff.mp _ _ (@RankCircuits.Tropic.Step.inv_good _ _ _ rfl _ _) (@RankCircuits.Tropic.Step.sign_cover _ _ q77))
                                            have q80 := RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q3 (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r) q4 q31 false false q76 (byContradiction q79)
                                            have q82 := fun (q75 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q4) => RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q3
                                              (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r) q4 q31 q44 q47 (RankCircuits.Tropic.Step.sign_zero _ _ q80 q75)
                                            have q85 := fun (q1 : (¬1 ≤ q2 ^ 14 / D.r :)) => have q74 := (fun (q71 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q6 q4)) =>
                                              have q73 := (@Iff.mpr (1 ≤ q2 ^ 14 / D.r :) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q6 q4)) q72 q71 :); (q1 q73 :) :);
                                              have q83 := (RankCircuits.Mist.Rule.bridge_s q6 q4 false q74 q82 :);
                                              (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit ({ base := 103, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                                                         (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h =>
                                                                                                         Real.log q2) fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r)))
                                                                                                         (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log D.r) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h =>
                                                                                                         RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log
                                                                                                         (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r))))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log
                                                 (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r))) q5) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => q5) fun h => q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                 (fun h => Real.log q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log D.r) (Real.log q6)) fun h =>
                                                 RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q6) (Real.log q2)))) }) true q7 true (RankCircuits.Tropic.Pack.spot (Nat.pow 103 8))
                                                 (@RankCircuits.Tropic.spot_intro _ _ 8 _ 103 rfl rfl) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 103 0)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times
                                                 (RankCircuits.Tropic.Pack.spot (Nat.pow 103 1)) 14))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                                                 (Nat.pow 103 2)) (RankCircuits.Tropic.Pack.spot (Nat.pow 103 3))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 103 4)))) (RankCircuits.Tropic.Pack.swap
                                                 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 103 0)) (RankCircuits.Tropic.Pack.spot (Nat.pow 103 2))) (RankCircuits.Tropic.Pack.swap
                                                 (RankCircuits.Tropic.Pack.spot (Nat.pow 103 5))))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                 (RankCircuits.Tropic.Pack.spot (Nat.pow 103 6)) (RankCircuits.Tropic.Pack.spot (Nat.pow 103 7))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 103 5))))
                                                 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 103 8)) (RankCircuits.Tropic.Pack.spot (Nat.pow 103 7)))
                                                 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 103 9)))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                 (RankCircuits.Tropic.Pack.spot (Nat.pow 103 10)) (RankCircuits.Tropic.Pack.spot (Nat.pow 103 9))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 103 3))))
                                                 (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 103 11)) (RankCircuits.Tropic.Pack.spot (Nat.pow 103 1)))
                                                 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 103 9)))) 14)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 103 4))
                                                 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 103 6))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                                                 (Nat.pow 103 9)) 12) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 103 10))) (RankCircuits.Tropic.Pack.times
                                                 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 103 11))) 14)))) q70 0 (@RankCircuits.Tropic.checked _ _ _ 103 rfl rfl) q83 :)
                                            exact byContradiction q85)
  apply h.le
  exact (hf.moving ht _).mono (mul_le_mul_of_nonneg_left
    (pow_raise (one_pos.trans_le ha).le hm (ha.trans hm) x.2.isLt.le) hf.nonneg)

lemma Gain.mult (h : D.half.Gain A C) (ht : D.Tiny) (hm : E.slack w ^ 14 / D.r ≤ M)
    (x y : Leaf d j k)
    (hf : D.Holds (shift x.1.1.val f) B ∨ D.Holds (shift y.1.1.val f) B) :
    w.v (flat (A.mult d j f) x y) ≤ B * M ^ j * C := by
  have hB := hf.elim Holds.nonneg Holds.nonneg
  have h0 : w.v 0 ≤ B * M ^ j * C := by
    rw [map_zero]
    exact mul_nonneg (mul_nonneg hB (pow_nonneg (by (set_option backward.isDefEq.respectTransparency false in
                                                     let q3 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit (Geo.slack E w) 14
                                                     have q4 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit q3 D.r
                                                     have q5 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit (Geo.slack E w) q3 7 rfl
                                                     have q7 := RankCircuits.Tropic.Op.ltNot RankCircuits.Mist.kit (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) D.r
                                                     have q9 := fun (q6 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r)) => @Iff.mp (0 < D.r)
                                                       (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true D.r) q7 (@pos E w D) (@Iff.mp _ _ (@RankCircuits.Tropic.Step.inv_good _ _ _ rfl _ _)
                                                       (@RankCircuits.Tropic.Step.sign_cover _ _ q6))
                                                     have q10 := RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q3 (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit D.r)
                                                       (RankCircuits.Tropic.Op.div RankCircuits.Mist.kit q3 D.r) q4 false false q5 (byContradiction q9)
                                                     have q11 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.div RankCircuits.Mist.kit q3 D.r) M
                                                     have q12 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                       (RankCircuits.Tropic.Op.div RankCircuits.Mist.kit q3 D.r) M)) q11 hm
                                                     have q14 := fun (q2 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false M) => RankCircuits.Mist.Rule.bridge_np
                                                       (RankCircuits.Tropic.Op.div RankCircuits.Mist.kit q3 D.r) M true q12 q2 q10
                                                     exact byContradiction (fun (q1 : ¬0 ≤ M) => q1 (byContradiction q14)))) _))
      (zero_le_one.trans h.one)
  rw [flat_coeff, Read.mult_apply]
  split
  · split
    · next he =>
        apply h.obs ht hm
        rw [← he.1] at hf
        exact or_self_iff.mp hf
    · rw [map_zero]; exact h0
  · exact h0

end Disk
end OAI.NumberTheory.ShaFiniteness.Jets
