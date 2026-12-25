-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaAV.Metric.Sup
public import OAI.NumberTheory.ShaAV.PV.Basic

/-!
# Size, peaks, and chordal distance

The chordal function uses the sup norm, not the Euclidean norm. We won't
need it to be a metric in the archimedean case.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.RankCircuits.EC.World

variable (w : World) {ι : Type*}

/-- Sup norm of Plücker coordinates of a pair. -/
def wedge (x y : ι → ℂ) : ℝ :=
  w.sup (fun p : ι × ι => x p.1 * y p.2 - x p.2 * y p.1)

end OAI.NumberTheory.RankCircuits.EC.World

namespace SAV.PV

variable (X : PV)

/-- Maximum norm of normalized coordinates. -/
def size (w : World) (x : X) : ℝ := w.sup (X.coord x)

/-- Maximum attained at coordinate `i`. -/
def Peak (w : World) (x : X) (i : X.ι) : Prop :=
  w.v (X.coord x i) = X.size w x

/-- Sup-norm chordal distance. -/
def chord (w : World) (x y : X) : ℝ :=
  w.wedge (X.coord x) (X.coord y) / (X.size w x * X.size w y)

lemma le_size (w : World) (x : X) (i : X.ι) : w.v (X.coord x i) ≤ X.size w x :=
  w.le_sup (X.coord x) i

lemma one_le_size (w : World) (x : X) : 1 ≤ X.size w x := by
  obtain ⟨i, hi, _⟩ := X.normalized x
  simpa [hi] using X.le_size w x i


lemma size_pos (w : World) (x : X) : 0 < X.size w x :=
  zero_lt_one.trans_le (X.one_le_size w x)

lemma exists_peak (w : World) (x : X) : ∃ i, X.Peak w x i :=
  have : Nonempty X.ι := ⟨X.lead x⟩
  w.exists_eq_sup (X.coord x)

lemma le_size' (w : World) (x : X) (i : X.ι) :
    w.v (X.coord x i) ≤ X.size w x ∧
    (w.v (X.coord x i) = X.size w x ↔ X.Peak w x i) :=
  ⟨X.le_size w x i, Iff.rfl⟩

variable {X} {w : World} {x : X} {i : X.ι}

lemma Peak.eq (h : X.Peak w x i) : w.v (X.coord x i) = X.size w x := h

lemma Peak.ne (h : X.Peak w x i) : X.coord x i ≠ 0 := by (set_option backward.isDefEq.respectTransparency false in
                                                          let q2 := X.coord x i
                                                          have q5 := @Mist.Abs.basic ℂ Complex.instField (World.v w) q2
                                                          have q10 := fun (q1 : ¬q2 ≠ 0) => have q4 := (fun (q3 : ¬q2 = 0) => q1 (Iff.mpr (Iff.refl (¬q2 = 0)) q3) :); have q6 := (Iff.mpr (And.right q5) (Classical.byContradiction q4) :);
                                                            have q7 := (Tropic.Step.of_zero Mist.kit (DFunLike.coe (World.v w) q2) true q6 :); have q8 := (@Iff.mp (Tropic.Good Mist.kit true true (DFunLike.coe (World.v w) q2))
                                                            (Tropic.Good Mist.kit true true (size X w x)) (Mist.Rule.eq_sign _ _ true (eq h)) q7 :); have q9 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) (size X w x) true (@Iff.mp _ _
                                                            (@Tropic.Op.leSub _ _ _) (@one_le_size X w x)) q8 :); (Tropic.Step.pos_one _ q9 :)
                                                          exact Classical.byContradiction q10)

end SAV.PV
