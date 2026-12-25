-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Paths

/-!
# Geometry of opposite-half splicing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

open scoped Classical

namespace Splice

variable {c : Scale} {s : Stage c}

def dir (b : Bool) : ℝ := if b then 1 else -1

/-- Absolute owner coordinate on this axis -/
def X (l : Line s) : ℕ :=
  (2 * (l.1 l.2).2.val + 1) * s.layout.M

/-- Center placement -/
def center (a : s.Pos) : Point c.k :=
  WithLp.toLp _ (fun i => dir (a i).1 * X (s := s) (a, i))

/-- Edge incidences where contact bits live on our oriented line -/
def edge (l : Line s) (j : Fin (s.Q + 1)) : Point c.k :=
  WithLp.toLp _ (fun i => if i = l.2 then
    dir (other l).1 * (2 * j.val * (s.layout.M : ℝ)) else center l.1 i)

/-- A path segment visits this precise point relative to a catalyst cell -/
lemma edge_contact (a : s.Pos) (t : Tip c.k) (q : Fin s.Q) :
    edge (s := s) (across a t.2 q, t.2) (edgeIndex a t) =
      s.layout.contact t + center a := by
  ext i
  rcases t with ⟨b, k⟩
  by_cases h : i = k
  · subst i
    simp [edge, edgeIndex, other, side, across_eq, Layout.contact, pole, center, X, dir]
    cases b <;> cases (a k).1 <;> simp <;> ring
  · simp [edge, h, Layout.contact, pole, center, X, across]

lemma edge_center (l : Line s) : dist (edge l 0) (center l.1) = X l := by
  rw [dist_comm, dist_eq_norm]
  have g : center l.1 - edge l 0 = EuclideanSpace.single l.2
      (dir (side l) * X l) := by
    ext i
    by_cases h : i = l.2
    · subst i
      simp [center, edge, side]
    · simp [edge, h]
  rw [g]
  cases side l <;> simp [dir]

/-- Half-width of grid -/
def radius (s : Stage c) := 2 * s.Q * s.layout.M

lemma X_le (l : Line s) : X l ≤ radius s :=
  Nat.mul_le_mul_right _ (by omega)

lemma center_le (a : s.Pos) (i : Fin c.k) :
    |center a i| ≤ radius s := by
  change |dir (a i).1 * X (s := s) (a, i)| ≤ _
  simpa [show |dir (a i).1| = 1 by cases (a i).1 <;> simp [dir], abs_mul]
    using (Nat.cast_le (α := ℝ)).mpr (X_le (s := s) (a, i))

def slack (s : Stage c) := s.src.G / c.r

/-- From terminal to grid point. Charge axial distance plus small slack; the squared
transverse distance is controlled by terminal radius times slack. -/
lemma reach (t : Tip c.k) (p : Point c.k) (x : ℕ) (hx : x ≤ radius s)
    (axis : p t.2 = dir t.1 * x)
    (off : ∀ i, i ≠ t.2 → |p i| ≤ radius s) :
    dist (s.terminal t) p ≤ s.L - (x : ℝ) + slack s := by
  have coord (i : Fin c.k) :
      dist (s.terminal t i) (p i) ^ 2 ≤
        (if i = t.2 then (s.L - (x : ℝ)) ^ 2 else 0) + (radius s : ℝ) ^ 2 := by
    split
    next eq =>
      subst i
      rw [axis]
      refine le_add_of_le_of_nonneg ?_ (sq_nonneg _)
      rcases t with ⟨b, _⟩
      cases b <;> simp [Real.dist_eq, Stage.terminal, pole, dir]
    next ne =>
      simpa [Stage.terminal, pole, ne] using
        pow_le_pow_left₀ (abs_nonneg _) (off i ne) 2
  have sq : dist (s.terminal t) p ^ 2 ≤
      (s.L - (x : ℝ)) ^ 2 + c.k * (radius s : ℝ) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    refine (Finset.sum_le_sum fun i _ => coord i).trans ?_
    simp [Finset.sum_add_distrib]
  have far : 2 * (x : ℝ) ≤ s.L := by norm_cast; (set_option backward.isDefEq.respectTransparency false in
                                                 let q3 := Oom.L (2 * x)
                                                 have q6 := fun (q2 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3 (Oom.dot (Int.ofNat 1) (Oom.L x) (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)))))
                                                   (q4 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (2 * x))) (@Oom.Order.restore _ _ _ _
                                                   (@Oom.Order.ins _ q3 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q2) q4
                                                 let q7 := Oom.V s.src.GBits
                                                 have q8 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                 let q9 := s.layout
                                                 have q10 := Oom.fuse_right _ _ _ _ _ _ q8 (Oom.V q9.bits) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q11 := Oom.fuse_right _ _ _ _ _ _ q10 (Oom.V c.R0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q12 := Oom.fuse_right _ _ _ _ _ _ q11 q7 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q13 := Oom.fuse_left _ _ _ _ _ _ q12 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q14 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.L x) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 q3 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q16 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.ofNat 0) (Int.ofNat 22) (Int.negSucc 21) rfl
                                                 have q17 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                 have q18 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V q9.bits) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q19 := Oom.fuse_cancel _ _ _ _ _ _ q18 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 q7 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q21 := Oom.fuse_left _ _ _ _ _ _ q20 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q22 := Oom.fuse_cancel _ _ _ _ _ _ q21 (Oom.L x) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q23 := Oom.fuse_both _ _ _ _ _ _ q22 Oom.dotU (Int.negSucc 21) (Int.ofNat 21) (Int.negSucc 0) rfl
                                                 let q25 := Oom.L (2 * s.Q * q9.M)
                                                 let q26 := Oom.L q9.M
                                                 let q27 := Oom.L (2 * s.Q)
                                                 have q30 := fun (q24 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q25 (Oom.dot (Int.ofNat 1) q26 (Oom.dot (Int.ofNat 1) q27 Oom.dotZ))))) (q28 : Oom.Miss false
                                                   (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q25 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q25 _ _ _
                                                   (@Oom.Order.step _ _ q27 q26 _ _ rfl) rfl) q24) q28
                                                 have q31 := Oom.fuse_left _ _ _ _ _ _ q12 q27 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q32 := Oom.fuse_left _ _ _ _ _ _ q31 q26 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                 have q33 := Oom.fuse_cancel _ _ _ _ _ _ q32 q25 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q34 := Oom.fuse_both _ _ _ _ _ _ q33 Oom.dotU (Int.ofNat 0) (Int.ofNat 21) (Int.negSucc 20) (@Eq.refl ℤ (Int.negSucc 20))
                                                 have q35 := Oom.fuse_left _ _ _ _ _ _ q17 (Oom.V q9.bits) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q36 := Oom.fuse_cancel _ _ _ _ _ _ q35 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q37 := Oom.fuse_left _ _ _ _ _ _ q36 q7 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q38 := Oom.fuse_left _ _ _ _ _ _ q37 q27 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                 have q39 := Oom.fuse_cancel _ _ _ _ _ _ q38 q26 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q40 := Oom.fuse_both _ _ _ _ _ _ q39 Oom.dotU (Int.negSucc 20) (Int.ofNat 0) (Int.negSucc 20) rfl
                                                 have q41 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (2 * s.Q))
                                                 let q42 := Oom.L s.Q
                                                 have q43 := Oom.fuse_right _ _ _ _ _ _ q10 q7 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q44 := Oom.fuse_left _ _ _ _ _ _ q43 q42 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                 have q45 := Oom.fuse_left _ _ _ _ _ _ q44 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                 have q46 := Oom.fuse_cancel _ _ _ _ _ _ q45 q27 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.ofNat 0) (Int.ofNat 21) (Int.negSucc 20) rfl
                                                 have q48 := Oom.fuse_left _ _ _ _ _ _ q35 q7 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q49 := Oom.fuse_left _ _ _ _ _ _ q48 q42 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                 have q50 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.negSucc 20) (Int.ofNat 1) (Int.negSucc 19) (@Eq.refl ℤ (Int.negSucc 19))
                                                 let q53 := Oom.L (q9.factor * radixExtra * s.src.G)
                                                 let q54 := Oom.L s.src.G
                                                 let q55 := Oom.L (q9.factor * radixExtra)
                                                 let q57 := Oom.dot (Int.negSucc 0) q53 Oom.dotZ
                                                 have q59 := fun (q52 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q53 (Oom.dot (Int.ofNat 1) q54 (Oom.dot (Int.ofNat 1) q55 Oom.dotZ))))) (q56 : Oom.Miss false
                                                   (Oom.dot (Int.negSucc 0) Oom.dotU q57)) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q53 _ _ _
                                                   (@Oom.Order.step _ _ q55 q54 _ _ rfl) rfl) q52) q56
                                                 have q60 := Oom.fuse_left _ _ _ _ _ _ q10 q55 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q61 := Oom.fuse_right _ _ _ _ _ _ q60 q7 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q62 := Oom.fuse_left _ _ _ _ _ _ q61 q54 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                 have q63 := Oom.fuse_cancel _ _ _ _ _ _ q62 q53 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q64 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 0) (Int.ofNat 20) (Int.negSucc 19) rfl
                                                 have q65 := Oom.fuse_left _ _ _ _ _ _ q35 q55 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q66 := Oom.fuse_cancel _ _ _ _ _ _ q65 q7 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q67 := Oom.fuse_cancel _ _ _ _ _ _ q66 q54 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q68 := Oom.fuse_both _ _ _ _ _ _ q67 Oom.dotU (Int.negSucc 19) (Int.ofNat 0) (Int.negSucc 19) (@Eq.refl ℤ (Int.negSucc 19))
                                                 let q70 := Oom.L q9.factor
                                                 let q72 := Oom.dot (Int.negSucc 0) q55 Oom.dotZ
                                                 let q73 := Oom.dot (Int.negSucc 0) Oom.dotU q72
                                                 have q74 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (q9.factor * radixExtra))
                                                 have q76 := fun (q69 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q55 (Oom.dot (Int.ofNat 1) (Oom.L radixExtra) (Oom.dot (Int.ofNat 1) q70 Oom.dotZ)))))
                                                   (q71 : Oom.Miss false q73) => And.left q74 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q55 _ _ _ (@Oom.Order.step _ _ q70 _ _ _ rfl) rfl) q69) q71
                                                 have q77 := Oom.fuse_left _ _ _ _ _ _ q10 q70 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q78 := Oom.fuse_left _ _ _ _ _ _ q77 (Oom.L radixExtra) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                 have q79 := Oom.fuse_cancel _ _ _ _ _ _ q78 q55 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q80 := Oom.fuse_both _ _ _ _ _ _ q79 Oom.dotU (Int.ofNat 0) (Int.ofNat 20) (Int.negSucc 19) (@Eq.refl ℤ (Int.negSucc 19))
                                                 have q81 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Layout.binary c q9))
                                                 have q82 := Oom.fuse_left _ _ _ _ _ _ q10 (Oom.L (2 ^ q9.bits) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q83 := Oom.fuse_cancel _ _ _ _ _ _ q82 q70 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q84 := Oom.fuse_both _ _ _ _ _ _ q83 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q85 := Oom.fuse_cancel _ _ _ _ _ _ q18 (Oom.L (2 ^ q9.bits) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q87 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ q9.bits :))
                                                 have q88 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ q9.bits)) (Oom.dot (Int.ofNat 1) (Oom.V q9.bits) Oom.dotZ)) :) q87
                                                 have q89 := Oom.fuse_pos _ _ _ _ _ _ q86 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q88
                                                 have q90 := Oom.fuse_neg _ _ _ _ _ _ q84 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q89
                                                 have q91 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q70 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ q9.bits)) Oom.dotZ))) :) _ q81 q90
                                                 have q92 := Oom.fuse_cancel _ _ _ _ _ _ q18 q70 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q93 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q94 := Oom.fuse_pos _ _ _ _ _ _ q93 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q91)
                                                 have q95 := Oom.eq_le radixExtra _ (@Eq.refl ℕ (2 ^ shield 20 :))
                                                 have q96 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ shield 20 :))
                                                 have q97 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (shield 20)) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (shield_eq 20)))
                                                 have q98 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V (shield 20)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q99 := Oom.fuse_both _ _ _ _ _ _ q98 Oom.dotU (Int.negSucc 19) (Int.ofNat 20) (Int.ofNat 0) rfl
                                                 have q100 := Oom.fuse_pos _ _ _ _ _ _ q99 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q97
                                                 have q101 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.V (shield 20)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q102 := Oom.fuse_cancel _ _ _ _ _ _ q101 (Oom.L (2 ^ shield 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q103 := Oom.fuse_both _ _ _ _ _ _ q102 Oom.dotU (Int.ofNat 0) (Int.ofNat 20) (Int.negSucc 19) (@Eq.refl ℤ (Int.negSucc 19))
                                                 have q104 := Oom.fuse_neg _ _ _ _ _ _ q103 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q100
                                                 have q105 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 20)) (Oom.dot (Int.ofNat 1) (Oom.V
                                                   (shield 20)) Oom.dotZ))) :) _ q96 q104
                                                 have q106 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.L (2 ^ shield 20) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q107 := Oom.fuse_both _ _ _ _ _ _ q106 Oom.dotU (Int.negSucc 19) (Int.ofNat 20) (Int.ofNat 0) rfl
                                                 have q108 := Oom.fuse_pos _ _ _ _ _ _ q107 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q105)
                                                 have q109 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.L (2 ^ shield 20) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q110 := Oom.fuse_cancel _ _ _ _ _ _ q109 (Oom.L radixExtra) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q111 := Oom.fuse_both _ _ _ _ _ _ q110 Oom.dotU (Int.ofNat 0) (Int.ofNat 20) (Int.negSucc 19) (@Eq.refl ℤ (Int.negSucc 19))
                                                 have q112 := Oom.fuse_neg _ _ _ _ _ _ q111 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q108
                                                 have q113 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L radixExtra) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 20)) Oom.dotZ))) :) _
                                                   (Oom.Laws.L_leRow _ _ q95) q112
                                                 have q114 := Oom.fuse_left _ _ _ _ _ _ q35 q70 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q115 := Oom.fuse_cancel _ _ _ _ _ _ q114 (Oom.L radixExtra) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q116 := Oom.fuse_both _ _ _ _ _ _ q115 Oom.dotU (Int.negSucc 19) (Int.ofNat 20) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q117 := Oom.fuse_pos _ _ _ _ _ _ q116 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q94 (Oom.FM.Forward.toHolds _ _ q113)
                                                 have q118 := Oom.fuse_neg _ _ _ _ _ _ q80 rfl rfl rfl false false q117
                                                 have q119 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 21)
                                                 have q120 := Oom.fuse_cancel _ _ _ _ _ _ q119 (Oom.V q9.bits) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q121 := Oom.fuse_both _ _ _ _ _ _ q120 Oom.dotU (Int.negSucc 20) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                 have q122 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor q9.bits)
                                                 have q123 := Oom.fuse_pos _ _ _ _ _ _ q121 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q122
                                                 have q124 := Oom.fuse_cancel _ _ _ _ _ _ q10 q55 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q125 := Oom.fuse_both _ _ _ _ _ _ q124 Oom.dotU (Int.negSucc 0) (Int.ofNat 20) (Int.negSucc 20) (@Eq.refl ℤ (Int.negSucc 20))
                                                 have q126 := Oom.fuse_neg _ _ _ _ _ _ q125 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q123
                                                 have q127 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q76 q118 q126)
                                                 have q128 := Oom.fuse_cancel _ _ _ _ _ _ q18 q55 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q129 := Oom.fuse_both _ _ _ _ _ _ q128 Oom.dotU (Int.negSucc 19) (Int.ofNat 20) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q130 := Oom.fuse_pos _ _ _ _ _ _ q129 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q127
                                                 have q131 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Level.G_pow c s.src))
                                                 have q132 := Oom.fuse_right _ _ _ _ _ _ q8 q7 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q133 := Oom.fuse_left _ _ _ _ _ _ q132 (Oom.L (2 ^ s.src.GBits) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q134 := Oom.fuse_cancel _ _ _ _ _ _ q133 q54 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q135 := Oom.fuse_both _ _ _ _ _ _ q134 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q136 := Oom.fuse_cancel _ _ _ _ _ _ q17 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q137 := Oom.fuse_cancel _ _ _ _ _ _ q136 (Oom.L (2 ^ s.src.GBits) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q138 := Oom.fuse_both _ _ _ _ _ _ q137 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q139 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ s.src.GBits :))
                                                 have q140 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ s.src.GBits)) (Oom.dot (Int.ofNat 1) q7 Oom.dotZ)) :) q139
                                                 have q141 := Oom.fuse_pos _ _ _ _ _ _ q138 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q140
                                                 have q142 := Oom.fuse_neg _ _ _ _ _ _ q135 rfl rfl rfl false false q141
                                                 have q143 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q54 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ s.src.GBits)) Oom.dotZ))) :) _ q131 q142
                                                 have q144 := Oom.fuse_pos _ _ _ _ _ _ q68 rfl rfl rfl true _ q130 (Oom.FM.Forward.toHolds _ _ q143)
                                                 have q145 := Oom.fuse_neg _ _ _ _ _ _ q64 rfl rfl rfl false false q144
                                                 have q146 := Oom.fuse_cancel _ _ _ _ _ _ q43 q53 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q147 := Oom.fuse_both _ _ _ _ _ _ q146 Oom.dotU (Int.negSucc 0) (Int.ofNat 20) (Int.negSucc 20) (@Eq.refl ℤ (Int.negSucc 20))
                                                 have q148 := Oom.fuse_cancel _ _ _ _ _ _ q35 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q149 := Oom.fuse_both _ _ _ _ _ _ q148 Oom.dotU (Int.negSucc 20) (Int.ofNat 0) (Int.negSucc 20) (@Eq.refl ℤ (Int.negSucc 20))
                                                 have q150 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor s.src.GBits)
                                                 have q151 := Oom.fuse_pos _ _ _ _ _ _ q149 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q123 q150
                                                 have q152 := Oom.fuse_neg _ _ _ _ _ _ q147 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q151
                                                 have q153 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q59 q145 q152)
                                                 have q154 := Oom.fuse_cancel _ _ _ _ _ _ q18 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q155 := Oom.fuse_cancel _ _ _ _ _ _ q154 q53 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q156 := Oom.fuse_both _ _ _ _ _ _ q155 Oom.dotU (Int.negSucc 19) (Int.ofNat 20) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q157 := Oom.fuse_pos _ _ _ _ _ _ q156 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q153
                                                 have q158 := Oom.fuse_left _ _ _ _ _ _ q43 q53 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q159 := Oom.fuse_cancel _ _ _ _ _ _ q158 q42 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q160 := Oom.fuse_both _ _ _ _ _ _ q159 Oom.dotU (Int.ofNat 0) (Int.ofNat 20) (Int.negSucc 19) (@Eq.refl ℤ (Int.negSucc 19))
                                                 have q161 := Oom.fuse_neg _ _ _ _ _ _ q160 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q157
                                                 have q162 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q42 (Oom.dot (Int.ofNat 1) q53 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _
                                                   (@Stage.Q_eq c s))) q161
                                                 have q163 := Oom.fuse_cancel _ _ _ _ _ _ q154 q42 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q164 := Oom.fuse_both _ _ _ _ _ _ q163 Oom.dotU (Int.negSucc 19) (Int.ofNat 20) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q165 := Oom.fuse_pos _ _ _ _ _ _ q164 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q162)
                                                 have q166 := Oom.fuse_pos _ _ _ _ _ _ q51 rfl rfl rfl true _ q165 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1 (@Eq.refl Bool true)))
                                                 have q167 := Oom.fuse_neg _ _ _ _ _ _ q47 rfl rfl rfl false false q166
                                                 have q168 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 22)
                                                 have q169 := Oom.fuse_cancel _ _ _ _ _ _ q168 (Oom.V q9.bits) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q170 := Oom.fuse_both _ _ _ _ _ _ q169 Oom.dotU (Int.negSucc 21) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                 have q171 := Oom.fuse_pos _ _ _ _ _ _ q170 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q122
                                                 have q172 := Oom.fuse_both _ _ _ _ _ _ q148 Oom.dotU (Int.negSucc 21) (Int.ofNat 0) (Int.negSucc 21) rfl
                                                 have q173 := Oom.fuse_pos _ _ _ _ _ _ q172 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q171 q150
                                                 have q174 := Oom.fuse_cancel _ _ _ _ _ _ q43 q27 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q175 := Oom.fuse_both _ _ _ _ _ _ q174 Oom.dotU (Int.negSucc 0) (Int.ofNat 21) (Int.negSucc 21) (@Eq.refl ℤ (Int.negSucc 21))
                                                 have q176 := Oom.fuse_neg _ _ _ _ _ _ q175 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q173
                                                 have q177 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q27 (Oom.dot (Int.ofNat 1) (Oom.L 2) (Oom.dot (Int.ofNat 1) q42 Oom.dotZ)))))
                                                   (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q27 Oom.dotZ))) _ (And.left q41) q167 q176
                                                 have q178 := Oom.fuse_cancel _ _ _ _ _ _ q154 q27 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q179 := Oom.fuse_both _ _ _ _ _ _ q178 Oom.dotU (Int.negSucc 20) (Int.ofNat 21) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q180 := Oom.fuse_pos _ _ _ _ _ _ q179 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q177)
                                                 have q181 := Oom.fuse_right _ _ _ _ _ _ q8 (Oom.V c.R0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q182 := Oom.fuse_left _ _ _ _ _ _ q181 (Oom.L c.r0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q183 := Oom.fuse_cancel _ _ _ _ _ _ q182 q26 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q184 := Oom.fuse_both _ _ _ _ _ _ q183 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q185 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.r0_eq c))
                                                 have q186 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q187 := Oom.fuse_cancel _ _ _ _ _ _ q186 (Oom.L (2 ^ c.R0) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q188 := Oom.fuse_both _ _ _ _ _ _ q187 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q189 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.R0 :))
                                                 have q190 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R0)) (Oom.dot (Int.ofNat 1) (Oom.V c.R0) Oom.dotZ)) :) q189
                                                 have q191 := Oom.fuse_pos _ _ _ _ _ _ q188 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q190
                                                 have q192 := Oom.fuse_left _ _ _ _ _ _ q181 (Oom.L (2 ^ c.R0) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q193 := Oom.fuse_cancel _ _ _ _ _ _ q192 (Oom.L c.r0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q194 := Oom.fuse_both _ _ _ _ _ _ q193 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q195 := Oom.fuse_neg _ _ _ _ _ _ q194 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q191
                                                 have q196 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.r0) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.R0)) Oom.dotZ))) :) _ q185 q195
                                                 have q197 := Oom.fuse_cancel _ _ _ _ _ _ q186 (Oom.L c.r0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q198 := Oom.fuse_both _ _ _ _ _ _ q197 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q199 := Oom.fuse_pos _ _ _ _ _ _ q198 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q196)
                                                 have q200 := Oom.fuse_neg _ _ _ _ _ _ q184 rfl rfl rfl false false q199
                                                 have q201 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q26 (Oom.dot (Int.ofNat 1) (Oom.L c.r0) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                   (@Layout.M_le c q9)) q200
                                                 have q202 := Oom.fuse_pos _ _ _ _ _ _ q40 rfl rfl rfl true _ q180 (Oom.FM.Forward.toHolds _ _ q201)
                                                 have q203 := Oom.fuse_neg _ _ _ _ _ _ q34 rfl rfl rfl false false q202
                                                 have q204 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000022)
                                                 have q205 := Oom.fuse_cancel _ _ _ _ _ _ q204 (Oom.V q9.bits) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q206 := Oom.fuse_both _ _ _ _ _ _ q205 Oom.dotU (Int.negSucc 1000000000000000000000000000000000021) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                 have q207 := Oom.fuse_pos _ _ _ _ _ _ q206 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q122
                                                 let q209 := Oom.V (shield 1000000000000000000 * c.M)
                                                 have q211 := fun (q208 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q209 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
                                                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q209 _ _ _ rfl) q208)
                                                 have q212 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                 have q213 := Oom.fuse_left _ _ _ _ _ _ q212 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                 have q214 := Oom.fuse_cancel _ _ _ _ _ _ q213 q209 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q215 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                                 have q216 := Oom.fuse_both _ _ _ _ _ _ q214 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q215
                                                 have q217 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q218 := Oom.fuse_both _ _ _ _ _ _ q217 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                 have q221 := fun (q219 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) =>
                                                   Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q219)
                                                 have q222 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                 have q223 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q222)
                                                 have q224 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q225 := Oom.fuse_both _ _ _ _ _ _ q224 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                 have q226 := Oom.fuse_pos _ _ _ _ _ _ q225 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q223
                                                 have q227 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q228 := Oom.fuse_cancel _ _ _ _ _ _ q227 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q229 := Oom.fuse_both _ _ _ _ _ _ q228 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                                 have q230 := Oom.fuse_neg _ _ _ _ _ _ q229 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q226
                                                 have q231 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q221 q230)
                                                 have q232 := Oom.fuse_pos _ _ _ _ _ _ q218 rfl rfl rfl true _ Oom.miss_zero q231
                                                 have q233 := Oom.fuse_neg _ _ _ _ _ _ q216 rfl rfl rfl false false q232
                                                 have q234 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q209 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                                   (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q233
                                                 have q235 := Oom.fuse_cancel _ _ _ _ _ _ q17 q209 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q236 := Oom.fuse_both _ _ _ _ _ _ q235 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                 have q237 := Oom.fuse_pos _ _ _ _ _ _ q236 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q234)
                                                 have q238 := Oom.fuse_left _ _ _ _ _ _ q8 q209 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q239 := Oom.fuse_cancel _ _ _ _ _ _ q238 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q240 := Oom.fuse_both _ _ _ _ _ _ q239 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q215
                                                 have q241 := Oom.fuse_neg _ _ _ _ _ _ q240 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q237
                                                 have q242 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q211 q241)
                                                 have q243 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.negSucc 21) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000000000000000000000021) rfl
                                                 have q244 := Oom.fuse_pos _ _ _ _ _ _ q243 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q207 q242
                                                 have q245 := Oom.fuse_left _ _ _ _ _ _ q35 (Oom.V c.R0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q246 := Oom.fuse_cancel _ _ _ _ _ _ q245 q7 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q247 := Oom.fuse_both _ _ _ _ _ _ q246 Oom.dotU (Int.negSucc 21) (Int.ofNat 0) (Int.negSucc 21) (@Eq.refl ℤ (Int.negSucc 21))
                                                 have q248 := Oom.fuse_pos _ _ _ _ _ _ q247 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q244 q150
                                                 have q249 := Oom.fuse_cancel _ _ _ _ _ _ q12 q25 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q250 := Oom.fuse_both _ _ _ _ _ _ q249 Oom.dotU (Int.negSucc 0) (Int.ofNat 21) (Int.negSucc 21) (@Eq.refl ℤ (Int.negSucc 21))
                                                 have q251 := Oom.fuse_neg _ _ _ _ _ _ q250 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q248
                                                 have q252 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q30 q203 q251)
                                                 have q253 := Oom.fuse_cancel _ _ _ _ _ _ q20 q25 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q254 := Oom.fuse_both _ _ _ _ _ _ q253 Oom.dotU (Int.negSucc 20) (Int.ofNat 21) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q255 := Oom.fuse_pos _ _ _ _ _ _ q254 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q252
                                                 have q256 := Oom.fuse_left _ _ _ _ _ _ q12 q25 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q257 := Oom.fuse_cancel _ _ _ _ _ _ q256 (Oom.L (radius s)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q258 := Oom.fuse_both _ _ _ _ _ _ q257 Oom.dotU (Int.ofNat 0) (Int.ofNat 21) (Int.negSucc 20) (@Eq.refl ℤ (Int.negSucc 20))
                                                 have q259 := Oom.fuse_neg _ _ _ _ _ _ q258 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q255
                                                 have q260 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (radius s)) (Oom.dot (Int.ofNat 1) q25 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                   (@Oom.eq_le _ _ rfl)) q259
                                                 have q261 := Oom.fuse_cancel _ _ _ _ _ _ q20 (Oom.L (radius s)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q262 := Oom.fuse_both _ _ _ _ _ _ q261 Oom.dotU (Int.negSucc 20) (Int.ofNat 21) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q263 := Oom.fuse_pos _ _ _ _ _ _ q262 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q260)
                                                 have q264 := Oom.fuse_left _ _ _ _ _ _ q12 (Oom.L (radius s)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q265 := Oom.fuse_cancel _ _ _ _ _ _ q264 (Oom.L x) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q266 := Oom.fuse_both _ _ _ _ _ _ q265 Oom.dotU (Int.ofNat 0) (Int.ofNat 21) (Int.negSucc 20) (@Eq.refl ℤ (Int.negSucc 20))
                                                 have q267 := Oom.fuse_neg _ _ _ _ _ _ q266 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q263
                                                 have q268 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L x) (Oom.dot (Int.ofNat 1) (Oom.L (radius s)) Oom.dotZ)))) _
                                                   (Oom.Laws.L_leRow _ _ hx) q267
                                                 have q269 := Oom.fuse_pos _ _ _ _ _ _ q23 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q17 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _
                                                   (@Eq.refl ℤ (Int.ofNat 0))) rfl rfl rfl _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1 rfl))) (Oom.FM.Forward.toHolds _ _ q268)
                                                 have q270 := Oom.fuse_neg _ _ _ _ _ _ q16 rfl rfl rfl false false q269
                                                 have q271 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000023)
                                                 have q272 := Oom.fuse_cancel _ _ _ _ _ _ q271 (Oom.V q9.bits) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q273 := Oom.fuse_both _ _ _ _ _ _ q272 Oom.dotU (Int.negSucc 1000000000000000000000000000000000022) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                 have q274 := Oom.fuse_pos _ _ _ _ _ _ q273 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q122
                                                 have q275 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.negSucc 22) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000000000000000000000022) rfl
                                                 have q276 := Oom.fuse_pos _ _ _ _ _ _ q275 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q274 q242
                                                 have q277 := Oom.fuse_both _ _ _ _ _ _ q246 Oom.dotU (Int.negSucc 22) (Int.ofNat 0) (Int.negSucc 22) rfl
                                                 have q278 := Oom.fuse_pos _ _ _ _ _ _ q277 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q276 q150
                                                 have q279 := Oom.fuse_cancel _ _ _ _ _ _ q12 q3 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q280 := Oom.fuse_both _ _ _ _ _ _ q279 Oom.dotU (Int.negSucc 0) (Int.ofNat 22) (Int.negSucc 22) (@Eq.refl ℤ (Int.negSucc 22))
                                                 have q281 := Oom.fuse_neg _ _ _ _ _ _ q280 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q278
                                                 have q282 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V q9.bits) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q283 := Oom.fuse_both _ _ _ _ _ _ q282 (Oom.V c.R0) (Int.ofNat 1) (Int.negSucc 9999999999999999999) (Int.negSucc 9999999999999999998) rfl
                                                 have q284 := Oom.fuse_cancel _ _ _ _ _ _ q283 q7 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q285 := Oom.fuse_cancel _ _ _ _ _ _ q284 q3 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q286 := Oom.fuse_both _ _ _ _ _ _ q285 Oom.dotU (Int.ofNat 22) (Int.negSucc 19) (Int.ofNat 2) rfl
                                                 have q287 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999999) (Int.ofNat 9999999999999999998999999999999999999999999999999999998)
                                                 have q288 := Oom.fuse_cancel _ _ _ _ _ _ q287 (Oom.V c.R0) (Int.negSucc 9999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q289 := @Eq.refl ℤ (Int.negSucc 9999999999999999998999999999999999999999999999999999997)
                                                 have q290 := Oom.fuse_both _ _ _ _ _ _ q288 Oom.dotU (Int.ofNat 2) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) q289
                                                 have q291 := Oom.fuse_pos _ _ _ _ _ _ q290 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q242
                                                 have q295 := Oom.fuse_right _ _ _ _ _ _ q8 (Oom.V q9.bits) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q296 := Oom.fuse_right _ _ _ _ _ _ q295 (Oom.V c.R0) (Int.negSucc 9999999999999999999) (Int.ofNat 10000000000000000000) rfl
                                                 have q297 := Oom.fuse_right _ _ _ _ _ _ q296 q7 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                 have q298 := Oom.fuse_left _ _ _ _ _ _ q297 (Oom.L (Stage.L s)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q299 := Oom.fuse_cancel _ _ _ _ _ _ q298 q3 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q300 := Oom.fuse_both _ _ _ _ _ _ q299 Oom.dotU (Int.ofNat 0) (Int.negSucc 19) (Int.ofNat 20) rfl
                                                 have q301 := Oom.fuse_cancel _ _ _ _ _ _ q282 (Oom.V c.R0) (Int.ofNat 10000000000000000000) (Int.negSucc 9999999999999999999) rfl
                                                 have q302 := Oom.fuse_cancel _ _ _ _ _ _ q301 q7 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q303 := Oom.fuse_cancel _ _ _ _ _ _ q302 (Oom.L (Stage.L s)) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q304 := Oom.fuse_both _ _ _ _ _ _ q303 Oom.dotU (Int.ofNat 20) (Int.negSucc 19) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 let q306 := Oom.L (c.r ^ 10 * s.Q)
                                                 have q307 := Oom.eq_le _ (Stage.L s) (@Eq.refl ℕ (c.r ^ 10 * s.Q :))
                                                 have q309 := fun (q305 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Stage.L s)) (Oom.dot (Int.negSucc 0) q306 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q307
                                                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q306 _ _ _ rfl) q305)
                                                 have q310 := Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ (c.r ^ 10 * s.Q :))
                                                 let q311 := Oom.L (c.r ^ 10)
                                                 have q312 := Oom.fuse_left _ _ _ _ _ _ q297 q42 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q313 := Oom.fuse_left _ _ _ _ _ _ q312 q311 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q314 := Oom.fuse_cancel _ _ _ _ _ _ q313 q306 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q315 := Oom.fuse_both _ _ _ _ _ _ q314 Oom.dotU (Int.ofNat 0) (Int.negSucc 19) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
                                                 have q316 := Oom.fuse_left _ _ _ _ _ _ q17 (Oom.V q9.bits) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q317 := Oom.fuse_cancel _ _ _ _ _ _ q316 (Oom.V c.R0) (Int.ofNat 10000000000000000000) (Int.negSucc 9999999999999999999) rfl
                                                 have q318 := Oom.fuse_left _ _ _ _ _ _ q317 q7 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                 have q319 := Oom.fuse_left _ _ _ _ _ _ q318 q42 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q320 := Oom.fuse_cancel _ _ _ _ _ _ q319 q311 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q321 := Oom.fuse_both _ _ _ _ _ _ q320 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) rfl
                                                 have q324 := fun (q322 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q42 q57))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _ (@Stage.Q_eq c s)))
                                                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q53 q42 _ q57 rfl) q322)
                                                 have q325 := Oom.fuse_right _ _ _ _ _ _ q295 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q326 := Oom.fuse_left _ _ _ _ _ _ q325 q53 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q327 := Oom.fuse_cancel _ _ _ _ _ _ q326 q42 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q328 := Oom.fuse_both _ _ _ _ _ _ q327 Oom.dotU (Int.ofNat 0) (Int.negSucc 19) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
                                                 have q333 := fun (q329 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q53 (Oom.dot (Int.negSucc 0) q54 q72)))) (q330 : Oom.Miss false q73) (q331 : Oom.Miss false
                                                   (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q54 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q53 _ _ _
                                                   (@Oom.Order.step _ _ q55 q54 _ q72 rfl) rfl) q329) q330 q331
                                                 have q334 := Oom.fuse_left _ _ _ _ _ _ q295 q55 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q335 := Oom.fuse_right _ _ _ _ _ _ q334 q7 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                 have q336 := Oom.fuse_left _ _ _ _ _ _ q335 q54 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q337 := Oom.fuse_cancel _ _ _ _ _ _ q336 q53 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q338 := Oom.fuse_both _ _ _ _ _ _ q337 Oom.dotU (Int.ofNat 0) (Int.negSucc 19) (Int.ofNat 20) rfl
                                                 have q339 := Oom.fuse_left _ _ _ _ _ _ q316 q55 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q340 := Oom.fuse_cancel _ _ _ _ _ _ q339 q7 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q341 := Oom.fuse_cancel _ _ _ _ _ _ q340 q54 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q342 := Oom.fuse_both _ _ _ _ _ _ q341 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
                                                 have q347 := fun (q343 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q55 (Oom.dot (Int.negSucc 0) (Oom.L radixExtra) (Oom.dot (Int.negSucc 0) q70 Oom.dotZ)))))
                                                   (q344 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q70 Oom.dotZ))) (q345 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                                   (Oom.L radixExtra) Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q55 _ _ _ (@Oom.Order.step _ _ q70 _ _ _ rfl) rfl) q343) q344 q345
                                                 have q348 := Oom.fuse_left _ _ _ _ _ _ q295 q70 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q349 := Oom.fuse_left _ _ _ _ _ _ q348 (Oom.L radixExtra) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q350 := Oom.fuse_cancel _ _ _ _ _ _ q349 q55 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q351 := Oom.fuse_both _ _ _ _ _ _ q350 Oom.dotU (Int.ofNat 0) (Int.negSucc 19) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
                                                 have q353 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Layout.binary c q9))
                                                 have q355 := fun (q352 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q70 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ q9.bits)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ q353
                                                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q70 _ _ rfl) q352)
                                                 have q356 := Oom.fuse_left _ _ _ _ _ _ q295 (Oom.L (2 ^ q9.bits) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q357 := Oom.fuse_cancel _ _ _ _ _ _ q356 q70 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q358 := Oom.fuse_both _ _ _ _ _ _ q357 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q359 := Oom.fuse_cancel _ _ _ _ _ _ q282 (Oom.L (2 ^ q9.bits) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q360 := Oom.fuse_both _ _ _ _ _ _ q359 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q361 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ q9.bits :))
                                                 let q362 := Oom.dot (Int.negSucc 0) (Oom.V q9.bits) Oom.dotZ
                                                 have q363 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ q9.bits)) q362) :) q361
                                                 have q364 := Oom.fuse_pos _ _ _ _ _ _ q360 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q363
                                                 have q365 := Oom.fuse_neg _ _ _ _ _ _ q358 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q364
                                                 have q366 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q355 q365)
                                                 have q367 := Oom.fuse_cancel _ _ _ _ _ _ q282 q70 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q368 := Oom.fuse_both _ _ _ _ _ _ q367 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q369 := Oom.fuse_pos _ _ _ _ _ _ q368 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q366
                                                 have q371 := Oom.eq_le _ radixExtra (@Eq.refl ℕ (2 ^ shield 20 :))
                                                 have q373 := fun (q370 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L radixExtra) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 20)) Oom.dotZ))) :)) =>
                                                   Oom.Laws.L_leRow _ _ q371 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q370)
                                                 have q374 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 20 :))
                                                 have q375 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 20)) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (shield_eq 20)))
                                                 have q376 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V (shield 20)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q377 := Oom.fuse_both _ _ _ _ _ _ q376 Oom.dotU (Int.ofNat 20) (Int.negSucc 19) (Int.ofNat 0) rfl
                                                 have q378 := Oom.fuse_pos _ _ _ _ _ _ q377 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q375
                                                 have q379 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.V (shield 20)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q380 := Oom.fuse_cancel _ _ _ _ _ _ q379 (Oom.L (2 ^ shield 20) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q381 := Oom.fuse_both _ _ _ _ _ _ q380 Oom.dotU (Int.ofNat 0) (Int.negSucc 19) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
                                                 have q382 := Oom.fuse_neg _ _ _ _ _ _ q381 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q378
                                                 have q383 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 20)) (Oom.dot (Int.negSucc 0) (Oom.V
                                                   (shield 20)) Oom.dotZ))) :) _ q374 q382
                                                 have q384 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.L (2 ^ shield 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q385 := Oom.fuse_both _ _ _ _ _ _ q384 Oom.dotU (Int.ofNat 20) (Int.negSucc 19) (Int.ofNat 0) rfl
                                                 have q386 := Oom.fuse_pos _ _ _ _ _ _ q385 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q383)
                                                 have q387 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.L (2 ^ shield 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q388 := Oom.fuse_cancel _ _ _ _ _ _ q387 (Oom.L radixExtra) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q389 := Oom.fuse_both _ _ _ _ _ _ q388 Oom.dotU (Int.ofNat 0) (Int.negSucc 19) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
                                                 have q390 := Oom.fuse_neg _ _ _ _ _ _ q389 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q386
                                                 have q391 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q373 q390)
                                                 have q392 := Oom.fuse_left _ _ _ _ _ _ q316 q70 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q393 := Oom.fuse_cancel _ _ _ _ _ _ q392 (Oom.L radixExtra) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q394 := Oom.fuse_both _ _ _ _ _ _ q393 Oom.dotU (Int.ofNat 20) (Int.negSucc 19) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q395 := Oom.fuse_pos _ _ _ _ _ _ q394 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q369 q391
                                                 have q396 := Oom.fuse_neg _ _ _ _ _ _ q351 rfl rfl rfl false false q395
                                                 have q397 := Oom.fuse_right _ _ _ _ _ _ q17 (Oom.V q9.bits) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q398 := Oom.fuse_cancel _ _ _ _ _ _ q397 q70 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q399 := Oom.fuse_both _ _ _ _ _ _ q398 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                 have q400 := Oom.fuse_both _ _ _ _ _ _ q18 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                 have q401 := Oom.fuse_pos _ _ _ _ _ _ q400 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q122
                                                 have q402 := Oom.fuse_pos _ _ _ _ _ _ q399 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q401 q366
                                                 let q403 := Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) q55 q362)
                                                 have q404 := Oom.FM.Forward.constImp (Oom.Miss false q403) _ q402
                                                 have q405 := Oom.fuse_cancel _ _ _ _ _ _ q119 (Oom.L radixExtra) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q406 := Oom.fuse_both _ _ _ _ _ _ q405 Oom.dotU (Int.negSucc 0) (Int.negSucc 19) (Int.negSucc 0) rfl
                                                 have q407 := Oom.fuse_pos _ _ _ _ _ _ q406 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q391
                                                 have q408 := Oom.FM.Forward.constImp (Oom.Miss false q403) _ q407
                                                 have q409 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q347 q396 q404 q408)
                                                 have q410 := Oom.fuse_cancel _ _ _ _ _ _ q282 q55 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q411 := Oom.fuse_both _ _ _ _ _ _ q410 Oom.dotU (Int.ofNat 20) (Int.negSucc 19) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q412 := Oom.fuse_pos _ _ _ _ _ _ q411 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q409
                                                 have q414 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Level.G_pow c s.src))
                                                 have q416 := fun (q413 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q54 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ s.src.GBits)) Oom.dotZ))) :)) =>
                                                   Oom.Laws.L_leRow _ _ q414 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q54 _ _ rfl) q413)
                                                 have q417 := Oom.fuse_right _ _ _ _ _ _ q8 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q418 := Oom.fuse_left _ _ _ _ _ _ q417 (Oom.L (2 ^ s.src.GBits) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q419 := Oom.fuse_cancel _ _ _ _ _ _ q418 q54 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q420 := Oom.fuse_both _ _ _ _ _ _ q419 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q421 := Oom.fuse_cancel _ _ _ _ _ _ q17 q7 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q422 := Oom.fuse_cancel _ _ _ _ _ _ q421 (Oom.L (2 ^ s.src.GBits) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q423 := Oom.fuse_both _ _ _ _ _ _ q422 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q424 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ s.src.GBits :))
                                                 have q425 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ s.src.GBits)) (Oom.dot (Int.negSucc 0) q7 Oom.dotZ)) :) q424
                                                 have q426 := Oom.fuse_pos _ _ _ _ _ _ q423 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q425
                                                 have q427 := Oom.fuse_neg _ _ _ _ _ _ q420 rfl rfl rfl false false q426
                                                 have q428 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q416 q427)
                                                 have q429 := Oom.fuse_pos _ _ _ _ _ _ q342 rfl rfl rfl true _ q412 q428
                                                 have q430 := Oom.fuse_neg _ _ _ _ _ _ q338 rfl rfl rfl false false q429
                                                 let q431 := Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) q53 (Oom.dot (Int.negSucc 0) q7 q362))
                                                 have q432 := Oom.fuse_cancel _ _ _ _ _ _ q397 q55 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q433 := Oom.fuse_both _ _ _ _ _ _ q432 Oom.dotU (Int.negSucc 0) (Int.negSucc 19) (Int.negSucc 20) rfl
                                                 have q434 := Oom.fuse_pos _ _ _ _ _ _ q121 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q122
                                                 have q435 := Oom.fuse_pos _ _ _ _ _ _ q433 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q434 q409
                                                 have q436 := Oom.FM.Forward.constImp (Oom.Miss false q431) _ q435
                                                 have q437 := Oom.fuse_right _ _ _ _ _ _ q17 q7 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q438 := Oom.fuse_cancel _ _ _ _ _ _ q437 q54 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q439 := Oom.fuse_both _ _ _ _ _ _ q438 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q440 := Oom.fuse_both _ _ _ _ _ _ q136 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                 have q441 := Oom.fuse_pos _ _ _ _ _ _ q440 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q150
                                                 have q442 := Oom.fuse_pos _ _ _ _ _ _ q439 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q441 q428
                                                 have q443 := Oom.FM.Forward.constImp (Oom.Miss false q431) _ q442
                                                 have q444 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q333 q430 q436 q443)
                                                 have q445 := Oom.fuse_cancel _ _ _ _ _ _ q282 q7 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q446 := Oom.fuse_cancel _ _ _ _ _ _ q445 q53 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q447 := Oom.fuse_both _ _ _ _ _ _ q446 Oom.dotU (Int.ofNat 20) (Int.negSucc 19) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q448 := Oom.fuse_pos _ _ _ _ _ _ q447 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q444
                                                 have q449 := Oom.fuse_neg _ _ _ _ _ _ q328 rfl rfl rfl false false q448
                                                 have q450 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q324 q449)
                                                 have q451 := Oom.fuse_cancel _ _ _ _ _ _ q445 q42 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q452 := Oom.fuse_both _ _ _ _ _ _ q451 Oom.dotU (Int.ofNat 20) (Int.negSucc 19) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q453 := Oom.fuse_pos _ _ _ _ _ _ q452 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q450
                                                 have q454 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.r ^ 10 :)) _ (@Eq.refl ℕ 10) (@Eq.refl Bool true)
                                                 have q455 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10)
                                                 have q456 := Oom.fuse_right _ _ _ _ _ _ q455 (Oom.V c.R0) (Int.negSucc 9999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                 have q457 := Oom.fuse_left _ _ _ _ _ _ q456 (Oom.L c.r) (Int.negSucc 9) (Int.negSucc 0) rfl
                                                 have q458 := Oom.fuse_cancel _ _ _ _ _ _ q457 q311 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q459 := Oom.fuse_both _ _ _ _ _ _ q458 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q462 := fun (q460 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.r) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _
                                                   (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.r_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q460)
                                                 have q463 := Oom.fuse_right _ _ _ _ _ _ q8 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                 have q464 := Oom.fuse_left _ _ _ _ _ _ q463 (Oom.L (2 ^ c.R) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q465 := Oom.fuse_cancel _ _ _ _ _ _ q464 (Oom.L c.r) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q466 := Oom.fuse_both _ _ _ _ _ _ q465 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q467 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.R :))
                                                 have q470 := fun (q468 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.R0)) Oom.dotZ)))) =>
                                                   Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q468)
                                                 have q471 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V c.R0) (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                 have q472 := Oom.fuse_cancel _ _ _ _ _ _ q471 (Oom.V (shield 1000000000000000000 * c.R0)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q473 := Oom.fuse_both _ _ _ _ _ _ q472 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q474 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.R0)) (Oom.dot (Int.negSucc 999999999999999999)
                                                   (Oom.V c.R0) Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                 have q475 := Oom.fuse_pos _ _ _ _ _ _ q473 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q474
                                                 have q476 := Oom.fuse_left _ _ _ _ _ _ q463 (Oom.V (shield 1000000000000000000 * c.R0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q477 := Oom.fuse_cancel _ _ _ _ _ _ q476 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q478 := Oom.fuse_both _ _ _ _ _ _ q477 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q479 := Oom.fuse_neg _ _ _ _ _ _ q478 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q475
                                                 have q480 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q470 q479)
                                                 have q481 := Oom.fuse_cancel _ _ _ _ _ _ q471 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q482 := Oom.fuse_both _ _ _ _ _ _ q481 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q483 := Oom.fuse_pos _ _ _ _ _ _ q482 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q480
                                                 have q484 := Oom.fuse_left _ _ _ _ _ _ q463 (Oom.V c.R) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q485 := Oom.fuse_cancel _ _ _ _ _ _ q484 (Oom.L (2 ^ c.R) :) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q486 := Oom.fuse_both _ _ _ _ _ _ q485 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q487 := Oom.fuse_neg _ _ _ _ _ _ q486 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q483
                                                 have q488 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.R)) (Oom.dot (Int.negSucc 0) (Oom.V c.R) Oom.dotZ))) :) _ q467 q487
                                                 have q489 := Oom.fuse_cancel _ _ _ _ _ _ q471 (Oom.L (2 ^ c.R) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q490 := Oom.fuse_both _ _ _ _ _ _ q489 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q491 := Oom.fuse_pos _ _ _ _ _ _ q490 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q488)
                                                 have q492 := Oom.fuse_neg _ _ _ _ _ _ q466 rfl rfl rfl false false q491
                                                 have q493 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q462 q492)
                                                 have q494 := Oom.fuse_cancel _ _ _ _ _ _ q471 (Oom.L c.r) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q495 := Oom.fuse_both _ _ _ _ _ _ q494 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q496 := Oom.fuse_pos _ _ _ _ _ _ q495 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q493
                                                 have q497 := Oom.fuse_neg _ _ _ _ _ _ q459 rfl rfl rfl false false q496
                                                 have q498 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q311 (Oom.dot (Int.negSucc 9) (Oom.L c.r) Oom.dotZ)))) _ q454 q497
                                                 have q499 := Oom.fuse_pos _ _ _ _ _ _ q321 rfl rfl rfl true _ q453 (Oom.FM.Forward.toHolds _ _ q498)
                                                 have q500 := Oom.fuse_neg _ _ _ _ _ _ q315 rfl rfl rfl false false q499
                                                 have q501 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000) (Int.ofNat 10000000000000000000000000000000000000000000000000000001)
                                                 have q502 := Oom.fuse_cancel _ _ _ _ _ _ q501 (Oom.V c.R0) (Int.negSucc 9999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q503 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000)
                                                 have q504 := Oom.fuse_both _ _ _ _ _ _ q502 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) q503
                                                 have q505 := Oom.fuse_pos _ _ _ _ _ _ q504 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q242
                                                 have q506 := Oom.fuse_right _ _ _ _ _ _ q17 (Oom.V c.R0) (Int.negSucc 9999999999999999999) (Int.negSucc 9999999999999999999) rfl
                                                 have q507 := Oom.fuse_cancel _ _ _ _ _ _ q506 q311 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q508 := Oom.fuse_both _ _ _ _ _ _ q507 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q509 := Oom.fuse_pos _ _ _ _ _ _ q508 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q505 (Oom.FM.Forward.toHolds _ _ q498)
                                                 let q510 := Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) q306 (Oom.dot (Int.negSucc 0) q7 (Oom.dot (Int.negSucc 9999999999999999999) (Oom.V c.R0) q362)))
                                                 have q511 := Oom.FM.Forward.constImp (Oom.Miss false q510) _ q509
                                                 have q512 := Oom.fuse_right _ _ _ _ _ _ q397 q7 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q513 := Oom.fuse_cancel _ _ _ _ _ _ q512 q42 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q514 := Oom.fuse_both _ _ _ _ _ _ q513 Oom.dotU (Int.negSucc 0) (Int.negSucc 19) (Int.negSucc 20) (@Eq.refl ℤ (Int.negSucc 20))
                                                 have q515 := Oom.fuse_pos _ _ _ _ _ _ q149 rfl rfl rfl false _ q434 q150
                                                 have q516 := Oom.fuse_pos _ _ _ _ _ _ q514 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q515 q450
                                                 have q517 := Oom.FM.Forward.constImp (Oom.Miss false q510) _ q516
                                                 have q518 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q306 (Oom.dot (Int.negSucc 0) q311 (Oom.dot (Int.negSucc 0) q42 Oom.dotZ)))))
                                                   (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q311 Oom.dotZ))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                   (Int.negSucc 0) q42 Oom.dotZ))) _ q310 q500 q511 q517
                                                 have q519 := Oom.fuse_cancel _ _ _ _ _ _ q302 q306 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q520 := Oom.fuse_both _ _ _ _ _ _ q519 Oom.dotU (Int.ofNat 20) (Int.negSucc 19) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q521 := Oom.fuse_pos _ _ _ _ _ _ q520 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q518)
                                                 have q522 := Oom.fuse_left _ _ _ _ _ _ q297 q306 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q523 := Oom.fuse_cancel _ _ _ _ _ _ q522 (Oom.L (Stage.L s)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q524 := Oom.fuse_both _ _ _ _ _ _ q523 Oom.dotU (Int.ofNat 0) (Int.negSucc 19) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
                                                 have q525 := Oom.fuse_neg _ _ _ _ _ _ q524 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q521
                                                 have q526 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q309 q525)
                                                 have q527 := Oom.fuse_pos _ _ _ _ _ _ q304 rfl rfl rfl true _ Oom.miss_zero q526
                                                 have q528 := Oom.fuse_neg _ _ _ _ _ _ q300 rfl rfl rfl true true q527
                                                 have q531 := fun (q1 : Nat.lt (Stage.L s) (2 * x)) => have q294 := (fun (q292 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3 (Oom.dot (Int.negSucc 0) (Oom.L
                                                   (Stage.L s)) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q3 _ _ rfl) q292) :); have q529 := (Oom.FM.Forward.toHolds _ _
                                                   (Oom.FM.Forward.lift1 _ _ q294 q528) :); have q530 := (Oom.fuse_pos _ _ _ _ _ _ q286 rfl rfl rfl false _ q291 q529 :); (Oom.FM.Forward.lift2 _ _ _ q6 q270 q281 q530 :)
                                                 exact Nat.le_of_not_gt q531)
  have budget : c.k * (radius s : ℝ) ^ 2 ≤ s.L * slack s := by norm_cast; (set_option backward.isDefEq.respectTransparency false in
                                                                           let q2 := radius s ^ 2
                                                                           let q4 := s.layout
                                                                           let q5 := q4.bits
                                                                           let q6 := Oom.V q5
                                                                           let q7 := Oom.dot (Int.ofNat 1) q6 Oom.dotZ
                                                                           let q8 := Oom.dot (Int.negSucc 8999999999999999997999999999999999998999999999999999977) Oom.dotU q7
                                                                           let q10 := Oom.dot (Int.negSucc 20) Oom.dotU (Oom.dot (Int.negSucc 140000000000000000000000000000000000010000000000000000000) q6 Oom.dotZ)
                                                                           let q11 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 139999999999999999999999999999999999998999999999999999999) q6 Oom.dotZ)
                                                                           have q14 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 140000000000000000000000000000000000010000000000000000001)
                                                                             (Int.ofNat 1259999999999999999719999999999999999949999999999999996908999999999999999987999999999999999778999999999999999999)
                                                                           have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 q6 (Int.negSucc 140000000000000000000000000000000000010000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q16 := @Eq.refl ℤ (Int.negSucc 1259999999999999999719999999999999999949999999999999996908999999999999999987999999999999999778999999999999999998)
                                                                           have q17 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.negSucc 20) (Int.negSucc 8999999999999999997999999999999999998999999999999999977) (Int.negSucc 0) q16
                                                                           have q19 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 139999999999999999999999999999999999999000000000000000000)
                                                                             (Int.ofNat 1259999999999999999719999999999999999850999999999999996922000000000000000001000000000000000022000000000000000001)
                                                                           have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 q6 (Int.negSucc 139999999999999999999999999999999999998999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q21 := @Eq.refl ℤ (Int.negSucc 1259999999999999999719999999999999999850999999999999996922000000000000000001000000000000000022000000000000000000)
                                                                           have q22 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.negSucc 0) (Int.negSucc 8999999999999999997999999999999999998999999999999999977) (Int.negSucc 0) q21
                                                                           have q24 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1259999999999999999580000000000000000089999999999999999970000000000000000000000000000000000001)
                                                                             (Int.ofNat 11339999999999999993700000000000000000389999999999999972250000000000000006129999999999999998059000000000000000437999999999999999998999999999999999999)
                                                                           have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 q6 (Int.negSucc 1259999999999999999580000000000000000089999999999999999970000000000000000000000000000000000000)
                                                                             (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q26 := @Eq.refl ℤ (Int.negSucc 11339999999999999993700000000000000000389999999999999972250000000000000006129999999999999998059000000000000000437999999999999999998999999999999999998)
                                                                           have q27 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.ofNat 3080000000000000000000000000000000000219999999999999999999999999999999999979)
                                                                             (Int.negSucc 8999999999999999997999999999999999998999999999999999977) (Int.negSucc 0) q26
                                                                           have q29 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 8999999999999999996999999999999999999)
                                                                             (Int.ofNat 80999999999999999954999999999999999987999999999999999807000000000000000045000000000000000022)
                                                                           have q30 := Oom.fuse_cancel _ _ _ _ _ _ q29 q6 (Int.negSucc 8999999999999999996999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q31 := @Eq.refl ℤ (Int.negSucc 80999999999999999954999999999999999987999999999999999807000000000000000045000000000000000021)
                                                                           have q32 := Oom.fuse_both _ _ _ _ _ _ q30 Oom.dotU (Int.ofNat 22000000000000000000) (Int.negSucc 8999999999999999997999999999999999998999999999999999977)
                                                                             (Int.negSucc 0) q31
                                                                           have q34 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 419999999999999999859999999999999999997000000000000000001000000000000000000000000000000000000)
                                                                             (Int.ofNat 3779999999999999997899999999999999999832999999999999990915000000000000002054333333333333333398333333333333333318666666666666666666666666666666666667)
                                                                           have q35 := Oom.fuse_cancel _ _ _ _ _ _ q34 q6 (Int.negSucc 419999999999999999859999999999999999997000000000000000000999999999999999999999999999999999999)
                                                                             (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q36 := @Eq.refl ℤ (Int.negSucc 3779999999999999997899999999999999999832999999999999990915000000000000002054333333333333333398333333333333333318666666666666666666666666666666666666)
                                                                           have q37 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 1026666666666666666666666666666666666659333333333333333333333333333333333333)
                                                                             (Int.negSucc 8999999999999999997999999999999999998999999999999999977) (Int.negSucc 0) q36
                                                                           have q41 := fun (q3 : Oom.Miss true q8 → False) (q9 : Oom.Miss false q10 → Oom.Miss false q11 → Oom.Miss true (Oom.dot
                                                                             (Int.ofNat 3080000000000000000000000000000000000219999999999999999999999999999999999979) Oom.dotU (Oom.dot
                                                                             (Int.negSucc 1259999999999999999580000000000000000089999999999999999970000000000000000000000000000000000000) q6 Oom.dotZ)) → Oom.Miss true (Oom.dot
                                                                             (Int.ofNat 22000000000000000000) Oom.dotU (Oom.dot (Int.negSucc 8999999999999999996999999999999999998) q6 Oom.dotZ)) → Oom.Miss true (Oom.dot
                                                                             (Int.ofNat 1026666666666666666666666666666666666659333333333333333333333333333333333333) Oom.dotU (Oom.dot
                                                                             (Int.negSucc 419999999999999999859999999999999999997000000000000000000999999999999999999999999999999999999) q6 Oom.dotZ)) → False) => have q39 := (fun
                                                                             (q13 : Oom.Holds true q8) => have q18 := (Oom.fuse_pos _ _ _ _ _ _ q17 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg true
                                                                             (Int.negSucc 0) rfl) q13 :); have q23 := (Oom.fuse_pos _ _ _ _ _ _ q22 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg true
                                                                             (Int.negSucc 0) rfl) q13 :); have q28 := (Oom.fuse_pos _ _ _ _ _ _ q27 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true
                                                                             (Int.negSucc 0) rfl) q13 :); have q33 := (Oom.fuse_pos _ _ _ _ _ _ q32 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true
                                                                             (Int.negSucc 0) rfl) q13 :); have q38 := (Oom.fuse_pos _ _ _ _ _ _ q37 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true
                                                                             (Int.negSucc 0) rfl) q13 :); (q9 q18 q23 q28 q33 q38 :) :); (Oom.pivot _ _ (fun (q12 : Oom.Miss true q8) => q3 q12) q39 :)
                                                                           let q43 := Oom.dot (Int.ofNat 0) Oom.dotU q7
                                                                           let q45 := Oom.dot (Int.negSucc 0) q6 Oom.dotZ
                                                                           have q49 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 140000000000000000000000000000000000010000000000000000000000000000000000000000000000000000021)
                                                                           have q50 := Oom.fuse_cancel _ _ _ _ _ _ q49 q6 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q51 := @Eq.refl ℤ (Int.negSucc 140000000000000000000000000000000000010000000000000000000000000000000000000000000000000000020)
                                                                           have q52 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.negSucc 140000000000000000000000000000000000010000000000000000000000000000000000000000000000000000020)
                                                                             (Int.ofNat 0) (Int.negSucc 0) q51
                                                                           have q56 := fun (q42 : Oom.Miss false q43 → False) (q44 : Oom.Miss false (Oom.dot
                                                                             (Int.negSucc 140000000000000000000000000000000000010000000000000000000000000000000000000000000000000000020) Oom.dotU q45) → Oom.Miss true q8 → False)
                                                                             (q46 : Oom.Miss true q8) => have q54 := (fun (q48 : Oom.Holds false q43) => have q53 := (Oom.fuse_pos _ _ _ _ _ _ q52 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                             (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q48 :); (q44 q53 q46 :) :); (Oom.pivot _ _ (fun (q47 : Oom.Miss false q43) => q42 q47) q54 :)
                                                                           let q58 := Oom.V c.M
                                                                           let q59 := Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) q58 Oom.dotZ)
                                                                           have q65 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 140000000000000000000000000000000000010000000000000000000000000000000000000) (Int.ofNat 1)
                                                                           have q66 := Oom.fuse_left _ _ _ _ _ _ q65 q6 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                           have q67 := Oom.fuse_cancel _ _ _ _ _ _ q66 q58 (Int.negSucc 140000000000000000000000000000000000009999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                                             (Int.ofNat 0))
                                                                           have q68 := Oom.fuse_both _ _ _ _ _ _ q67 Oom.dotU (Int.negSucc 20) (Int.negSucc 999999999999999999)
                                                                             (Int.negSucc 140000000000000000000000000000000000010000000000000000000000000000000000000000000000000000020) q51
                                                                           have q70 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 8999999999999999997999999999999999999) (Int.ofNat 1)
                                                                           have q71 := Oom.fuse_left _ _ _ _ _ _ q70 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q72 := Oom.fuse_cancel _ _ _ _ _ _ q71 q58 (Int.negSucc 8999999999999999997999999999999999998) (Int.ofNat 1) rfl
                                                                           have q73 := Oom.fuse_both _ _ _ _ _ _ q72 Oom.dotU (Int.ofNat 22) (Int.negSucc 999999999999999999)
                                                                             (Int.negSucc 8999999999999999997999999999999999998999999999999999977) rfl
                                                                           have q75 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 139999999999999999999999999999999999999000000000000000000000000000000000000)
                                                                             (Int.ofNat 139999999999999999999999999999999999999000000000000000000000000000000000000000000000000000001)
                                                                           have q76 := Oom.fuse_cancel _ _ _ _ _ _ q75 q58 (Int.negSucc 139999999999999999999999999999999999998999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                                             (Int.ofNat 0))
                                                                           have q77 := @Eq.refl ℤ (Int.negSucc 139999999999999999999999999999999999999000000000000000000000000000000000000000000000000000000)
                                                                           have q78 := Oom.fuse_both _ _ _ _ _ _ q76 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q77
                                                                           have q82 := fun (q57 : Oom.Miss false q59 → False) (q60 : Oom.Miss false (Oom.dot (Int.negSucc 20) Oom.dotU (Oom.dot
                                                                             (Int.negSucc 140000000000000000000000000000000000009999999999999999999999999999999999999) q58 q45)) → Oom.Miss true (Oom.dot (Int.ofNat 22) Oom.dotU (Oom.dot
                                                                             (Int.negSucc 8999999999999999997999999999999999998) q58 q7)) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                                             (Int.negSucc 139999999999999999999999999999999999998999999999999999999999999999999999999) q58 Oom.dotZ)) → False) (q61 : Oom.Miss false (Oom.dot
                                                                             (Int.negSucc 140000000000000000000000000000000000010000000000000000000000000000000000000000000000000000020) Oom.dotU q45)) (q62 : Oom.Miss true q8) =>
                                                                             have q80 := (fun (q64 : Oom.Holds false q59) => have q69 := (Oom.fuse_pos _ _ _ _ _ _ q68 rfl rfl rfl false _ q61 q64 :);
                                                                             have q74 := (Oom.fuse_pos _ _ _ _ _ _ q73 rfl rfl rfl true _ q62 q64 :); have q79 := (Oom.fuse_pos _ _ _ _ _ _ q78 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                             (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q64 :); (q60 q69 q74 q79 :) :);
                                                                             (Oom.pivot _ _ (fun (q63 : Oom.Miss false q59) => q57 q63) q80 :)
                                                                           have q85 := fun (q83 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q58 (Oom.dot (Int.negSucc 0) (Oom.V
                                                                             (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q58 _ _ rfl) q83)
                                                                           have q86 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                           have q87 := Oom.fuse_left _ _ _ _ _ _ q86 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q88 := Oom.fuse_cancel _ _ _ _ _ _ q87 q58 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q89 := Oom.fuse_both _ _ _ _ _ _ q88 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ
                                                                             (Int.ofNat 1000000000000000000))
                                                                           have q90 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                                           have q91 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ))
                                                                             (And.right q90)
                                                                           have q92 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                           have q93 := Oom.fuse_cancel _ _ _ _ _ _ q92 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q94 := Oom.fuse_both _ _ _ _ _ _ q93 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                                           have q95 := Oom.fuse_pos _ _ _ _ _ _ q94 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q91
                                                                           have q96 := Oom.fuse_neg _ _ _ _ _ _ q89 rfl rfl rfl false false q95
                                                                           let q98 := Oom.V c.R0
                                                                           let q99 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q98 (Oom.dot (Int.negSucc 999999999999999999) q58 Oom.dotZ))
                                                                           let q101 := Oom.dot (Int.ofNat 1) q58 q7
                                                                           let q102 := Oom.dot (Int.ofNat 22) Oom.dotU (Oom.dot (Int.negSucc 8999999999999999997) q98 q101)
                                                                           have q108 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 140000000000000000000000000000000000010000000000000000000) (Int.ofNat 1)
                                                                           have q109 := Oom.fuse_left _ _ _ _ _ _ q108 q6 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                           have q110 := @Eq.refl ℤ (Int.negSucc 140000000000000000000000000000000000009999999999999999999999999999999999999)
                                                                           have q111 := Oom.fuse_right _ _ _ _ _ _ q109 q58 (Int.negSucc 999999999999999999)
                                                                             (Int.negSucc 140000000000000000000000000000000000009999999999999999999999999999999999999) q110
                                                                           have q112 := Oom.fuse_cancel _ _ _ _ _ _ q111 q98 (Int.negSucc 140000000000000000000000000000000000009999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q113 := Oom.fuse_both _ _ _ _ _ _ q112 Oom.dotU (Int.negSucc 20) (Int.ofNat 0) (Int.negSucc 20) rfl
                                                                           have q115 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 8999999999999999998) (Int.ofNat 1)
                                                                           have q116 := Oom.fuse_left _ _ _ _ _ _ q115 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q117 := Oom.fuse_both _ _ _ _ _ _ q116 q58 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 8999999999999999997999999999999999998) rfl
                                                                           have q118 := Oom.fuse_cancel _ _ _ _ _ _ q117 q98 (Int.negSucc 8999999999999999997) (Int.ofNat 1) rfl
                                                                           have q119 := Oom.fuse_both _ _ _ _ _ _ q118 Oom.dotU (Int.ofNat 22) (Int.ofNat 0) (Int.ofNat 22) rfl
                                                                           have q121 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 139999999999999999999999999999999999999000000000000000000) (Int.ofNat 1)
                                                                           have q122 := @Eq.refl ℤ (Int.negSucc 139999999999999999999999999999999999998999999999999999999999999999999999999)
                                                                           have q123 := Oom.fuse_right _ _ _ _ _ _ q121 q58 (Int.negSucc 999999999999999999)
                                                                             (Int.negSucc 139999999999999999999999999999999999998999999999999999999999999999999999999) q122
                                                                           have q124 := Oom.fuse_cancel _ _ _ _ _ _ q123 q98 (Int.negSucc 139999999999999999999999999999999999998999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q125 := Oom.fuse_both _ _ _ _ _ _ q124 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                           have q129 := fun (q97 : Oom.Miss false q99 → False) (q100 : Oom.Miss false (Oom.dot (Int.negSucc 20) Oom.dotU (Oom.dot
                                                                             (Int.negSucc 140000000000000000000000000000000000009999999999999999999) q98 q45)) → Oom.Miss true q102 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                                             (Int.negSucc 139999999999999999999999999999999999998999999999999999999) q98 Oom.dotZ)) → False) (q103 : Oom.Miss false (Oom.dot (Int.negSucc 20) Oom.dotU (Oom.dot
                                                                             (Int.negSucc 140000000000000000000000000000000000009999999999999999999999999999999999999) q58 q45))) (q104 : Oom.Miss true (Oom.dot (Int.ofNat 22) Oom.dotU
                                                                             (Oom.dot (Int.negSucc 8999999999999999997999999999999999998) q58 q7))) (q105 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                                             (Int.negSucc 139999999999999999999999999999999999998999999999999999999999999999999999999) q58 Oom.dotZ))) => have q127 := (fun (q107 : Oom.Holds false q99) =>
                                                                             have q114 := (Oom.fuse_pos _ _ _ _ _ _ q113 rfl rfl rfl false _ q103 q107 :); have q120 := (Oom.fuse_pos _ _ _ _ _ _ q119 rfl rfl rfl true _ q104 q107 :);
                                                                             have q126 := (Oom.fuse_pos _ _ _ _ _ _ q125 rfl rfl rfl false _ q105 q107 :); (q100 q114 q120 q126 :) :);
                                                                             (Oom.pivot _ _ (fun (q106 : Oom.Miss false q99) => q97 q106) q127 :)
                                                                           have q132 := fun (q130 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q98 (Oom.dot (Int.negSucc 0) (Oom.V
                                                                             (shield 1000000000000000000 * c.M)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q98 _ _ rfl) q130)
                                                                           have q133 := Oom.fuse_right _ _ _ _ _ _ q86 q58 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                                           have q134 := Oom.fuse_left _ _ _ _ _ _ q133 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q135 := Oom.fuse_cancel _ _ _ _ _ _ q134 q98 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q136 := Oom.fuse_both _ _ _ _ _ _ q135 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q137 := Oom.fuse_cancel _ _ _ _ _ _ q92 q58 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                                           have q138 := Oom.fuse_cancel _ _ _ _ _ _ q137 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q139 := Oom.fuse_both _ _ _ _ _ _ q138 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q140 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.M)) (Oom.dot
                                                                             (Int.negSucc 999999999999999999) q58 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                                           have q141 := Oom.fuse_pos _ _ _ _ _ _ q139 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q140
                                                                           have q142 := Oom.fuse_neg _ _ _ _ _ _ q136 rfl rfl rfl false false q141
                                                                           let q144 := Oom.V s.src.GBits
                                                                           let q145 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q144 (Oom.dot
                                                                             (Int.negSucc 139999999999999999999999999999999999999999999999999999999) q98 Oom.dotZ))
                                                                           let q147 := Oom.dot (Int.negSucc 20) Oom.dotU (Oom.dot (Int.negSucc 0) q144 (Oom.dot (Int.negSucc 9999999999999999999) q98 q45))
                                                                           have q153 := Oom.fuse_left _ _ _ _ _ _ q92 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q154 := Oom.fuse_both _ _ _ _ _ _ q153 q98 (Int.negSucc 9999999999999999999) (Int.negSucc 139999999999999999999999999999999999999999999999999999999)
                                                                             (Int.negSucc 140000000000000000000000000000000000009999999999999999999) rfl
                                                                           have q155 := Oom.fuse_cancel _ _ _ _ _ _ q154 q144 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q156 := Oom.fuse_both _ _ _ _ _ _ q155 Oom.dotU (Int.negSucc 20) (Int.ofNat 0) (Int.negSucc 20) (@Eq.refl ℤ (Int.negSucc 20))
                                                                           have q158 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 139999999999999999999999999999999999999) (Int.ofNat 140000000000000000000000000000000000000)
                                                                           have q159 := Oom.fuse_right _ _ _ _ _ _ q158 q98 (Int.negSucc 139999999999999999999999999999999999999999999999999999999)
                                                                             (Int.negSucc 139999999999999999999999999999999999998999999999999999999) rfl
                                                                           have q160 := Oom.fuse_cancel _ _ _ _ _ _ q159 q144 (Int.negSucc 139999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q161 := @Eq.refl ℤ (Int.negSucc 139999999999999999999999999999999999999)
                                                                           have q162 := Oom.fuse_both _ _ _ _ _ _ q160 Oom.dotU (Int.negSucc 139999999999999999999999999999999999999) (Int.ofNat 0) (Int.negSucc 0) q161
                                                                           have q166 := fun (q143 : Oom.Miss false q145 → False) (q146 : Oom.Miss false q147 → Oom.Miss true q102 → Oom.Miss false (Oom.dot
                                                                             (Int.negSucc 139999999999999999999999999999999999999) Oom.dotU (Oom.dot (Int.negSucc 139999999999999999999999999999999999998) q144 Oom.dotZ)) → False)
                                                                             (q148 : Oom.Miss false (Oom.dot (Int.negSucc 20) Oom.dotU (Oom.dot (Int.negSucc 140000000000000000000000000000000000009999999999999999999) q98 q45)))
                                                                             (q149 : Oom.Miss true q102) (q150 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                                             (Int.negSucc 139999999999999999999999999999999999998999999999999999999) q98 Oom.dotZ))) => have q164 := (fun (q152 : Oom.Holds false q145) =>
                                                                             have q157 := (Oom.fuse_pos _ _ _ _ _ _ q156 rfl rfl rfl false _ q148 q152 :); have q163 := (Oom.fuse_pos _ _ _ _ _ _ q162 rfl rfl rfl false _ q150 q152 :);
                                                                             (q146 q157 q149 q163 :) :); (Oom.pivot _ _ (fun (q151 : Oom.Miss false q145) => q143 q151) q164 :)
                                                                           let q168 := Oom.V c.R
                                                                           let q169 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q168 (Oom.dot (Int.negSucc 999999999999999999) q98 Oom.dotZ))
                                                                           let q171 := Oom.dot (Int.ofNat 1) q144 Oom.dotZ
                                                                           have q175 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 140000000000000000000000000000000000000) (Int.ofNat 1)
                                                                           have q176 := Oom.fuse_right _ _ _ _ _ _ q175 q98 (Int.negSucc 999999999999999999) (Int.negSucc 139999999999999999999999999999999999999999999999999999999) rfl
                                                                           have q177 := Oom.fuse_left _ _ _ _ _ _ q176 q144 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                           have q178 := Oom.fuse_cancel _ _ _ _ _ _ q177 q168 (Int.negSucc 139999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q179 := Oom.fuse_both _ _ _ _ _ _ q178 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           have q183 := fun (q167 : Oom.Miss false q169 → False) (q170 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                                             (Int.negSucc 139999999999999999999999999999999999999) q168 q171)) → False) (q172 : Oom.Miss false q145) => have q181 := (fun (q174 : Oom.Holds false q169) =>
                                                                             have q180 := (Oom.fuse_pos _ _ _ _ _ _ q179 rfl rfl rfl false _ q172 q174 :); (q170 q180 :) :);
                                                                             (Oom.pivot _ _ (fun (q173 : Oom.Miss false q169) => q167 q173) q181 :)
                                                                           have q186 := fun (q184 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q168 (Oom.dot (Int.negSucc 0) (Oom.V
                                                                             (shield 1000000000000000000 * c.R0)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q168 _ _ rfl) q184)
                                                                           have q187 := Oom.fuse_right _ _ _ _ _ _ q86 q98 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                                           have q188 := Oom.fuse_left _ _ _ _ _ _ q187 (Oom.V (shield 1000000000000000000 * c.R0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q189 := Oom.fuse_cancel _ _ _ _ _ _ q188 q168 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q190 := Oom.fuse_both _ _ _ _ _ _ q189 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q191 := Oom.fuse_cancel _ _ _ _ _ _ q92 q98 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                                           have q192 := Oom.fuse_cancel _ _ _ _ _ _ q191 (Oom.V (shield 1000000000000000000 * c.R0)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q193 := Oom.fuse_both _ _ _ _ _ _ q192 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q194 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.R0)) (Oom.dot
                                                                             (Int.negSucc 999999999999999999) q98 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                                           have q195 := Oom.fuse_pos _ _ _ _ _ _ q193 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q194
                                                                           have q196 := Oom.fuse_neg _ _ _ _ _ _ q190 rfl rfl rfl false false q195
                                                                           let q198 := Oom.V c.S
                                                                           let q199 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q198 (Oom.dot (Int.negSucc 999999999999999999999999999999999999) q168 Oom.dotZ))
                                                                           have q204 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 140) (Int.ofNat 1)
                                                                           have q205 := Oom.fuse_left _ _ _ _ _ _ q204 q144 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q206 := Oom.fuse_right _ _ _ _ _ _ q205 q168 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 139999999999999999999999999999999999999) rfl
                                                                           have q207 := Oom.fuse_cancel _ _ _ _ _ _ q206 q198 (Int.negSucc 139) (Int.ofNat 1) rfl
                                                                           have q208 := Oom.fuse_both _ _ _ _ _ _ q207 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           have q212 := fun (q197 : Oom.Miss false q199 → False) (q200 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 139) q198 q171)) → False)
                                                                             (q201 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 139999999999999999999999999999999999999) q168 q171))) => have q210 := (fun
                                                                             (q203 : Oom.Holds false q199) => have q209 := (Oom.fuse_pos _ _ _ _ _ _ q208 rfl rfl rfl false _ q201 q203 :); (q200 q209 :) :);
                                                                             (Oom.pivot _ _ (fun (q202 : Oom.Miss false q199) => q197 q202) q210 :)
                                                                           let q214 := Oom.V (shield 1000000000000000000 * c.dS)
                                                                           have q216 := fun (q213 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q198 (Oom.dot (Int.negSucc 0) q214 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                             (Scale.S_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q214 q198 _ _ rfl) q213)
                                                                           have q217 := Oom.fuse_right _ _ _ _ _ _ q86 q168 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                                                           have q218 := Oom.fuse_left _ _ _ _ _ _ q217 q214 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q219 := Oom.fuse_cancel _ _ _ _ _ _ q218 q198 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q220 := Oom.fuse_both _ _ _ _ _ _ q219 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q221 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                                           have q222 := Oom.fuse_right _ _ _ _ _ _ q221 q168 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                                           have q223 := Oom.fuse_left _ _ _ _ _ _ q222 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                           have q224 := Oom.fuse_cancel _ _ _ _ _ _ q223 q214 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q225 := Oom.fuse_both _ _ _ _ _ _ q224 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           have q228 := fun (q226 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) (Oom.V
                                                                             (shield 1000000000000000000 * c.R)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q226)
                                                                           have q229 := Oom.fuse_right _ _ _ _ _ _ q86 q168 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                                           have q230 := Oom.fuse_left _ _ _ _ _ _ q229 (Oom.V (shield 1000000000000000000 * c.R)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q231 := Oom.fuse_cancel _ _ _ _ _ _ q230 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q232 := Oom.fuse_both _ _ _ _ _ _ q231 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q233 := Oom.fuse_cancel _ _ _ _ _ _ q92 q168 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                                           have q234 := Oom.fuse_cancel _ _ _ _ _ _ q233 (Oom.V (shield 1000000000000000000 * c.R)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q235 := Oom.fuse_both _ _ _ _ _ _ q234 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q236 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.R)) (Oom.dot
                                                                             (Int.negSucc 999999999999999999) q168 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                                           have q237 := Oom.fuse_pos _ _ _ _ _ _ q235 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q236
                                                                           have q238 := Oom.fuse_neg _ _ _ _ _ _ q232 rfl rfl rfl false false q237
                                                                           have q239 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q228 q238)
                                                                           have q240 := Oom.fuse_cancel _ _ _ _ _ _ q233 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q241 := Oom.fuse_both _ _ _ _ _ _ q240 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q242 := Oom.fuse_pos _ _ _ _ _ _ q241 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q239
                                                                           have q243 := Oom.fuse_neg _ _ _ _ _ _ q225 rfl rfl rfl false false q242
                                                                           have q244 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q214 (Oom.dot (Int.negSucc 999999999999999999)
                                                                             (Oom.V c.dS) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q243
                                                                           have q245 := Oom.fuse_cancel _ _ _ _ _ _ q92 q168 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                                           have q246 := Oom.fuse_cancel _ _ _ _ _ _ q245 q214 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q247 := Oom.fuse_both _ _ _ _ _ _ q246 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q248 := Oom.fuse_pos _ _ _ _ _ _ q247 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q244)
                                                                           have q249 := Oom.fuse_neg _ _ _ _ _ _ q220 rfl rfl rfl false false q248
                                                                           let q251 := Oom.L (c.s ^ shield 140)
                                                                           let q252 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q251 (Oom.dot (Int.negSucc 139) q198 Oom.dotZ))
                                                                           have q257 := Oom.fuse_left _ _ _ _ _ _ q92 q144 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q258 := Oom.fuse_right _ _ _ _ _ _ q257 q198 (Int.negSucc 139) (Int.negSucc 139) rfl
                                                                           have q259 := Oom.fuse_cancel _ _ _ _ _ _ q258 q251 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q260 := Oom.fuse_both _ _ _ _ _ _ q259 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q264 := fun (q250 : Oom.Miss false q252 → False) (q253 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q251 q171)) → False)
                                                                             (q254 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 139) q198 q171))) => have q262 := (fun (q256 : Oom.Holds false q252) =>
                                                                             have q261 := (Oom.fuse_pos _ _ _ _ _ _ q260 rfl rfl rfl false _ q254 q256 :); (q253 q261 :) :);
                                                                             (Oom.pivot _ _ (fun (q255 : Oom.Miss false q252) => q250 q255) q262 :)
                                                                           have q265 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ shield 140 :)) _ (shield_eq 140) (@Eq.refl Bool true)
                                                                           have q266 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 140)
                                                                           have q267 := Oom.fuse_right _ _ _ _ _ _ q266 q198 (Int.negSucc 139) (Int.ofNat 1) rfl
                                                                           have q268 := Oom.fuse_left _ _ _ _ _ _ q267 (Oom.L c.s) (Int.negSucc 139) (Int.negSucc 0) rfl
                                                                           have q269 := Oom.fuse_cancel _ _ _ _ _ _ q268 q251 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q270 := Oom.fuse_both _ _ _ _ _ _ q269 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           have q273 := fun (q271 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.s) (Oom.dot (Int.negSucc 0) (Oom.L
                                                                             (2 ^ c.S)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.s_eq c))) (@Oom.Order.restore _ _ _ _
                                                                             (@Oom.Order.step _ _ _ _ _ _ rfl) q271)
                                                                           have q274 := Oom.fuse_right _ _ _ _ _ _ q86 q198 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q275 := Oom.fuse_left _ _ _ _ _ _ q274 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q276 := Oom.fuse_cancel _ _ _ _ _ _ q275 (Oom.L c.s) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q277 := Oom.fuse_both _ _ _ _ _ _ q276 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q278 := Oom.fuse_cancel _ _ _ _ _ _ q92 q198 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q279 := Oom.fuse_cancel _ _ _ _ _ _ q278 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q280 := Oom.fuse_both _ _ _ _ _ _ q279 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           have q281 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S :))
                                                                           have q282 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.S)) (Oom.dot (Int.negSucc 0) q198 Oom.dotZ)) :) q281
                                                                           have q283 := Oom.fuse_pos _ _ _ _ _ _ q280 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q282
                                                                           have q284 := Oom.fuse_neg _ _ _ _ _ _ q277 rfl rfl rfl false false q283
                                                                           have q285 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q273 q284)
                                                                           have q286 := Oom.fuse_cancel _ _ _ _ _ _ q278 (Oom.L c.s) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q287 := Oom.fuse_both _ _ _ _ _ _ q286 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           have q288 := Oom.fuse_pos _ _ _ _ _ _ q287 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q285
                                                                           have q289 := Oom.fuse_neg _ _ _ _ _ _ q270 rfl rfl rfl false false q288
                                                                           have q290 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q251 (Oom.dot (Int.negSucc 139)
                                                                             (Oom.L c.s) Oom.dotZ)))) _ q265 q289
                                                                           let q292 := Oom.L s.src.G
                                                                           let q293 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q292 (Oom.dot (Int.negSucc 0) q251 Oom.dotZ))
                                                                           have q298 := Oom.fuse_right _ _ _ _ _ _ q257 q251 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q299 := Oom.fuse_cancel _ _ _ _ _ _ q298 q292 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q300 := Oom.fuse_both _ _ _ _ _ _ q299 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q304 := fun (q291 : Oom.Miss false q293 → False) (q294 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q292 q171)) → False)
                                                                             (q295 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q251 q171))) => have q302 := (fun (q297 : Oom.Holds false q293) =>
                                                                             have q301 := (Oom.fuse_pos _ _ _ _ _ _ q300 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q295 q297 :); (q294 q301 :) :);
                                                                             (Oom.pivot _ _ (fun (q296 : Oom.Miss false q293) => q291 q296) q302 :)
                                                                           have q307 := fun (q305 : Oom.Miss false q293) => Oom.Laws.L_leRow _ _ (@Level.G_low c s.src) (@Oom.Order.restore _ _ _ _
                                                                             (@Oom.Order.step _ _ q251 q292 _ _ rfl) q305)
                                                                           have q308 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Level.G_pow c s.src))
                                                                           have q309 := Oom.fuse_right _ _ _ _ _ _ q86 q144 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q310 := Oom.fuse_left _ _ _ _ _ _ q309 (Oom.L (2 ^ s.src.GBits) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q311 := Oom.fuse_cancel _ _ _ _ _ _ q310 q292 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q312 := Oom.fuse_both _ _ _ _ _ _ q311 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q313 := Oom.fuse_cancel _ _ _ _ _ _ q92 q144 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q314 := Oom.fuse_cancel _ _ _ _ _ _ q313 (Oom.L (2 ^ s.src.GBits) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q315 := Oom.fuse_both _ _ _ _ _ _ q314 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q316 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ s.src.GBits :))
                                                                           have q317 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ s.src.GBits)) q171) :) q316
                                                                           have q318 := Oom.fuse_pos _ _ _ _ _ _ q315 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q317
                                                                           have q319 := Oom.fuse_neg _ _ _ _ _ _ q312 rfl rfl rfl false false q318
                                                                           have q320 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q292 (Oom.dot (Int.ofNat 1) (Oom.L
                                                                             (2 ^ s.src.GBits)) Oom.dotZ))) :) _ q308 q319
                                                                           have q321 := Oom.combine _ _ _ q264 q290 (Oom.combine _ _ _ q304 q307 q320)
                                                                           have q322 := Oom.combine _ _ _ q212 (Oom.FM.Forward.lift1 _ _ q216 q249) q321
                                                                           have q323 := Oom.combine _ _ _ q183 (Oom.FM.Forward.lift1 _ _ q186 q196) q322
                                                                           let q325 := Oom.dot (Int.ofNat 1) q168 (Oom.dot (Int.negSucc 0) q144 Oom.dotZ)
                                                                           let q326 := Oom.dot (Int.negSucc 0) Oom.dotU q325
                                                                           have q334 := Oom.fuse_both _ _ _ _ _ _ q175 q144 (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 139999999999999999999999999999999999998) rfl
                                                                           have q335 := Oom.fuse_cancel _ _ _ _ _ _ q334 q168 (Int.negSucc 139999999999999999999999999999999999999) (Int.ofNat 1) rfl
                                                                           have q336 := Oom.fuse_both _ _ _ _ _ _ q335 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 139999999999999999999999999999999999999) q161
                                                                           have q339 := fun (q324 : Oom.Miss false q147 → Oom.Miss false q326 → Oom.Miss true q102 → False) (q327 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                                             (Int.negSucc 139999999999999999999999999999999999999) q168 q171)) → False) (q328 : Oom.Miss false q147) (q329 : Oom.Miss true q102) (q330 : Oom.Miss false (Oom.dot
                                                                             (Int.negSucc 139999999999999999999999999999999999999) Oom.dotU (Oom.dot (Int.negSucc 139999999999999999999999999999999999998) q144 Oom.dotZ))) => have q332 := (fun
                                                                             (q331 : Oom.Miss false q326) => q324 q328 q331 q329 :); have q338 := (fun (q333 : Oom.Holds false q326) => have q337 := (Oom.fuse_pos _ _ _ _ _ _ q336
                                                                             (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q330 q333 :); (q327 q337 :) :); (Oom.pivot _ _ q332 q338 :)
                                                                           let q342 := Oom.dot (Int.negSucc 0) q144 q45
                                                                           let q343 := Oom.dot (Int.negSucc 9) q168 q342
                                                                           have q349 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10) (Int.ofNat 1)
                                                                           have q350 := Oom.fuse_left _ _ _ _ _ _ q349 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q351 := Oom.fuse_right _ _ _ _ _ _ q350 q98 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999) rfl
                                                                           have q352 := Oom.fuse_left _ _ _ _ _ _ q351 q144 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q353 := Oom.fuse_cancel _ _ _ _ _ _ q352 q168 (Int.negSucc 9) (Int.ofNat 1) rfl
                                                                           have q354 := Oom.fuse_both _ _ _ _ _ _ q353 Oom.dotU (Int.negSucc 20) (Int.ofNat 0) (Int.negSucc 20) rfl
                                                                           have q356 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9) (Int.ofNat 1)
                                                                           have q357 := Oom.fuse_left _ _ _ _ _ _ q356 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q358 := Oom.fuse_left _ _ _ _ _ _ q357 q58 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q359 := Oom.fuse_both _ _ _ _ _ _ q358 q98 (Int.ofNat 2) (Int.negSucc 999999999999999999) (Int.negSucc 8999999999999999997) rfl
                                                                           have q360 := Oom.fuse_cancel _ _ _ _ _ _ q359 q168 (Int.negSucc 8) (Int.ofNat 1) rfl
                                                                           have q361 := Oom.fuse_both _ _ _ _ _ _ q360 Oom.dotU (Int.ofNat 22) (Int.ofNat 0) (Int.ofNat 22) rfl
                                                                           have q365 := fun (q340 : Oom.Miss false q169 → False) (q341 : Oom.Miss false (Oom.dot (Int.negSucc 20) Oom.dotU q343) → Oom.Miss false q326 → Oom.Miss true (Oom.dot
                                                                             (Int.ofNat 22) Oom.dotU (Oom.dot (Int.negSucc 8) q168 (Oom.dot (Int.ofNat 2) q98 q101))) → False) (q344 : Oom.Miss false q147) (q345 : Oom.Miss false q326)
                                                                             (q346 : Oom.Miss true q102) => have q363 := (fun (q348 : Oom.Holds false q169) => have q355 := (Oom.fuse_pos _ _ _ _ _ _ q354 rfl rfl rfl false _ q344 q348 :);
                                                                             have q362 := (Oom.fuse_pos _ _ _ _ _ _ q361 rfl rfl rfl true _ q346 q348 :); (q341 q355 q345 q362 :) :);
                                                                             (Oom.pivot _ _ (fun (q347 : Oom.Miss false q169) => q340 q347) q363 :)
                                                                           let q367 := Oom.L (Stage.L s)
                                                                           let q368 := Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) q367 q343)
                                                                           let q370 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q367 Oom.dotZ)
                                                                           let q371 := Oom.dot (Int.ofNat 2) q98 (Oom.dot (Int.ofNat 1) q58 (Oom.dot (Int.ofNat 2) q6 Oom.dotZ))
                                                                           have q377 := Oom.fuse_right _ _ _ _ _ _ q92 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q378 := Oom.fuse_right _ _ _ _ _ _ q377 q144 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q379 := Oom.fuse_right _ _ _ _ _ _ q378 q168 (Int.negSucc 9) (Int.negSucc 9) rfl
                                                                           have q380 := Oom.fuse_cancel _ _ _ _ _ _ q379 q367 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q381 := Oom.fuse_both _ _ _ _ _ _ q380 Oom.dotU (Int.negSucc 0) (Int.negSucc 19) (Int.negSucc 20) rfl
                                                                           have q383 := Oom.fuse_both _ _ _ _ _ _ q92 q6 (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q384 := Oom.fuse_left _ _ _ _ _ _ q383 q58 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q385 := Oom.fuse_left _ _ _ _ _ _ q384 q98 (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                                                           have q386 := Oom.fuse_cancel _ _ _ _ _ _ q385 q144 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q387 := Oom.fuse_both _ _ _ _ _ _ q386 q168 (Int.ofNat 1) (Int.negSucc 9) (Int.negSucc 8) rfl
                                                                           have q388 := Oom.fuse_cancel _ _ _ _ _ _ q387 q367 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q389 := Oom.fuse_both _ _ _ _ _ _ q388 Oom.dotU (Int.ofNat 42) (Int.negSucc 19) (Int.ofNat 22) rfl
                                                                           have q393 := fun (q366 : Oom.Miss false q368 → False) (q369 : Oom.Miss false q370 → Oom.Miss false q326 → Oom.Miss true (Oom.dot (Int.ofNat 42) Oom.dotU (Oom.dot
                                                                             (Int.negSucc 0) q367 (Oom.dot (Int.ofNat 1) q168 (Oom.dot (Int.ofNat 1) q144 q371)))) → False) (q372 : Oom.Miss false (Oom.dot (Int.negSucc 20) Oom.dotU q343))
                                                                             (q373 : Oom.Miss false q326) (q374 : Oom.Miss true (Oom.dot (Int.ofNat 22) Oom.dotU (Oom.dot (Int.negSucc 8) q168 (Oom.dot (Int.ofNat 2) q98 q101)))) =>
                                                                             have q391 := (fun (q376 : Oom.Holds false q368) => have q382 := (Oom.fuse_pos _ _ _ _ _ _ q381 rfl rfl rfl false _ q372 q376 :);
                                                                             have q390 := (Oom.fuse_pos _ _ _ _ _ _ q389 rfl rfl rfl true _ q374 q376 :); (q369 q382 q373 q390 :) :);
                                                                             (Oom.pivot _ _ (fun (q375 : Oom.Miss false q368) => q366 q375) q391 :)
                                                                           let q395 := Oom.L (c.r ^ 10 * s.Q)
                                                                           have q396 := Oom.eq_le _ (Stage.L s) (@Eq.refl ℕ (c.r ^ 10 * s.Q :))
                                                                           have q398 := fun (q394 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q367 (Oom.dot (Int.negSucc 0) q395 Oom.dotZ)))) =>
                                                                             Oom.Laws.L_leRow _ _ q396 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q395 q367 _ _ rfl) q394)
                                                                           have q399 := Oom.fuse_right _ _ _ _ _ _ q86 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q400 := Oom.fuse_right _ _ _ _ _ _ q399 q144 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q401 := Oom.fuse_right _ _ _ _ _ _ q400 q168 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                                           have q402 := Oom.fuse_left _ _ _ _ _ _ q401 q395 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                           have q403 := Oom.fuse_cancel _ _ _ _ _ _ q402 q367 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q404 := Oom.fuse_both _ _ _ _ _ _ q403 Oom.dotU (Int.ofNat 0) (Int.negSucc 19) (Int.ofNat 20) rfl
                                                                           have q405 := Oom.fuse_cancel _ _ _ _ _ _ q92 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q406 := Oom.fuse_cancel _ _ _ _ _ _ q405 q144 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q407 := Oom.fuse_cancel _ _ _ _ _ _ q406 q168 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                                           have q408 := Oom.fuse_cancel _ _ _ _ _ _ q407 q395 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q409 := Oom.fuse_both _ _ _ _ _ _ q408 Oom.dotU (Int.ofNat 20) (Int.negSucc 19) (Int.ofNat 0) rfl
                                                                           have q410 := Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ (c.r ^ 10 * s.Q :))
                                                                           let q411 := Oom.L (c.r ^ 10)
                                                                           let q412 := Oom.L s.Q
                                                                           have q413 := Oom.fuse_left _ _ _ _ _ _ q401 q412 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q414 := Oom.fuse_left _ _ _ _ _ _ q413 q411 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                           have q415 := Oom.fuse_cancel _ _ _ _ _ _ q414 q395 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q416 := Oom.fuse_both _ _ _ _ _ _ q415 Oom.dotU (Int.ofNat 0) (Int.negSucc 19) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
                                                                           have q417 := Oom.fuse_left _ _ _ _ _ _ q92 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q418 := Oom.fuse_left _ _ _ _ _ _ q417 q144 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q419 := Oom.fuse_cancel _ _ _ _ _ _ q418 q168 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                                           have q420 := Oom.fuse_left _ _ _ _ _ _ q419 q412 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                           have q421 := Oom.fuse_cancel _ _ _ _ _ _ q420 q411 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q422 := Oom.fuse_both _ _ _ _ _ _ q421 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) rfl
                                                                           let q424 := Oom.L (q4.factor * radixExtra * s.src.G)
                                                                           let q425 := Oom.dot (Int.negSucc 0) q424 Oom.dotZ
                                                                           have q427 := fun (q423 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q412 q425))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _
                                                                             (@Stage.Q_eq c s))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q424 q412 _ q425 rfl) q423)
                                                                           let q429 := Oom.L (q4.factor * radixExtra)
                                                                           let q430 := Oom.dot (Int.negSucc 0) q429 Oom.dotZ
                                                                           let q432 := Oom.dot (Int.negSucc 0) Oom.dotU q430
                                                                           have q435 := fun (q428 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q424 (Oom.dot (Int.negSucc 0) q292 q430))))
                                                                             (q431 : Oom.Miss false q432) (q433 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q292 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                                                                             (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q424 _ _ _ (@Oom.Order.step _ _ q429 q292 _ q430 rfl) rfl) q428) q431 q433
                                                                           have q436 := Oom.fuse_left _ _ _ _ _ _ q399 q429 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q437 := Oom.fuse_right _ _ _ _ _ _ q436 q144 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q438 := Oom.fuse_left _ _ _ _ _ _ q437 q292 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                           have q439 := Oom.fuse_cancel _ _ _ _ _ _ q438 q424 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q440 := Oom.fuse_both _ _ _ _ _ _ q439 Oom.dotU (Int.ofNat 0) (Int.negSucc 19) (Int.ofNat 20) rfl
                                                                           have q441 := Oom.fuse_left _ _ _ _ _ _ q417 q429 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q442 := Oom.fuse_cancel _ _ _ _ _ _ q441 q144 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q443 := Oom.fuse_cancel _ _ _ _ _ _ q442 q292 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q444 := Oom.fuse_both _ _ _ _ _ _ q443 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
                                                                           let q446 := Oom.L q4.factor
                                                                           have q450 := fun (q445 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q429 (Oom.dot (Int.negSucc 0) (Oom.L radixExtra) (Oom.dot
                                                                             (Int.negSucc 0) q446 Oom.dotZ))))) (q447 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q446 Oom.dotZ))) (q448 : Oom.Miss false
                                                                             (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L radixExtra) Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _
                                                                             (@Oom.Order.ins _ q429 _ _ _ (@Oom.Order.step _ _ q446 _ _ _ rfl) rfl) q445) q447 q448
                                                                           have q451 := Oom.fuse_left _ _ _ _ _ _ q399 q446 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q452 := Oom.fuse_left _ _ _ _ _ _ q451 (Oom.L radixExtra) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q453 := Oom.fuse_cancel _ _ _ _ _ _ q452 q429 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q454 := Oom.fuse_both _ _ _ _ _ _ q453 Oom.dotU (Int.ofNat 0) (Int.negSucc 19) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
                                                                           have q456 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Layout.binary c q4))
                                                                           have q458 := fun (q455 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q446 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ q5)) Oom.dotZ))) :)) =>
                                                                             Oom.Laws.L_leRow _ _ q456 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q446 _ _ rfl) q455)
                                                                           have q459 := Oom.fuse_left _ _ _ _ _ _ q399 (Oom.L (2 ^ q5) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q460 := Oom.fuse_cancel _ _ _ _ _ _ q459 q446 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q461 := Oom.fuse_both _ _ _ _ _ _ q460 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q462 := Oom.fuse_cancel _ _ _ _ _ _ q405 (Oom.L (2 ^ q5) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q463 := Oom.fuse_both _ _ _ _ _ _ q462 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           have q464 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ q5)) q45) :) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ
                                                                             (2 ^ q5 :)))
                                                                           have q465 := Oom.fuse_pos _ _ _ _ _ _ q463 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q464
                                                                           have q466 := Oom.fuse_neg _ _ _ _ _ _ q461 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q465
                                                                           have q467 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q458 q466)
                                                                           have q468 := Oom.fuse_cancel _ _ _ _ _ _ q405 q446 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q469 := Oom.fuse_both _ _ _ _ _ _ q468 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           have q470 := Oom.fuse_pos _ _ _ _ _ _ q469 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q467
                                                                           have q472 := Oom.eq_le _ radixExtra (@Eq.refl ℕ (2 ^ shield 20 :))
                                                                           have q474 := fun (q471 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L radixExtra) (Oom.dot (Int.negSucc 0) (Oom.L
                                                                             (2 ^ shield 20)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ q472 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q471)
                                                                           have q475 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 20 :))
                                                                           have q476 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 20)) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _
                                                                             (shield_eq 20)))
                                                                           have q477 := Oom.fuse_cancel _ _ _ _ _ _ q92 (Oom.V (shield 20)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q478 := Oom.fuse_both _ _ _ _ _ _ q477 Oom.dotU (Int.ofNat 20) (Int.negSucc 19) (Int.ofNat 0) rfl
                                                                           have q479 := Oom.fuse_pos _ _ _ _ _ _ q478 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q476
                                                                           have q480 := Oom.fuse_left _ _ _ _ _ _ q86 (Oom.V (shield 20)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q481 := Oom.fuse_cancel _ _ _ _ _ _ q480 (Oom.L (2 ^ shield 20) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q482 := Oom.fuse_both _ _ _ _ _ _ q481 Oom.dotU (Int.ofNat 0) (Int.negSucc 19) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
                                                                           have q483 := Oom.fuse_neg _ _ _ _ _ _ q482 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q479
                                                                           have q484 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 20)) (Oom.dot (Int.negSucc 0) (Oom.V
                                                                             (shield 20)) Oom.dotZ))) :) _ q475 q483
                                                                           have q485 := Oom.fuse_cancel _ _ _ _ _ _ q92 (Oom.L (2 ^ shield 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q486 := Oom.fuse_both _ _ _ _ _ _ q485 Oom.dotU (Int.ofNat 20) (Int.negSucc 19) (Int.ofNat 0) rfl
                                                                           have q487 := Oom.fuse_pos _ _ _ _ _ _ q486 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q484)
                                                                           have q488 := Oom.fuse_left _ _ _ _ _ _ q86 (Oom.L (2 ^ shield 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q489 := Oom.fuse_cancel _ _ _ _ _ _ q488 (Oom.L radixExtra) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q490 := Oom.fuse_both _ _ _ _ _ _ q489 Oom.dotU (Int.ofNat 0) (Int.negSucc 19) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
                                                                           have q491 := Oom.fuse_neg _ _ _ _ _ _ q490 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q487
                                                                           have q492 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q474 q491)
                                                                           have q493 := Oom.fuse_left _ _ _ _ _ _ q417 q446 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q494 := Oom.fuse_cancel _ _ _ _ _ _ q493 (Oom.L radixExtra) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q495 := Oom.fuse_both _ _ _ _ _ _ q494 Oom.dotU (Int.ofNat 20) (Int.negSucc 19) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q496 := Oom.fuse_pos _ _ _ _ _ _ q495 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q470 q492
                                                                           have q497 := Oom.fuse_neg _ _ _ _ _ _ q454 rfl rfl rfl false false q496
                                                                           have q498 := Oom.fuse_cancel _ _ _ _ _ _ q377 q446 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q499 := Oom.fuse_both _ _ _ _ _ _ q498 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                           have q500 := Oom.fuse_cancel _ _ _ _ _ _ q92 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q501 := Oom.fuse_both _ _ _ _ _ _ q500 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                           have q502 := Oom.fuse_pos _ _ _ _ _ _ q501 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor q5))
                                                                           have q503 := Oom.fuse_pos _ _ _ _ _ _ q499 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q502 q467
                                                                           let q504 := Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) q429 q45)
                                                                           have q505 := Oom.FM.Forward.constImp (Oom.Miss false q504) _ q503
                                                                           have q506 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 21)
                                                                           have q507 := Oom.fuse_cancel _ _ _ _ _ _ q506 (Oom.L radixExtra) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q508 := Oom.fuse_both _ _ _ _ _ _ q507 Oom.dotU (Int.negSucc 0) (Int.negSucc 19) (Int.negSucc 0) rfl
                                                                           have q509 := Oom.fuse_pos _ _ _ _ _ _ q508 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q492
                                                                           have q510 := Oom.FM.Forward.constImp (Oom.Miss false q504) _ q509
                                                                           have q511 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q450 q497 q505 q510)
                                                                           have q512 := Oom.fuse_cancel _ _ _ _ _ _ q405 q429 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q513 := Oom.fuse_both _ _ _ _ _ _ q512 Oom.dotU (Int.ofNat 20) (Int.negSucc 19) (Int.ofNat 0) rfl
                                                                           have q514 := Oom.fuse_pos _ _ _ _ _ _ q513 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q511
                                                                           have q516 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Level.G_pow c s.src))
                                                                           have q518 := fun (q515 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q292 (Oom.dot (Int.negSucc 0) (Oom.L
                                                                             (2 ^ s.src.GBits)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ q516 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q292 _ _ rfl) q515)
                                                                           have q519 := Oom.fuse_right _ _ _ _ _ _ q86 q144 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q520 := Oom.fuse_left _ _ _ _ _ _ q519 (Oom.L (2 ^ s.src.GBits) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q521 := Oom.fuse_cancel _ _ _ _ _ _ q520 q292 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q522 := Oom.fuse_both _ _ _ _ _ _ q521 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q523 := Oom.fuse_cancel _ _ _ _ _ _ q92 q144 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q524 := Oom.fuse_cancel _ _ _ _ _ _ q523 (Oom.L (2 ^ s.src.GBits) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q525 := Oom.fuse_both _ _ _ _ _ _ q524 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q526 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ s.src.GBits :))
                                                                           have q527 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ s.src.GBits)) (Oom.dot
                                                                             (Int.negSucc 0) q144 Oom.dotZ)) :) q526
                                                                           have q528 := Oom.fuse_pos _ _ _ _ _ _ q525 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q527
                                                                           have q529 := Oom.fuse_neg _ _ _ _ _ _ q522 rfl rfl rfl false false q528
                                                                           have q530 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q518 q529)
                                                                           have q531 := Oom.fuse_pos _ _ _ _ _ _ q444 rfl rfl rfl true _ q514 q530
                                                                           have q532 := Oom.fuse_neg _ _ _ _ _ _ q440 rfl rfl rfl false false q531
                                                                           have q533 := Oom.fuse_cancel _ _ _ _ _ _ q377 q429 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q534 := Oom.fuse_both _ _ _ _ _ _ q533 Oom.dotU (Int.negSucc 0) (Int.negSucc 19) (Int.negSucc 20) rfl
                                                                           have q535 := Oom.fuse_cancel _ _ _ _ _ _ q506 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q536 := Oom.fuse_both _ _ _ _ _ _ q535 Oom.dotU (Int.negSucc 20) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                           have q537 := Oom.fuse_pos _ _ _ _ _ _ q536 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor q5))
                                                                           have q538 := Oom.fuse_pos _ _ _ _ _ _ q534 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q537 q511
                                                                           let q539 := Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) q424 q342)
                                                                           have q540 := Oom.FM.Forward.constImp (Oom.Miss false q539) _ q538
                                                                           have q541 := Oom.fuse_right _ _ _ _ _ _ q92 q144 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q542 := Oom.fuse_cancel _ _ _ _ _ _ q541 q292 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q543 := Oom.fuse_both _ _ _ _ _ _ q542 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                           have q544 := Oom.fuse_both _ _ _ _ _ _ q313 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                           have q545 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor s.src.GBits)
                                                                           have q546 := Oom.fuse_pos _ _ _ _ _ _ q544 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q545
                                                                           have q547 := Oom.fuse_pos _ _ _ _ _ _ q543 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q546 q530
                                                                           have q548 := Oom.FM.Forward.constImp (Oom.Miss false q539) _ q547
                                                                           have q549 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q435 q532 q540 q548)
                                                                           have q550 := Oom.fuse_cancel _ _ _ _ _ _ q406 q424 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q551 := Oom.fuse_both _ _ _ _ _ _ q550 Oom.dotU (Int.ofNat 20) (Int.negSucc 19) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q552 := Oom.fuse_pos _ _ _ _ _ _ q551 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q549
                                                                           have q553 := Oom.fuse_left _ _ _ _ _ _ q400 q424 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q554 := Oom.fuse_cancel _ _ _ _ _ _ q553 q412 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q555 := Oom.fuse_both _ _ _ _ _ _ q554 Oom.dotU (Int.ofNat 0) (Int.negSucc 19) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
                                                                           have q556 := Oom.fuse_neg _ _ _ _ _ _ q555 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q552
                                                                           have q557 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q427 q556)
                                                                           have q558 := Oom.fuse_cancel _ _ _ _ _ _ q406 q412 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q559 := Oom.fuse_both _ _ _ _ _ _ q558 Oom.dotU (Int.ofNat 20) (Int.negSucc 19) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q560 := Oom.fuse_pos _ _ _ _ _ _ q559 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q557
                                                                           have q561 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.r ^ 10 :)) _ (@Eq.refl ℕ 10) (@Eq.refl Bool true)
                                                                           have q562 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10)
                                                                           have q563 := Oom.fuse_right _ _ _ _ _ _ q562 q168 (Int.negSucc 9) (Int.ofNat 1) rfl
                                                                           let q564 := Oom.L c.r
                                                                           have q565 := Oom.fuse_left _ _ _ _ _ _ q563 q564 (Int.negSucc 9) (Int.negSucc 0) rfl
                                                                           have q566 := Oom.fuse_cancel _ _ _ _ _ _ q565 q411 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q567 := Oom.fuse_both _ _ _ _ _ _ q566 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           have q570 := fun (q568 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q564 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R)) Oom.dotZ))) :)) =>
                                                                             Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.r_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q564 _ _ rfl) q568)
                                                                           have q571 := Oom.fuse_right _ _ _ _ _ _ q86 q168 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q572 := Oom.fuse_left _ _ _ _ _ _ q571 (Oom.L (2 ^ c.R) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q573 := Oom.fuse_cancel _ _ _ _ _ _ q572 q564 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q574 := Oom.fuse_both _ _ _ _ _ _ q573 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q575 := Oom.fuse_cancel _ _ _ _ _ _ q92 q168 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q576 := Oom.fuse_cancel _ _ _ _ _ _ q575 (Oom.L (2 ^ c.R) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q577 := Oom.fuse_both _ _ _ _ _ _ q576 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           have q578 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.R :))
                                                                           have q579 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.R)) (Oom.dot (Int.negSucc 0) q168 Oom.dotZ)) :) q578
                                                                           have q580 := Oom.fuse_pos _ _ _ _ _ _ q577 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q579
                                                                           have q581 := Oom.fuse_neg _ _ _ _ _ _ q574 rfl rfl rfl false false q580
                                                                           have q582 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q570 q581)
                                                                           have q583 := Oom.fuse_cancel _ _ _ _ _ _ q575 q564 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q584 := Oom.fuse_both _ _ _ _ _ _ q583 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           have q585 := Oom.fuse_pos _ _ _ _ _ _ q584 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q582
                                                                           have q586 := Oom.fuse_neg _ _ _ _ _ _ q567 rfl rfl rfl false false q585
                                                                           have q587 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q411 (Oom.dot (Int.negSucc 9) q564 Oom.dotZ)))) _ q561 q586
                                                                           have q588 := Oom.fuse_pos _ _ _ _ _ _ q422 rfl rfl rfl true _ q560 (Oom.FM.Forward.toHolds _ _ q587)
                                                                           have q589 := Oom.fuse_neg _ _ _ _ _ _ q416 rfl rfl rfl false false q588
                                                                           have q590 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000) (Int.ofNat 1)
                                                                           have q591 := Oom.fuse_right _ _ _ _ _ _ q590 q58 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999) rfl
                                                                           have q592 := Oom.fuse_cancel _ _ _ _ _ _ q591 q98 (Int.negSucc 9999999999999999999) (Int.ofNat 1) rfl
                                                                           have q593 := Oom.fuse_both _ _ _ _ _ _ q592 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                           have q594 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q85 q96)
                                                                           have q595 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000) (Int.ofNat 10000000000000000000000000000000000000000000000000000001)
                                                                           have q596 := Oom.fuse_cancel _ _ _ _ _ _ q595 q58 (Int.negSucc 9999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q597 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000)
                                                                           have q598 := Oom.fuse_both _ _ _ _ _ _ q596 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q597
                                                                           have q599 := Oom.fuse_pos _ _ _ _ _ _ q598 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q594
                                                                           have q600 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q132 q142)
                                                                           have q601 := Oom.fuse_pos _ _ _ _ _ _ q593 rfl rfl rfl false _ q599 q600
                                                                           have q602 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q186 q196)
                                                                           have q603 := Oom.fuse_right _ _ _ _ _ _ q349 q98 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999) rfl
                                                                           have q604 := Oom.fuse_cancel _ _ _ _ _ _ q603 q168 (Int.negSucc 9) (Int.ofNat 1) rfl
                                                                           have q605 := Oom.fuse_both _ _ _ _ _ _ q604 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                           have q606 := Oom.fuse_pos _ _ _ _ _ _ q605 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q601 q602
                                                                           have q607 := Oom.fuse_right _ _ _ _ _ _ q92 q168 (Int.negSucc 9) (Int.negSucc 9) rfl
                                                                           have q608 := Oom.fuse_cancel _ _ _ _ _ _ q607 q411 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q609 := Oom.fuse_both _ _ _ _ _ _ q608 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                           have q610 := Oom.fuse_pos _ _ _ _ _ _ q609 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q606 (Oom.FM.Forward.toHolds _ _ q587)
                                                                           let q611 := Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) q395 q343)
                                                                           have q612 := Oom.FM.Forward.constImp (Oom.Miss false q611) _ q610
                                                                           have q613 := Oom.fuse_cancel _ _ _ _ _ _ q378 q412 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q614 := Oom.fuse_both _ _ _ _ _ _ q613 Oom.dotU (Int.negSucc 0) (Int.negSucc 19) (Int.negSucc 20) rfl
                                                                           have q615 := Oom.fuse_cancel _ _ _ _ _ _ q153 q144 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q616 := Oom.fuse_both _ _ _ _ _ _ q615 Oom.dotU (Int.negSucc 20) (Int.ofNat 0) (Int.negSucc 20) rfl
                                                                           have q617 := Oom.fuse_pos _ _ _ _ _ _ q616 rfl rfl rfl false _ q537 q545
                                                                           have q618 := Oom.fuse_pos _ _ _ _ _ _ q614 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q617 q557
                                                                           have q619 := Oom.FM.Forward.constImp (Oom.Miss false q611) _ q618
                                                                           have q620 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q395 (Oom.dot (Int.negSucc 0) q411 (Oom.dot
                                                                             (Int.negSucc 0) q412 Oom.dotZ))))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q411 Oom.dotZ))) (Oom.Miss false (Oom.dot
                                                                             (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q412 Oom.dotZ))) _ q410 q589 q612 q619
                                                                           have q621 := Oom.fuse_pos _ _ _ _ _ _ q409 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q620)
                                                                           have q622 := Oom.fuse_neg _ _ _ _ _ _ q404 rfl rfl rfl false false q621
                                                                           let q624 := Oom.L (slack s)
                                                                           let q625 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q624 q325)
                                                                           let q627 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q624 Oom.dotZ)
                                                                           let q628 := Oom.dot (Int.ofNat 2) q144 q371
                                                                           have q634 := Oom.fuse_right _ _ _ _ _ _ q541 q168 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q635 := Oom.fuse_cancel _ _ _ _ _ _ q634 q624 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q636 := Oom.fuse_both _ _ _ _ _ _ q635 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                           have q638 := Oom.fuse_left _ _ _ _ _ _ q92 q6 (Int.ofNat 2) (Int.ofNat 2) rfl
                                                                           have q639 := Oom.fuse_left _ _ _ _ _ _ q638 q58 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q640 := Oom.fuse_left _ _ _ _ _ _ q639 q98 (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                                                           have q641 := Oom.fuse_both _ _ _ _ _ _ q640 q144 (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                           have q642 := Oom.fuse_right _ _ _ _ _ _ q641 q168 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q643 := Oom.fuse_left _ _ _ _ _ _ q642 q367 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q644 := Oom.fuse_cancel _ _ _ _ _ _ q643 q624 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q645 := Oom.fuse_both _ _ _ _ _ _ q644 Oom.dotU (Int.ofNat 42) (Int.ofNat 0) (Int.ofNat 42) rfl
                                                                           have q649 := fun (q623 : Oom.Miss false q625 → False) (q626 : Oom.Miss false q370 → Oom.Miss false q627 → Oom.Miss true (Oom.dot (Int.ofNat 42) Oom.dotU (Oom.dot
                                                                             (Int.negSucc 0) q624 (Oom.dot (Int.negSucc 0) q367 q628))) → False) (q629 : Oom.Miss false q370) (q630 : Oom.Miss false q326) (q631 : Oom.Miss true (Oom.dot
                                                                             (Int.ofNat 42) Oom.dotU (Oom.dot (Int.negSucc 0) q367 (Oom.dot (Int.ofNat 1) q168 (Oom.dot (Int.ofNat 1) q144 q371))))) => have q647 := (fun
                                                                             (q633 : Oom.Holds false q625) => have q637 := (Oom.fuse_pos _ _ _ _ _ _ q636 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q630 q633 :);
                                                                             have q646 := (Oom.fuse_pos _ _ _ _ _ _ q645 rfl rfl rfl true _ q631 q633 :); (q626 q629 q637 q646 :) :);
                                                                             (Oom.pivot _ _ (fun (q632 : Oom.Miss false q625) => q623 q632) q647 :)
                                                                           let q651 := Oom.L (s.src.G / c.r)
                                                                           have q652 := Oom.eq_le _ (slack s) (@Eq.refl ℕ (s.src.G / c.r))
                                                                           have q654 := fun (q650 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q624 (Oom.dot (Int.negSucc 0) q651 Oom.dotZ)))) =>
                                                                             Oom.Laws.L_leRow _ _ q652 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q651 q624 _ _ rfl) q650)
                                                                           have q655 := Oom.fuse_right _ _ _ _ _ _ q519 q168 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q656 := Oom.fuse_left _ _ _ _ _ _ q655 q651 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                           have q657 := Oom.fuse_cancel _ _ _ _ _ _ q656 q624 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q658 := Oom.fuse_both _ _ _ _ _ _ q657 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q661 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                                                                           have q662 := Oom.binary_eq _ _ (@Level.G_pow c s.src) (Binary.pow s.src.GBits q661)
                                                                           have q663 := Oom.binary_eq _ _ (Scale.r_eq c) (Binary.pow c.R q661)
                                                                           have q665 := fun (q659 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q651 (Oom.dot (Int.ofNat 1) q564 (Oom.dot
                                                                             (Int.negSucc 0) q292 Oom.dotZ))))) (q660 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q564 Oom.dotZ))) =>
                                                                             Oom.Laws.L_div_exact _ _ _ rfl q662 q663 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q651 _ _ _ (@Oom.Order.step _ _ q292 q564 _ _ rfl) rfl) q659) q660
                                                                           have q666 := Oom.fuse_left _ _ _ _ _ _ q655 q292 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q667 := Oom.fuse_left _ _ _ _ _ _ q666 q564 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                           have q668 := Oom.fuse_cancel _ _ _ _ _ _ q667 q651 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q669 := Oom.fuse_both _ _ _ _ _ _ q668 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q670 := Oom.fuse_cancel _ _ _ _ _ _ q257 q168 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q671 := Oom.fuse_left _ _ _ _ _ _ q670 q292 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q672 := Oom.fuse_cancel _ _ _ _ _ _ q671 q564 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q673 := Oom.fuse_both _ _ _ _ _ _ q672 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q674 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.r_eq c))
                                                                           have q675 := Oom.fuse_right _ _ _ _ _ _ q86 q168 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q676 := Oom.fuse_left _ _ _ _ _ _ q675 (Oom.L (2 ^ c.R) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q677 := Oom.fuse_cancel _ _ _ _ _ _ q676 q564 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q678 := Oom.fuse_both _ _ _ _ _ _ q677 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q679 := Oom.fuse_cancel _ _ _ _ _ _ q92 q168 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q680 := Oom.fuse_cancel _ _ _ _ _ _ q679 (Oom.L (2 ^ c.R) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q681 := Oom.fuse_both _ _ _ _ _ _ q680 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           have q682 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.R :))
                                                                           have q683 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R)) (Oom.dot (Int.ofNat 1) q168 Oom.dotZ)) :) q682
                                                                           have q684 := Oom.fuse_pos _ _ _ _ _ _ q681 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q683
                                                                           have q685 := Oom.fuse_neg _ _ _ _ _ _ q678 rfl rfl rfl false false q684
                                                                           have q686 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q564 (Oom.dot (Int.ofNat 1) (Oom.L
                                                                             (2 ^ c.R)) Oom.dotZ))) :) _ q674 q685
                                                                           have q687 := Oom.fuse_pos _ _ _ _ _ _ q673 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ q171 _ _ q523 q292 _ _
                                                                             (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero q530)
                                                                             (Oom.FM.Forward.toHolds _ _ q686)
                                                                           have q688 := Oom.fuse_neg _ _ _ _ _ _ q669 rfl rfl rfl false false q687
                                                                           have q689 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1)
                                                                           have q690 := Oom.fuse_right _ _ _ _ _ _ q689 q58 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                                           have q691 := Oom.fuse_cancel _ _ _ _ _ _ q690 q98 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                                                                           have q692 := Oom.fuse_both _ _ _ _ _ _ q691 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                           have q693 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000) (Int.ofNat 1000000000000000000000000000000000000000000000000000001)
                                                                           have q694 := Oom.fuse_cancel _ _ _ _ _ _ q693 q58 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q695 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000)
                                                                           have q696 := Oom.fuse_both _ _ _ _ _ _ q694 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q695
                                                                           have q697 := Oom.fuse_pos _ _ _ _ _ _ q696 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q594
                                                                           have q698 := Oom.fuse_pos _ _ _ _ _ _ q692 rfl rfl rfl false _ q697 q600
                                                                           have q699 := Oom.fuse_right _ _ _ _ _ _ q92 q98 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                                                           have q700 := Oom.fuse_cancel _ _ _ _ _ _ q699 q168 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q701 := Oom.fuse_both _ _ _ _ _ _ q700 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                           have q702 := Oom.fuse_pos _ _ _ _ _ _ q701 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q698 q602
                                                                           have q703 := Oom.fuse_right _ _ _ _ _ _ q92 q168 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q704 := Oom.fuse_cancel _ _ _ _ _ _ q703 q564 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q705 := Oom.fuse_both _ _ _ _ _ _ q704 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                           have q706 := Oom.fuse_pos _ _ _ _ _ _ q705 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q702 q582
                                                                           have q707 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q651 q325))) _ q706
                                                                           have q708 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q665 q688 q707)
                                                                           have q709 := Oom.fuse_cancel _ _ _ _ _ _ q523 q168 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q710 := Oom.fuse_cancel _ _ _ _ _ _ q709 q651 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q711 := Oom.fuse_both _ _ _ _ _ _ q710 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q712 := Oom.fuse_pos _ _ _ _ _ _ q711 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q708
                                                                           have q713 := Oom.fuse_neg _ _ _ _ _ _ q658 rfl rfl rfl false false q712
                                                                           let q715 := Oom.L (Stage.L s * slack s)
                                                                           let q716 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q715 (Oom.dot (Int.negSucc 0) q624 (Oom.dot (Int.negSucc 0) q367 Oom.dotZ)))
                                                                           have q724 := Oom.fuse_left _ _ _ _ _ _ q640 q144 (Int.ofNat 2) (Int.ofNat 2) rfl
                                                                           have q725 := Oom.fuse_right _ _ _ _ _ _ q724 q367 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q726 := Oom.fuse_right _ _ _ _ _ _ q725 q624 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q727 := Oom.fuse_cancel _ _ _ _ _ _ q726 q715 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q728 := Oom.fuse_both _ _ _ _ _ _ q727 Oom.dotU (Int.ofNat 42) (Int.ofNat 0) (Int.ofNat 42) rfl
                                                                           have q731 := fun (q714 : Oom.Miss false q716 → Oom.Miss false q370 → Oom.Miss false q627 → False) (q717 : Oom.Miss true (Oom.dot (Int.ofNat 42) Oom.dotU (Oom.dot
                                                                             (Int.negSucc 0) q715 q628)) → False) (q718 : Oom.Miss false q370) (q719 : Oom.Miss false q627) (q720 : Oom.Miss true (Oom.dot (Int.ofNat 42) Oom.dotU (Oom.dot
                                                                             (Int.negSucc 0) q624 (Oom.dot (Int.negSucc 0) q367 q628)))) => have q722 := (fun (q721 : Oom.Miss false q716) => q714 q721 q718 q719 :); have q730 := (fun
                                                                             (q723 : Oom.Holds false q716) => have q729 := (Oom.fuse_pos _ _ _ _ _ _ q728 rfl rfl rfl true _ q720 q723 :); (q717 q729 :) :); (Oom.pivot _ _ q722 q730 :)
                                                                           have q736 := fun (q732 : Oom.Miss false q716) (q733 : Oom.Miss false q370) (q734 : Oom.Miss false q627) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _
                                                                             (@Oom.Order.ins _ q715 _ _ _ (@Oom.Order.step _ _ q367 q624 _ _ rfl) rfl) q732) q733 q734
                                                                           let q738 := Oom.L (c.k * q2)
                                                                           let q739 := Oom.dot (Int.ofNat 42) Oom.dotU (Oom.dot (Int.negSucc 0) q738 q628)
                                                                           have q744 := Oom.fuse_right _ _ _ _ _ _ q92 q6 (Int.ofNat 2) (Int.ofNat 2) rfl
                                                                           have q745 := Oom.fuse_right _ _ _ _ _ _ q744 q58 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q746 := Oom.fuse_right _ _ _ _ _ _ q745 q98 (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                                                           have q747 := Oom.fuse_right _ _ _ _ _ _ q746 q144 (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                                                           have q748 := Oom.fuse_left _ _ _ _ _ _ q747 q715 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q749 := Oom.fuse_cancel _ _ _ _ _ _ q748 q738 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q750 := Oom.fuse_both _ _ _ _ _ _ q749 Oom.dotU (Int.ofNat 0) (Int.ofNat 42) (Int.ofNat 42) rfl
                                                                           have q754 := fun (q737 : Oom.Miss false q739 → False) (q740 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q738 (Oom.dot
                                                                             (Int.negSucc 0) q715 Oom.dotZ))) → False) (q741 : Oom.Miss true (Oom.dot (Int.ofNat 42) Oom.dotU (Oom.dot (Int.negSucc 0) q715 q628))) => have q752 := (fun
                                                                             (q743 : Oom.Holds false q739) => have q751 := (Oom.fuse_pos _ _ _ _ _ _ q750 rfl rfl rfl true _ q741 q743 :); (q740 q751 :) :);
                                                                             (Oom.pivot _ _ (fun (q742 : Oom.Miss false q739) => q737 q742) q752 :)
                                                                           let q756 := Oom.L q2
                                                                           have q759 := fun (q755 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q738 (Oom.dot (Int.ofNat 1) q756 (Oom.dot (Int.ofNat 1)
                                                                             (Oom.L c.k) Oom.dotZ))))) (q757 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q738 Oom.dotZ))) => And.left
                                                                             (@Oom.Laws.L_mulRow_up _ q2 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q738 _ _ _ (@Oom.Order.step _ _ _ q756 _ _ rfl) rfl) q755) q757
                                                                           have q760 := Oom.fuse_right _ _ _ _ _ _ q86 q6 (Int.ofNat 2) (Int.negSucc 1) rfl
                                                                           have q761 := Oom.fuse_right _ _ _ _ _ _ q760 q58 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q762 := Oom.fuse_right _ _ _ _ _ _ q761 q98 (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                                           have q763 := Oom.fuse_right _ _ _ _ _ _ q762 q144 (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                                           have q764 := Oom.fuse_left _ _ _ _ _ _ q763 (Oom.L c.k) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q765 := Oom.fuse_left _ _ _ _ _ _ q764 q756 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q766 := Oom.fuse_cancel _ _ _ _ _ _ q765 q738 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q767 := Oom.fuse_both _ _ _ _ _ _ q766 Oom.dotU (Int.ofNat 0) (Int.ofNat 42) (Int.negSucc 41) rfl
                                                                           have q768 := Oom.fuse_cancel _ _ _ _ _ _ q92 q6 (Int.negSucc 1) (Int.ofNat 2) rfl
                                                                           have q769 := Oom.fuse_left _ _ _ _ _ _ q768 q58 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q770 := Oom.fuse_cancel _ _ _ _ _ _ q769 q98 (Int.negSucc 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q771 := Oom.fuse_cancel _ _ _ _ _ _ q770 q144 (Int.negSucc 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q772 := Oom.fuse_left _ _ _ _ _ _ q771 (Oom.L c.k) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q773 := Oom.fuse_cancel _ _ _ _ _ _ q772 q756 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q774 := Oom.fuse_both _ _ _ _ _ _ q773 Oom.dotU (Int.negSucc 41) (Int.ofNat 42) (Int.ofNat 0) rfl
                                                                           have q775 := Oom.fuse_right _ _ _ _ _ _ q86 q58 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q776 := Oom.fuse_left _ _ _ _ _ _ q775 (Oom.L c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q777 := Oom.fuse_cancel _ _ _ _ _ _ q776 (Oom.L c.k) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q778 := Oom.fuse_both _ _ _ _ _ _ q777 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q779 := Oom.fuse_cancel _ _ _ _ _ _ q92 q58 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q780 := Oom.fuse_cancel _ _ _ _ _ _ q779 (Oom.L (2 ^ c.M) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q781 := Oom.fuse_both _ _ _ _ _ _ q780 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           have q782 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.M :))
                                                                           have q783 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.M)) (Oom.dot (Int.ofNat 1) q58 Oom.dotZ)) :) q782
                                                                           have q784 := Oom.fuse_pos _ _ _ _ _ _ q781 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q783
                                                                           have q785 := Oom.fuse_left _ _ _ _ _ _ q775 (Oom.L (2 ^ c.M) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q786 := Oom.fuse_cancel _ _ _ _ _ _ q785 (Oom.L c.M) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q787 := Oom.fuse_both _ _ _ _ _ _ q786 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q788 := Oom.fuse_neg _ _ _ _ _ _ q787 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q784
                                                                           have q789 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.M) (Oom.dot (Int.ofNat 1) (Oom.L
                                                                             (2 ^ c.M)) Oom.dotZ))) :) _ (Oom.Laws.L_leRow _ _ (Scale.M_upper c)) q788
                                                                           have q790 := Oom.fuse_cancel _ _ _ _ _ _ q779 (Oom.L c.M) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q791 := Oom.fuse_both _ _ _ _ _ _ q790 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           have q792 := Oom.fuse_pos _ _ _ _ _ _ q791 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q789)
                                                                           have q793 := Oom.fuse_neg _ _ _ _ _ _ q778 rfl rfl rfl false false q792
                                                                           have q794 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.k) (Oom.dot (Int.ofNat 1)
                                                                             (Oom.L c.M) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Scale.k_upper c)) q793
                                                                           have q795 := Oom.fuse_cancel _ _ _ _ _ _ q779 (Oom.L c.k) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q796 := Oom.fuse_both _ _ _ _ _ _ q795 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           have q797 := Oom.fuse_pos _ _ _ _ _ _ q796 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q794)
                                                                           have q798 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q2) _ (@Eq.refl ℕ 2) (@Eq.refl Bool true)
                                                                           have q799 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                                                                           have q800 := Oom.fuse_right _ _ _ _ _ _ q799 q6 (Int.ofNat 2) (Int.negSucc 0) rfl
                                                                           have q801 := Oom.fuse_right _ _ _ _ _ _ q800 q98 (Int.ofNat 2) (Int.negSucc 0) rfl
                                                                           have q802 := Oom.fuse_right _ _ _ _ _ _ q801 q144 (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 1))
                                                                           let q803 := Oom.L (radius s)
                                                                           have q804 := Oom.fuse_left _ _ _ _ _ _ q802 q803 (Int.ofNat 2) (Int.ofNat 1) rfl
                                                                           have q805 := Oom.fuse_cancel _ _ _ _ _ _ q804 q756 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q806 := Oom.fuse_both _ _ _ _ _ _ q805 Oom.dotU (Int.ofNat 0) (Int.ofNat 42) (Int.negSucc 20) rfl
                                                                           have q807 := Oom.fuse_cancel _ _ _ _ _ _ q500 q98 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q808 := Oom.fuse_cancel _ _ _ _ _ _ q807 q144 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q809 := Oom.fuse_cancel _ _ _ _ _ _ q808 q803 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q810 := Oom.fuse_both _ _ _ _ _ _ q809 Oom.dotU (Int.negSucc 20) (Int.ofNat 21) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           let q811 := Oom.L (2 * s.Q * q4.M)
                                                                           have q812 := Oom.fuse_right _ _ _ _ _ _ q86 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q813 := Oom.fuse_right _ _ _ _ _ _ q812 q98 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q814 := Oom.fuse_right _ _ _ _ _ _ q813 q144 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q815 := Oom.fuse_left _ _ _ _ _ _ q814 q811 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                           have q816 := Oom.fuse_cancel _ _ _ _ _ _ q815 q803 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q817 := Oom.fuse_both _ _ _ _ _ _ q816 Oom.dotU (Int.ofNat 0) (Int.ofNat 21) (Int.negSucc 20) rfl
                                                                           let q819 := Oom.L q4.M
                                                                           let q820 := Oom.L (2 * s.Q)
                                                                           have q823 := fun (q818 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q811 (Oom.dot (Int.ofNat 1) q819 (Oom.dot
                                                                             (Int.ofNat 1) q820 Oom.dotZ))))) (q821 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q811 Oom.dotZ))) => And.left
                                                                             (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q811 _ _ _ (@Oom.Order.step _ _ q820 q819 _ _ rfl) rfl) q818) q821
                                                                           have q824 := Oom.fuse_left _ _ _ _ _ _ q814 q820 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q825 := Oom.fuse_left _ _ _ _ _ _ q824 q819 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                           have q826 := Oom.fuse_cancel _ _ _ _ _ _ q825 q811 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q827 := Oom.fuse_both _ _ _ _ _ _ q826 Oom.dotU (Int.ofNat 0) (Int.ofNat 21) (Int.negSucc 20) (@Eq.refl ℤ (Int.negSucc 20))
                                                                           have q828 := Oom.fuse_cancel _ _ _ _ _ _ q153 q98 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q829 := Oom.fuse_left _ _ _ _ _ _ q828 q144 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q830 := Oom.fuse_left _ _ _ _ _ _ q829 q820 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                           have q831 := Oom.fuse_cancel _ _ _ _ _ _ q830 q819 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q832 := Oom.fuse_both _ _ _ _ _ _ q831 Oom.dotU (Int.negSucc 20) (Int.ofNat 0) (Int.negSucc 20) rfl
                                                                           have q833 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (2 * s.Q))
                                                                           have q834 := Oom.fuse_right _ _ _ _ _ _ q812 q144 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q835 := Oom.fuse_left _ _ _ _ _ _ q834 q412 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q836 := Oom.fuse_left _ _ _ _ _ _ q835 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                           have q837 := Oom.fuse_cancel _ _ _ _ _ _ q836 q820 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q838 := Oom.fuse_both _ _ _ _ _ _ q837 Oom.dotU (Int.ofNat 0) (Int.ofNat 21) (Int.negSucc 20) rfl
                                                                           have q839 := Oom.fuse_left _ _ _ _ _ _ q153 q144 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q840 := Oom.fuse_left _ _ _ _ _ _ q839 q412 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q841 := Oom.fuse_cancel _ _ _ _ _ _ q840 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q842 := Oom.fuse_both _ _ _ _ _ _ q841 Oom.dotU (Int.negSucc 20) (Int.ofNat 1) (Int.negSucc 19) (@Eq.refl ℤ (Int.negSucc 19))
                                                                           have q846 := fun (q843 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q424 (Oom.dot (Int.ofNat 1) q292 (Oom.dot
                                                                             (Int.ofNat 1) q429 Oom.dotZ))))) (q844 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q425)) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl)
                                                                             (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q424 _ _ _ (@Oom.Order.step _ _ q429 q292 _ _ rfl) rfl) q843) q844
                                                                           have q847 := Oom.fuse_left _ _ _ _ _ _ q812 q429 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q848 := Oom.fuse_right _ _ _ _ _ _ q847 q144 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q849 := Oom.fuse_left _ _ _ _ _ _ q848 q292 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                           have q850 := Oom.fuse_cancel _ _ _ _ _ _ q849 q424 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q851 := Oom.fuse_both _ _ _ _ _ _ q850 Oom.dotU (Int.ofNat 0) (Int.ofNat 20) (Int.negSucc 19) rfl
                                                                           have q852 := Oom.fuse_left _ _ _ _ _ _ q153 q429 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q853 := Oom.fuse_cancel _ _ _ _ _ _ q852 q144 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q854 := Oom.fuse_cancel _ _ _ _ _ _ q853 q292 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q855 := Oom.fuse_both _ _ _ _ _ _ q854 Oom.dotU (Int.negSucc 19) (Int.ofNat 0) (Int.negSucc 19) (@Eq.refl ℤ (Int.negSucc 19))
                                                                           have q858 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (q4.factor * radixExtra))
                                                                           have q860 := fun (q856 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q429 (Oom.dot (Int.ofNat 1) (Oom.L radixExtra) (Oom.dot
                                                                             (Int.ofNat 1) q446 Oom.dotZ))))) (q857 : Oom.Miss false q432) => And.left q858 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q429 _ _ _
                                                                             (@Oom.Order.step _ _ q446 _ _ _ rfl) rfl) q856) q857
                                                                           have q861 := Oom.fuse_left _ _ _ _ _ _ q812 q446 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q862 := Oom.fuse_left _ _ _ _ _ _ q861 (Oom.L radixExtra) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q863 := Oom.fuse_cancel _ _ _ _ _ _ q862 q429 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q864 := Oom.fuse_both _ _ _ _ _ _ q863 Oom.dotU (Int.ofNat 0) (Int.ofNat 20) (Int.negSucc 19) (@Eq.refl ℤ (Int.negSucc 19))
                                                                           have q865 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Layout.binary c q4))
                                                                           have q866 := Oom.fuse_left _ _ _ _ _ _ q812 (Oom.L (2 ^ q5) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q867 := Oom.fuse_cancel _ _ _ _ _ _ q866 q446 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q868 := Oom.fuse_both _ _ _ _ _ _ q867 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q869 := Oom.fuse_cancel _ _ _ _ _ _ q500 (Oom.L (2 ^ q5) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q870 := Oom.fuse_both _ _ _ _ _ _ q869 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           have q871 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ q5)) q7) :) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ
                                                                             (2 ^ q5 :)))
                                                                           have q872 := Oom.fuse_pos _ _ _ _ _ _ q870 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q871
                                                                           have q873 := Oom.fuse_neg _ _ _ _ _ _ q868 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q872
                                                                           have q874 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q446 (Oom.dot (Int.ofNat 1) (Oom.L
                                                                             (2 ^ q5)) Oom.dotZ))) :) _ q865 q873
                                                                           have q875 := Oom.fuse_cancel _ _ _ _ _ _ q500 q446 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q876 := Oom.fuse_both _ _ _ _ _ _ q875 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           have q877 := Oom.fuse_pos _ _ _ _ _ _ q876 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q874)
                                                                           have q878 := Oom.eq_le radixExtra _ (@Eq.refl ℕ (2 ^ shield 20 :))
                                                                           have q879 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ shield 20 :))
                                                                           have q880 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (shield 20)) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _
                                                                             (shield_eq 20)))
                                                                           have q881 := Oom.fuse_cancel _ _ _ _ _ _ q92 (Oom.V (shield 20)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q882 := Oom.fuse_both _ _ _ _ _ _ q881 Oom.dotU (Int.negSucc 19) (Int.ofNat 20) (Int.ofNat 0) rfl
                                                                           have q883 := Oom.fuse_pos _ _ _ _ _ _ q882 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q880
                                                                           have q884 := Oom.fuse_left _ _ _ _ _ _ q86 (Oom.V (shield 20)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q885 := Oom.fuse_cancel _ _ _ _ _ _ q884 (Oom.L (2 ^ shield 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q886 := Oom.fuse_both _ _ _ _ _ _ q885 Oom.dotU (Int.ofNat 0) (Int.ofNat 20) (Int.negSucc 19) (@Eq.refl ℤ (Int.negSucc 19))
                                                                           have q887 := Oom.fuse_neg _ _ _ _ _ _ q886 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q883
                                                                           have q888 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 20)) (Oom.dot (Int.ofNat 1) (Oom.V
                                                                             (shield 20)) Oom.dotZ))) :) _ q879 q887
                                                                           have q889 := Oom.fuse_cancel _ _ _ _ _ _ q92 (Oom.L (2 ^ shield 20) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q890 := Oom.fuse_both _ _ _ _ _ _ q889 Oom.dotU (Int.negSucc 19) (Int.ofNat 20) (Int.ofNat 0) rfl
                                                                           have q891 := Oom.fuse_pos _ _ _ _ _ _ q890 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q888)
                                                                           have q892 := Oom.fuse_left _ _ _ _ _ _ q86 (Oom.L (2 ^ shield 20) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q893 := Oom.fuse_cancel _ _ _ _ _ _ q892 (Oom.L radixExtra) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q894 := Oom.fuse_both _ _ _ _ _ _ q893 Oom.dotU (Int.ofNat 0) (Int.ofNat 20) (Int.negSucc 19) (@Eq.refl ℤ (Int.negSucc 19))
                                                                           have q895 := Oom.fuse_neg _ _ _ _ _ _ q894 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q891
                                                                           have q896 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L radixExtra) (Oom.dot (Int.ofNat 1) (Oom.L
                                                                             (2 ^ shield 20)) Oom.dotZ))) :) _ (Oom.Laws.L_leRow _ _ q878) q895
                                                                           have q897 := Oom.fuse_left _ _ _ _ _ _ q153 q446 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q898 := Oom.fuse_cancel _ _ _ _ _ _ q897 (Oom.L radixExtra) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q899 := Oom.fuse_both _ _ _ _ _ _ q898 Oom.dotU (Int.negSucc 19) (Int.ofNat 20) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q900 := Oom.fuse_pos _ _ _ _ _ _ q899 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q877 (Oom.FM.Forward.toHolds _ _ q896)
                                                                           have q901 := Oom.fuse_neg _ _ _ _ _ _ q864 rfl rfl rfl false false q900
                                                                           have q902 := Oom.FM.Forward.lift2 _ _ _ q860 q901 (@Oom.fuse_neg _ _ _ q432 _ _ (@Oom.fuse_both _ _ _ q430 _ q45 (@Oom.fuse_cancel _ _ _ _ q7 q45 q812 q429 _ _
                                                                             (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 20))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _
                                                                             (@Oom.fuse_pos _ _ _ _ q43 _ q536 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl)
                                                                             (Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor q5))))
                                                                           have q903 := Oom.fuse_cancel _ _ _ _ _ _ q500 q429 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q904 := Oom.fuse_both _ _ _ _ _ _ q903 Oom.dotU (Int.negSucc 19) (Int.ofNat 20) (Int.ofNat 0) rfl
                                                                           have q905 := Oom.fuse_pos _ _ _ _ _ _ q904 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q902)
                                                                           have q906 := Oom.fuse_pos _ _ _ _ _ _ q855 rfl rfl rfl true _ q905 (@Oom.FM.Forward.toHolds _ _ q320)
                                                                           have q907 := Oom.fuse_neg _ _ _ _ _ _ q851 rfl rfl rfl false false q906
                                                                           have q908 := Oom.FM.Forward.lift2 _ _ _ q846 q907 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ q425 _ q342 (@Oom.fuse_cancel _ _ _ _ _ q342 q834 q424 _ _
                                                                             (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 20))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _
                                                                             (@Oom.fuse_pos _ _ _ _ _ _ q616 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (@Oom.fuse_pos _ _ _ _ q43 _ q536 (@Eq.refl Bool true)
                                                                             (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor q5))) q545))
                                                                           have q909 := Oom.fuse_cancel _ _ _ _ _ _ q500 q144 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q910 := Oom.fuse_cancel _ _ _ _ _ _ q909 q424 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q911 := Oom.fuse_both _ _ _ _ _ _ q910 Oom.dotU (Int.negSucc 19) (Int.ofNat 20) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q912 := Oom.fuse_pos _ _ _ _ _ _ q911 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q908)
                                                                           have q913 := Oom.fuse_left _ _ _ _ _ _ q834 q424 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q914 := Oom.fuse_cancel _ _ _ _ _ _ q913 q412 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q915 := Oom.fuse_both _ _ _ _ _ _ q914 Oom.dotU (Int.ofNat 0) (Int.ofNat 20) (Int.negSucc 19) (@Eq.refl ℤ (Int.negSucc 19))
                                                                           have q916 := Oom.fuse_neg _ _ _ _ _ _ q915 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q912
                                                                           have q917 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q412 (Oom.dot (Int.ofNat 1) q424 Oom.dotZ)))) _
                                                                             (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Stage.Q_eq c s))) q916
                                                                           have q918 := Oom.fuse_cancel _ _ _ _ _ _ q909 q412 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q919 := Oom.fuse_both _ _ _ _ _ _ q918 Oom.dotU (Int.negSucc 19) (Int.ofNat 20) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q920 := Oom.fuse_pos _ _ _ _ _ _ q919 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q917)
                                                                           have q921 := Oom.fuse_pos _ _ _ _ _ _ q842 rfl rfl rfl true _ q920 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)))
                                                                           have q922 := Oom.fuse_neg _ _ _ _ _ _ q838 rfl rfl rfl false false q921
                                                                           have q923 := Oom.fuse_both _ _ _ _ _ _ q615 Oom.dotU (Int.negSucc 21) (Int.ofNat 0) (Int.negSucc 21) rfl
                                                                           have q924 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 22)
                                                                           have q925 := Oom.fuse_cancel _ _ _ _ _ _ q924 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q926 := Oom.fuse_both _ _ _ _ _ _ q925 Oom.dotU (Int.negSucc 21) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                           have q927 := Oom.fuse_pos _ _ _ _ _ _ q926 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor q5))
                                                                           have q928 := Oom.fuse_pos _ _ _ _ _ _ q923 rfl rfl rfl true _ q927 q545
                                                                           have q929 := Oom.fuse_cancel _ _ _ _ _ _ q834 q820 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q930 := Oom.fuse_both _ _ _ _ _ _ q929 Oom.dotU (Int.negSucc 0) (Int.ofNat 21) (Int.negSucc 21) (@Eq.refl ℤ (Int.negSucc 21))
                                                                           have q931 := Oom.fuse_neg _ _ _ _ _ _ q930 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q928
                                                                           have q932 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q820 (Oom.dot (Int.ofNat 1) (Oom.L 2) (Oom.dot
                                                                             (Int.ofNat 1) q412 Oom.dotZ))))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q820 Oom.dotZ))) _ (And.left q833) q922 q931
                                                                           have q933 := Oom.fuse_cancel _ _ _ _ _ _ q909 q820 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q934 := Oom.fuse_both _ _ _ _ _ _ q933 Oom.dotU (Int.negSucc 20) (Int.ofNat 21) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q935 := Oom.fuse_pos _ _ _ _ _ _ q934 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q932)
                                                                           have q936 := Oom.fuse_right _ _ _ _ _ _ q86 q98 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q937 := Oom.fuse_left _ _ _ _ _ _ q936 (Oom.L c.r0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q938 := Oom.fuse_cancel _ _ _ _ _ _ q937 q819 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q939 := Oom.fuse_both _ _ _ _ _ _ q938 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q940 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.r0_eq c))
                                                                           have q941 := Oom.fuse_cancel _ _ _ _ _ _ q92 q98 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q942 := Oom.fuse_cancel _ _ _ _ _ _ q941 (Oom.L (2 ^ c.R0) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q943 := Oom.fuse_both _ _ _ _ _ _ q942 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           have q944 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.R0 :))
                                                                           have q945 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R0)) (Oom.dot (Int.ofNat 1) q98 Oom.dotZ)) :) q944
                                                                           have q946 := Oom.fuse_pos _ _ _ _ _ _ q943 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q945
                                                                           have q947 := Oom.fuse_left _ _ _ _ _ _ q936 (Oom.L (2 ^ c.R0) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q948 := Oom.fuse_cancel _ _ _ _ _ _ q947 (Oom.L c.r0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q949 := Oom.fuse_both _ _ _ _ _ _ q948 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q950 := Oom.fuse_neg _ _ _ _ _ _ q949 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q946
                                                                           have q951 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.r0) (Oom.dot (Int.ofNat 1) (Oom.L
                                                                             (2 ^ c.R0)) Oom.dotZ))) :) _ q940 q950
                                                                           have q952 := Oom.fuse_cancel _ _ _ _ _ _ q941 (Oom.L c.r0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q953 := Oom.fuse_both _ _ _ _ _ _ q952 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           have q954 := Oom.fuse_pos _ _ _ _ _ _ q953 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q951)
                                                                           have q955 := Oom.fuse_neg _ _ _ _ _ _ q939 rfl rfl rfl false false q954
                                                                           have q956 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q819 (Oom.dot (Int.ofNat 1) (Oom.L c.r0) Oom.dotZ)))) _
                                                                             (Oom.Laws.L_leRow _ _ (@Layout.M_le c q4)) q955
                                                                           have q957 := Oom.fuse_pos _ _ _ _ _ _ q832 rfl rfl rfl true _ q935 (Oom.FM.Forward.toHolds _ _ q956)
                                                                           have q958 := Oom.fuse_neg _ _ _ _ _ _ q827 rfl rfl rfl false false q957
                                                                           have q959 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000022)
                                                                           have q960 := Oom.fuse_cancel _ _ _ _ _ _ q959 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q961 := Oom.fuse_both _ _ _ _ _ _ q960 Oom.dotU (Int.negSucc 1000000000000000000000000000000000021) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                           have q962 := Oom.fuse_pos _ _ _ _ _ _ q961 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor q5))
                                                                           have q963 := Oom.fuse_left _ _ _ _ _ _ q689 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q964 := Oom.fuse_cancel _ _ _ _ _ _ q963 q58 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                                                                           have q965 := Oom.fuse_both _ _ _ _ _ _ q964 Oom.dotU (Int.negSucc 21) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000021) rfl
                                                                           have q966 := Oom.fuse_pos _ _ _ _ _ _ q965 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q962 q594
                                                                           have q967 := Oom.fuse_right _ _ _ _ _ _ q153 q58 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                                                           have q968 := Oom.fuse_cancel _ _ _ _ _ _ q967 q98 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q969 := Oom.fuse_both _ _ _ _ _ _ q968 Oom.dotU (Int.negSucc 21) (Int.ofNat 0) (Int.negSucc 21) (@Eq.refl ℤ (Int.negSucc 21))
                                                                           have q970 := Oom.fuse_pos _ _ _ _ _ _ q969 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q966 q600
                                                                           have q971 := Oom.fuse_left _ _ _ _ _ _ q153 q98 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q972 := Oom.fuse_cancel _ _ _ _ _ _ q971 q144 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q973 := Oom.fuse_both _ _ _ _ _ _ q972 Oom.dotU (Int.negSucc 21) (Int.ofNat 0) (Int.negSucc 21) (@Eq.refl ℤ (Int.negSucc 21))
                                                                           have q974 := Oom.fuse_pos _ _ _ _ _ _ q973 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q970 q545
                                                                           have q975 := Oom.fuse_cancel _ _ _ _ _ _ q814 q811 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q976 := Oom.fuse_both _ _ _ _ _ _ q975 Oom.dotU (Int.negSucc 0) (Int.ofNat 21) (Int.negSucc 21) (@Eq.refl ℤ (Int.negSucc 21))
                                                                           have q977 := Oom.fuse_neg _ _ _ _ _ _ q976 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q974
                                                                           have q978 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q823 q958 q977)
                                                                           have q979 := Oom.fuse_cancel _ _ _ _ _ _ q808 q811 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q980 := Oom.fuse_both _ _ _ _ _ _ q979 Oom.dotU (Int.negSucc 20) (Int.ofNat 21) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q981 := Oom.fuse_pos _ _ _ _ _ _ q980 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q978
                                                                           have q982 := Oom.fuse_neg _ _ _ _ _ _ q817 rfl rfl rfl false false q981
                                                                           have q983 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q803 (Oom.dot (Int.ofNat 1) q811 Oom.dotZ)))) _
                                                                             (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q982
                                                                           have q984 := Oom.fuse_pos _ _ _ _ _ _ q810 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q983)
                                                                           have q985 := Oom.fuse_neg _ _ _ _ _ _ q806 rfl rfl rfl false false q984
                                                                           have q986 := Oom.fuse_right _ _ _ _ _ _ q760 q98 (Int.ofNat 2) (Int.negSucc 1) rfl
                                                                           have q987 := Oom.fuse_right _ _ _ _ _ _ q986 q144 (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                                           have q988 := Oom.fuse_cancel _ _ _ _ _ _ q987 q756 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q989 := Oom.fuse_both _ _ _ _ _ _ q988 Oom.dotU (Int.negSucc 0) (Int.ofNat 42) (Int.negSucc 42) (@Eq.refl ℤ (Int.negSucc 42))
                                                                           have q990 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1)
                                                                           have q991 := Oom.fuse_left _ _ _ _ _ _ q990 q6 (Int.negSucc 1) (Int.negSucc 1) rfl
                                                                           have q992 := Oom.fuse_left _ _ _ _ _ _ q991 q98 (Int.negSucc 1) (Int.negSucc 1) rfl
                                                                           have q993 := Oom.fuse_cancel _ _ _ _ _ _ q992 q144 (Int.negSucc 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q994 := Oom.fuse_both _ _ _ _ _ _ q993 Oom.dotU (Int.negSucc 42) (Int.ofNat 0) (Int.negSucc 42) rfl
                                                                           have q995 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000) (Int.ofNat 1)
                                                                           have q996 := Oom.fuse_left _ _ _ _ _ _ q995 q6 (Int.negSucc 1) (Int.negSucc 1) rfl
                                                                           have q997 := Oom.fuse_cancel _ _ _ _ _ _ q996 q58 (Int.negSucc 1999999999999999999) (Int.ofNat 1) rfl
                                                                           have q998 := @Eq.refl ℤ (Int.negSucc 2000000000000000000000000000000000042)
                                                                           have q999 := Oom.fuse_both _ _ _ _ _ _ q997 Oom.dotU (Int.negSucc 42) (Int.negSucc 999999999999999999) (Int.negSucc 2000000000000000000000000000000000042) q998
                                                                           have q1000 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 2000000000000000000000000000000000043)
                                                                           have q1001 := Oom.fuse_cancel _ _ _ _ _ _ q1000 q6 (Int.negSucc 1) (Int.ofNat 1) rfl
                                                                           have q1002 := Oom.fuse_both _ _ _ _ _ _ q1001 Oom.dotU (Int.negSucc 2000000000000000000000000000000000042) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                           have q1003 := Oom.fuse_pos _ _ _ _ _ _ q1002 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl)
                                                                             (Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor q5))
                                                                           have q1004 := Oom.fuse_pos _ _ _ _ _ _ q999 rfl rfl rfl true _ q1003 q594
                                                                           have q1005 := Oom.fuse_right _ _ _ _ _ _ q991 q58 (Int.negSucc 999999999999999999) (Int.negSucc 1999999999999999999) rfl
                                                                           have q1006 := Oom.fuse_cancel _ _ _ _ _ _ q1005 q98 (Int.negSucc 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q1007 := Oom.fuse_both _ _ _ _ _ _ q1006 Oom.dotU (Int.negSucc 42) (Int.ofNat 0) (Int.negSucc 42) (@Eq.refl ℤ (Int.negSucc 42))
                                                                           have q1008 := Oom.fuse_pos _ _ _ _ _ _ q1007 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1004 q600
                                                                           have q1009 := Oom.fuse_pos _ _ _ _ _ _ q994 rfl rfl rfl true _ q1008 q545
                                                                           have q1010 := Oom.fuse_neg _ _ _ _ _ _ q989 rfl rfl rfl false false q1009
                                                                           have q1011 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q756 (Oom.dot (Int.ofNat 2) q803 Oom.dotZ))))
                                                                             (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q756 Oom.dotZ))) _ q798 q985 q1010
                                                                           have q1012 := Oom.fuse_pos _ _ _ _ _ _ q774 rfl rfl rfl true _ q797 (Oom.FM.Forward.toHolds _ _ q1011)
                                                                           have q1013 := Oom.fuse_neg _ _ _ _ _ _ q767 rfl rfl rfl false false q1012
                                                                           have q1014 := Oom.fuse_left _ _ _ _ _ _ q991 q58 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q1015 := Oom.fuse_left _ _ _ _ _ _ q1014 q98 (Int.negSucc 1) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                                           have q1016 := Oom.fuse_cancel _ _ _ _ _ _ q1015 q144 (Int.negSucc 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q1017 := Oom.fuse_both _ _ _ _ _ _ q1016 Oom.dotU (Int.negSucc 42) (Int.ofNat 0) (Int.negSucc 42) (@Eq.refl ℤ (Int.negSucc 42))
                                                                           have q1018 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000001) (Int.ofNat 1)
                                                                           have q1019 := Oom.fuse_left _ _ _ _ _ _ q1018 q6 (Int.negSucc 1) (Int.negSucc 1) rfl
                                                                           have q1020 := Oom.fuse_cancel _ _ _ _ _ _ q1019 q58 (Int.negSucc 2000000000000000000) (Int.ofNat 1) rfl
                                                                           have q1021 := @Eq.refl ℤ (Int.negSucc 2000000000000000001000000000000000042)
                                                                           have q1022 := Oom.fuse_both _ _ _ _ _ _ q1020 Oom.dotU (Int.negSucc 42) (Int.negSucc 999999999999999999) (Int.negSucc 2000000000000000001000000000000000042) q1021
                                                                           have q1023 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 2000000000000000001000000000000000043)
                                                                           have q1024 := Oom.fuse_cancel _ _ _ _ _ _ q1023 q6 (Int.negSucc 1) (Int.ofNat 1) rfl
                                                                           have q1025 := Oom.fuse_both _ _ _ _ _ _ q1024 Oom.dotU (Int.negSucc 2000000000000000001000000000000000042) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                           have q1026 := Oom.fuse_pos _ _ _ _ _ _ q1025 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl)
                                                                             (Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor q5))
                                                                           have q1027 := Oom.fuse_pos _ _ _ _ _ _ q1022 rfl rfl rfl true _ q1026 q594
                                                                           have q1028 := Oom.fuse_both _ _ _ _ _ _ q991 q58 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 2000000000000000000) rfl
                                                                           have q1029 := Oom.fuse_cancel _ _ _ _ _ _ q1028 q98 (Int.negSucc 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q1030 := Oom.fuse_both _ _ _ _ _ _ q1029 Oom.dotU (Int.negSucc 42) (Int.ofNat 0) (Int.negSucc 42) (@Eq.refl ℤ (Int.negSucc 42))
                                                                           have q1031 := Oom.fuse_pos _ _ _ _ _ _ q1030 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1027 q600
                                                                           have q1032 := Oom.fuse_pos _ _ _ _ _ _ q1017 rfl rfl rfl true _ q1031 q545
                                                                           have q1033 := Oom.fuse_cancel _ _ _ _ _ _ q763 q738 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q1034 := Oom.fuse_both _ _ _ _ _ _ q1033 Oom.dotU (Int.negSucc 0) (Int.ofNat 42) (Int.negSucc 42) (@Eq.refl ℤ (Int.negSucc 42))
                                                                           have q1035 := Oom.fuse_neg _ _ _ _ _ _ q1034 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1032
                                                                           let q1048 := Oom.dot (Int.ofNat 22) Oom.dotU (Oom.dot (Int.ofNat 1) q58 (Oom.dot (Int.negSucc 8999999999999999996) q6 Oom.dotZ))
                                                                           have q1058 := Oom.fuse_both _ _ _ _ _ _ q65 q6 (Int.negSucc 0) (Int.negSucc 8999999999999999996)
                                                                             (Int.negSucc 1259999999999999999580000000000000000089999999999999999970000000000000000000000000000000000000) rfl
                                                                           have q1059 := Oom.fuse_cancel _ _ _ _ _ _ q1058 q58 (Int.negSucc 140000000000000000000000000000000000009999999999999999999999999999999999999) (Int.ofNat 1)
                                                                             (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q1060 := @Eq.refl ℤ (Int.ofNat 3080000000000000000000000000000000000219999999999999999999999999999999999979)
                                                                           have q1061 := Oom.fuse_both _ _ _ _ _ _ q1059 Oom.dotU (Int.negSucc 20) (Int.ofNat 22)
                                                                             (Int.ofNat 3080000000000000000000000000000000000219999999999999999999999999999999999979) q1060
                                                                           have q1063 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 8999999999999999997999999999999999999) (Int.ofNat 8999999999999999998)
                                                                           have q1064 := Oom.fuse_both _ _ _ _ _ _ q1063 q6 (Int.ofNat 1) (Int.negSucc 8999999999999999996) (Int.negSucc 8999999999999999996999999999999999998) rfl
                                                                           have q1065 := Oom.fuse_cancel _ _ _ _ _ _ q1064 q58 (Int.negSucc 8999999999999999997999999999999999998) (Int.ofNat 1) rfl
                                                                           have q1066 := @Eq.refl ℤ (Int.ofNat 197999999999999999956000000000000000000)
                                                                           have q1067 := Oom.fuse_both _ _ _ _ _ _ q1065 Oom.dotU (Int.ofNat 22) (Int.ofNat 22) (Int.ofNat 22000000000000000000) q1066
                                                                           have q1069 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 139999999999999999999999999999999999999000000000000000000000000000000000000) (Int.ofNat 3)
                                                                           have q1070 := @Eq.refl ℤ (Int.negSucc 1259999999999999999579999999999999999991000000000000000002999999999999999999999999999999999999)
                                                                           have q1071 := Oom.fuse_right _ _ _ _ _ _ q1069 q6 (Int.negSucc 8999999999999999996)
                                                                             (Int.negSucc 419999999999999999859999999999999999997000000000000000000999999999999999999999999999999999999) q1070
                                                                           have q1072 := Oom.fuse_cancel _ _ _ _ _ _ q1071 q58 (Int.negSucc 139999999999999999999999999999999999998999999999999999999999999999999999999) (Int.ofNat 1)
                                                                             (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q1073 := @Eq.refl ℤ (Int.ofNat 3079999999999999999999999999999999999977999999999999999999999999999999999999)
                                                                           have q1074 := Oom.fuse_both _ _ _ _ _ _ q1072 Oom.dotU (Int.negSucc 0) (Int.ofNat 22)
                                                                             (Int.ofNat 1026666666666666666666666666666666666659333333333333333333333333333333333333) q1073
                                                                           have q1077 := fun (q1047 : Oom.Miss false q10 → Oom.Miss true q1048 → Oom.Miss false q11 → False) (q1049 : Oom.Miss false (Oom.dot (Int.negSucc 20) Oom.dotU (Oom.dot
                                                                             (Int.negSucc 140000000000000000000000000000000000009999999999999999999999999999999999999) q58 q45)) → Oom.Miss true (Oom.dot (Int.ofNat 22) Oom.dotU (Oom.dot
                                                                             (Int.negSucc 8999999999999999997999999999999999998) q58 q7)) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                                             (Int.negSucc 139999999999999999999999999999999999998999999999999999999999999999999999999) q58 Oom.dotZ)) → False) (q1050 : Oom.Miss false q10)
                                                                             (q1051 : Oom.Miss false q11) (q1052 : Oom.Miss true (Oom.dot (Int.ofNat 3080000000000000000000000000000000000219999999999999999999999999999999999979) Oom.dotU
                                                                             (Oom.dot (Int.negSucc 1259999999999999999580000000000000000089999999999999999970000000000000000000000000000000000000) q6 Oom.dotZ))) (q1053 : Oom.Miss true
                                                                             (Oom.dot (Int.ofNat 22000000000000000000) Oom.dotU (Oom.dot (Int.negSucc 8999999999999999996999999999999999998) q6 Oom.dotZ))) (q1054 : Oom.Miss true (Oom.dot
                                                                             (Int.ofNat 1026666666666666666666666666666666666659333333333333333333333333333333333333) Oom.dotU (Oom.dot
                                                                             (Int.negSucc 419999999999999999859999999999999999997000000000000000000999999999999999999999999999999999999) q6 Oom.dotZ))) => have q1056 := (fun
                                                                             (q1055 : Oom.Miss true q1048) => q1047 q1050 q1055 q1051 :); have q1076 := (fun (q1057 : Oom.Holds true q1048) => have q1062 := (Oom.fuse_pos _ _ _ _ _ _ q1061
                                                                             (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1052 q1057 :);
                                                                             have q1068 := (Oom.fuse_pos _ _ _ _ _ _ q1067 rfl rfl rfl true _ q1053 q1057 :); have q1075 := (Oom.fuse_pos _ _ _ _ _ _ q1074 rfl rfl rfl false _ q1054 q1057 :);
                                                                             (q1049 q1062 q1068 q1075 :) :); (Oom.pivot _ _ q1056 q1076 :)
                                                                           let q1079 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q98 q45)
                                                                           have q1087 := Oom.fuse_both _ _ _ _ _ _ q108 q6 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 140000000000000000000000000000000000010000000000000000000) rfl
                                                                           have q1088 := Oom.fuse_cancel _ _ _ _ _ _ q1087 q98 (Int.negSucc 140000000000000000000000000000000000009999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q1089 := Oom.fuse_both _ _ _ _ _ _ q1088 Oom.dotU (Int.negSucc 20) (Int.ofNat 0) (Int.negSucc 20) (@Eq.refl ℤ (Int.negSucc 20))
                                                                           have q1091 := Oom.fuse_both _ _ _ _ _ _ q115 q6 (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 8999999999999999996) rfl
                                                                           have q1092 := Oom.fuse_left _ _ _ _ _ _ q1091 q58 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q1093 := Oom.fuse_cancel _ _ _ _ _ _ q1092 q98 (Int.negSucc 8999999999999999997) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q1094 := Oom.fuse_both _ _ _ _ _ _ q1093 Oom.dotU (Int.ofNat 22) (Int.ofNat 0) (Int.ofNat 22) (@Eq.refl ℤ (Int.ofNat 22))
                                                                           have q1096 := Oom.fuse_right _ _ _ _ _ _ q121 q6 (Int.negSucc 0) (Int.negSucc 139999999999999999999999999999999999998999999999999999999) rfl
                                                                           have q1097 := Oom.fuse_cancel _ _ _ _ _ _ q1096 q98 (Int.negSucc 139999999999999999999999999999999999998999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q1098 := Oom.fuse_both _ _ _ _ _ _ q1097 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                           have q1101 := fun (q1078 : Oom.Miss false q1079 → False) (q1080 : Oom.Miss false (Oom.dot (Int.negSucc 20) Oom.dotU (Oom.dot
                                                                             (Int.negSucc 140000000000000000000000000000000000009999999999999999999) q98 q45)) → Oom.Miss true q102 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                                             (Int.negSucc 139999999999999999999999999999999999998999999999999999999) q98 Oom.dotZ)) → False) (q1081 : Oom.Miss false q10) (q1082 : Oom.Miss true q1048)
                                                                             (q1083 : Oom.Miss false q11) => have q1085 := (fun (q1084 : Oom.Miss false q1079) => q1078 q1084 :); have q1100 := (fun (q1086 : Oom.Holds false q1079) =>
                                                                             have q1090 := (Oom.fuse_pos _ _ _ _ _ _ q1089 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1081 q1086 :);
                                                                             have q1095 := (Oom.fuse_pos _ _ _ _ _ _ q1094 rfl rfl rfl true _ q1082 q1086 :); have q1099 := (Oom.fuse_pos _ _ _ _ _ _ q1098 (@Eq.refl Bool true)
                                                                             (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1083 q1086 :); (q1080 q1090 q1095 q1099 :) :); (Oom.pivot _ _ q1085 q1100 :)
                                                                           let q1103 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.r0) (Oom.dot (Int.ofNat 1) q98 Oom.dotZ))
                                                                           have q1109 := Oom.fuse_right _ _ _ _ _ _ q153 q98 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q1110 := Oom.fuse_cancel _ _ _ _ _ _ q1109 (Oom.L c.r0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q1111 := Oom.fuse_both _ _ _ _ _ _ q1110 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q1114 := fun (q1102 : Oom.Miss false q1103 → False) (q1104 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.r0) q45)) → False)
                                                                             (q1105 : Oom.Miss false q1079) => have q1107 := (fun (q1106 : Oom.Miss false q1103) => q1102 q1106 :); have q1113 := (fun (q1108 : Oom.Holds false q1103) =>
                                                                             have q1112 := (Oom.fuse_pos _ _ _ _ _ _ q1111 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1105 q1108 :); (q1104 q1112 :) :);
                                                                             (Oom.pivot _ _ q1107 q1113 :)
                                                                           let q1116 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q446 q45)
                                                                           have q1122 := Oom.fuse_left _ _ _ _ _ _ q377 (Oom.L c.r0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q1123 := Oom.fuse_cancel _ _ _ _ _ _ q1122 q446 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q1124 := Oom.fuse_both _ _ _ _ _ _ q1123 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q1127 := fun (q1115 : Oom.Miss false q1116 → False) (q1117 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q446 (Oom.dot (Int.ofNat 1)
                                                                             (Oom.L c.r0) Oom.dotZ))) → False) (q1118 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.r0) q45))) => have q1120 := (fun
                                                                             (q1119 : Oom.Miss false q1116) => q1115 q1119 :); have q1126 := (fun (q1121 : Oom.Holds false q1116) => have q1125 := (Oom.fuse_pos _ _ _ _ _ _ q1124
                                                                             (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1118 q1121 :); (q1117 q1125 :) :); (Oom.pivot _ _ q1120 q1126 :)
                                                                           have q1128 := Oom.combine _ _ _ q1127 (Oom.FM.Forward.lift1 _ _ q458 q466) (Oom.Laws.L_leRow _ _ (@Layout.factor_le c q4))
                                                                           have q1131 := fun (q1 : Nat.lt (Stage.L s * slack s) (c.k * q2)) => have q1038 := (fun (q1036 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                                             (Int.ofNat 1) q738 (Oom.dot (Int.negSucc 0) q715 Oom.dotZ)))) => And.left (@Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _
                                                                             (@Oom.Order.step _ _ q715 q738 _ _ rfl) q1036) :); have q1039 := (Oom.combine _ _ _ q754 (Oom.FM.Forward.lift2 _ _ _ q759 q1013 q1035) q1038 :);
                                                                             have q1040 := (Oom.combine _ _ _ q649 (Oom.FM.Forward.lift1 _ _ q654 q713) (Oom.combine _ _ _ q731 q736 q1039) :); have q1041 := (Oom.combine _ _ _ q393
                                                                             (Oom.FM.Forward.lift1 _ _ q398 q622) q1040 :); have q1042 := (Oom.combine _ _ _ q365 (Oom.FM.Forward.lift1 _ _ q186 q196) q1041 :);
                                                                             have q1043 := (Oom.combine _ _ _ q166 q323 (Oom.combine _ _ _ q339 q1042 q322) :); have q1044 := (Oom.combine _ _ _ q129
                                                                             (Oom.FM.Forward.lift1 _ _ q132 q142) q1043 :); have q1045 := (Oom.combine _ _ _ q82 (Oom.FM.Forward.lift1 _ _ q85 q96) q1044 :);
                                                                             have q1046 := (Oom.combine _ _ _ q56 (Oom.Laws.V_floor q5) q1045 :); have q1129 := (Oom.combine _ _ _ q1101 (Oom.combine _ _ _ q1114 q951 q1128) q1043 :);
                                                                             (Oom.combine _ _ _ q41 q1046 (Oom.combine _ _ _ q1077 q1129 q1044) :)
                                                                           exact Nat.le_of_not_gt q1131)
  nlinarith only [sq, far, budget, Nat.cast_nonneg (α := ℝ) x,
    Nat.cast_nonneg (α := ℝ) (slack s)]

lemma friend_bound (l : Line s) :
    dist (s.terminal (friend l)) (center l.1) ≤ s.L - (X l : ℝ) + slack s :=
  reach _ _ _ (X_le _) rfl (fun _ _ => center_le _ _)

lemma other_bound (l : Line s) :
    dist (s.terminal (other l)) (edge l (Fin.last s.Q)) ≤
      s.L - (radius s : ℝ) + slack s := by
  apply reach _ _ _ le_rfl
  · simp [edge, other, radius]
  · intro i hi
    change i ≠ l.2 at hi
    simpa [edge, hi] using center_le l.1 i

end Splice
end OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble
