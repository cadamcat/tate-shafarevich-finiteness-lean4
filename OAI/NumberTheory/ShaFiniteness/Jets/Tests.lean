-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.ShaFiniteness.Jets.Calibration
public import OAI.NumberTheory.ShaFiniteness.Jets.Copy

/-!
## Constructing the archimedean test kit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Jet Classical

variable {K : Amb} {E : Geo} {u : Param} {d j k : ℕ} {P : Pt}

namespace Packet

variable [NeZero d] {H : Packet E d j} (m : ℕ) [NeZero m]

lemma Based.test (h : H.Based K) (hp : P ∈ Defined E K) (x y : Leaf d j k) :
    H.test P m k x y ∈ K := by
  rw [Packet.test, Matrix.smul_apply, smul_eq_mul]
  exact mul_mem (pow_mem (natCast_mem _ _) _)
    (flat_mem (h.transfer ((Chart.based_scaled m hp).jet k)) x y)

lemma test_unit (h : H.Safe P) : IsUnit (H.test P m k) := by
  rw [test, Algebra.smul_def]
  exact ((isUnit_iff_ne_zero.mpr (pow_ne_zero j (NeZero.ne (m:ℂ)))).map _).mul
    ((H.transfer_unit h _).map _)

lemma test_one (H : Packet E d j) (P) (x y) :
    H.test P m 1 (x,0) (y,0) = (m:ℂ)^j * H.center P x y := by
  rw [test, Matrix.smul_apply, smul_eq_mul, flat_coeff, if_pos le_rfl]
  simp only [show Jet.diff (0 : Fin 1) (0:Fin 1).val = 0 by exact Subsingleton.elim .., transfer_zero_coeff]

end Packet

namespace Caliber

variable [NumberField K] [IsGalois ℚ K] (c : Caliber E u) (A : Arena E u K)

private def family (P : Pt) (d j k : ℕ) : Matrix (Leaf d j k) (Leaf d j k) K :=
  if h : d ∣ u.D ∧ Dyad j then
    haveI : NeZero d := ⟨(Nat.pos_of_dvd_of_pos h.1 u.D_pos).ne'⟩
    copy K (((reference A h.1).packet h.2).test P c.m k)
  else 0

section

variable [NeZero d] (hd : d ∣ u.D) (hj : Dyad j)

private lemma copy_family (hp : P ∈ grid u.D) :
    Copy (c.family A P d j k) (((reference A hd).packet hj).test P c.m k) := by
  rw [family,dif_pos (And.intro hd hj)]
  exact copy_of_mem (((reference A hd).based hj).test c.m (A.grid_le hp))

include hd hj

private lemma rank (hp : P ∈ grid u.D) :
    (c.family A P d j k).rank = Fintype.card (Leaf d j k) := by
  rw [(c.copy_family A hd hj hp).rank]
  exact Matrix.rank_of_isUnit _ (Packet.test_unit c.m (((reference A hd).site_grid hp).safe hj))

private lemma integral (hp : P ∈ grid u.D) (x y : Leaf d j k) :
    IsIntegral ℤ (c.family A P d j k x y) := by
  apply integral_fin
  intro p e
  rw [c.copy_family A hd hj hp x y]
  exact c.fin_bound A hd hj hp e x y

private lemma tri (hp : P ∈ grid u.D) (x y : Leaf d j k)
    (hne : y.2 < x.2) : c.family A P d j k x y = 0 :=
  Subtype.ext ((c.copy_family A hd hj hp x y).trans (Packet.test_tri _ _ _ _ _ hne))

set_option maxHeartbeats 4000000 in
private lemma bound (hp : P ∈ grid u.D) (x y : Leaf d j k) (v : Arch K) :
    ‖v (c.family A P d j k x y)‖ ≤
      Real.exp (((j:ℝ) + y.2.val - x.2.val) * u.L^2) := by
  rcases lt_or_ge y.2 x.2 with h|h
  · rw [c.tri A hd hj hp x y h, map_zero,norm_zero]
    exact (Real.exp_pos _).le
  obtain ⟨e,he⟩ := extendInfinite v
  rw [← he, c.copy_family A hd hj hp x y]
  exact (c.arch_bound A hd hj hp e x y).trans (Real.exp_le_exp.mpr
    (by (set_option backward.isDefEq.respectTransparency false in
         let q2 : ℝ := Nat.cast y.2.val
         let q3 := Nat.cast j + q2
         let q4 : ℝ := Nat.cast x.2.val
         let q5 := q3 - q4
         let q6 := OfScientific.ofScientific 1 false 21 * q5 * Param.L u
         let q7 := Real.log (Nat.cast (Param.r u))
         let q8 := HeckeWeil.Money.NormLemma.qp 99 0 * q7
         let q9 := Real.log q8
         let q10 := q8 ^ 2
         let q11 := Real.log q10
         let q12 := HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 1638400 q11
         have q13 := HeckeWeil.Money.payLeft _ _ _ q12 _ (HeckeWeil.Money.payLeaf 0 3276800 q9)
         let q14 := -q4
         let q15 := q3 + q14
         let q16 := Real.log (q10 * q15)
         let q17 := HeckeWeil.Money.scale 1638400 q16
         let q18 := Real.log q15
         let q19 := q7 * q15
         let q20 := HeckeWeil.Money.scale 1638400 (Real.log q19)
         let q21 := HeckeWeil.Money.scale 1638400 q18 + q20
         let q22 := q17 + q21
         let q23 := Real.log q7
         let q24 := HeckeWeil.Money.scale 3276800 q23
         let q25 := HeckeWeil.Money.scale 6553600 (Real.log 1) + q24
         let q26 := HeckeWeil.Money.scale 163839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999260538163600 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q25
         let q27 := HeckeWeil.Money.scale 113573887999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999487400512052 1 + HeckeWeil.Money.scale 1638400
           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q26
         have q28 := HeckeWeil.Money.payRight _ _ _ q27 _ (HeckeWeil.Money.payLeft _ _ _ q22 _ q13)
         let q29 := HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0 * q19
         let q30 := Real.log q29
         let q31 := HeckeWeil.Money.scale 1638400 q30
         let q32 := q31 + (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0)) + HeckeWeil.Money.scale 1638400 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
         let q33 : ℝ := Nat.cast u.t
         let q34 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q33
         let q35 := HeckeWeil.Money.scale 1638400 (Real.log q34)
         let q36 := HeckeWeil.Money.scale 1638400 (Real.log q33) + HeckeWeil.Money.scale 1638400 (Real.log (Real.exp
           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
         let q37 := q35 + q36
         let q38 := q32 + q37
         let q39 := q38 + (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) + (HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 1638400
           (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) + (HeckeWeil.Money.scale 4915200 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0)) + (HeckeWeil.Money.scale 37683200 (Real.log
           (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
         let q40 := HeckeWeil.Money.scale 0 q9
         let q41 := HeckeWeil.Money.scale 3276800 q9
         let q42 := q41 + q12
         let q43 := q42 + q22
         let q44 := q27 + q43 + q39
         have q45 := HeckeWeil.Money.payScale 1638400 2 (q27 + (q40 + q12 + q22) + q39) q44 q9 (HeckeWeil.Money.payLeft _ _ _ q39 _ q28)
         have q46 := HeckeWeil.Money.payLeft _ _ _ q22 _ (@HeckeWeil.Money.payRight 1638400 q12 _ q40 q11 (@HeckeWeil.Money.payRight 1638400 _ _ _ q11 (@HeckeWeil.Money.payLeaf 1638400 1638400 q11)))
         have q47 := HeckeWeil.Money.payLeft _ _ _ q39 _ (HeckeWeil.Money.payRight _ _ _ q27 _ q46)
         have q48 := HeckeWeil.Money.payLe _ _ _ _ _ _ q45 q47 (@HeckeWeil.Money.flipEq q11 _ (@HeckeWeil.Money.DB.powLog q8 2))
         have q49 := HeckeWeil.Money.payLeaf 113557503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999487400512052 16384000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
         have q50 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q49
         let q51 := HeckeWeil.Money.scale 3276800 q11
         let q52 := HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q51
         let q53 := q40 + q52 + q22
         have q54 := HeckeWeil.Money.payLeft _ _ _ q53 _ (HeckeWeil.Money.payLeft _ _ _ q26 _ q50)
         let q55 := HeckeWeil.Money.scale 113557503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999487400512052 1 + HeckeWeil.Money.scale 1638400
           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q26 + q53
         let q56 := q55 + q39
         have q57 := HeckeWeil.Money.payScale 1638400 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q56 (q27 + q53 + q39) 1 (HeckeWeil.Money.payLeft _ _ _ q39 _ q54)
         have q58 := HeckeWeil.Money.payLeaf 1638400 1638400 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
         have q59 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 113557503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999487400512052 1) _ q58
         have q60 := HeckeWeil.Money.payLeft _ _ _ q53 _ (HeckeWeil.Money.payLeft _ _ _ q26 _ q59)
         have q61 := HeckeWeil.Money.payScale 1638400 1 q56 (HeckeWeil.Money.scale 113557503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999487400512052 1 + HeckeWeil.Money.scale 3276800
           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q26 + q53 + q39)
           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q39 _ q60)
         have q62 := HeckeWeil.Money.payLe _ _ _ _ _ _ q57 q61 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
         have q63 := HeckeWeil.Money.payRight _ _ _ q32 _ (@HeckeWeil.Money.payRight 1638400 q36 _ q35 _ (@HeckeWeil.Money.payRight 1638400 _ _ _ _ (@HeckeWeil.Money.payLeaf 1638400 1638400 _)))
         have q64 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) + (HeckeWeil.Money.scale 3276800 (Real.log
           (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) + (HeckeWeil.Money.scale 4915200 (Real.log
           (HeckeWeil.Money.NormLemma.qp 78124 0)) + (HeckeWeil.Money.scale 37683200 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q63
         have q65 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q39 _ q60) (HeckeWeil.Money.payRight _ _ _ q55 _ q64) (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
         have q66 := HeckeWeil.Money.payLeaf 4915200 1638400 (Real.log 1)
         have q67 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999260538163600 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
           (HeckeWeil.Money.payLeft _ _ _ q24 _ q66)
         have q68 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 113557503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999487400512052 1 + HeckeWeil.Money.scale 1638400
           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q67
         let q69 := q35 + (HeckeWeil.Money.scale 1638400 (Real.log q33) + HeckeWeil.Money.scale 3276800 (Real.log (Real.exp
           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
         have q70 := HeckeWeil.Money.payLeft _ _ _ (q32 + q69 + (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) + (HeckeWeil.Money.scale 3276800 (Real.log
           (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) + (HeckeWeil.Money.scale 4915200 (Real.log
           (HeckeWeil.Money.NormLemma.qp 78124 0)) + (HeckeWeil.Money.scale 37683200 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) _
           (HeckeWeil.Money.payLeft _ _ _ q53 _ q68)
         have q71 := HeckeWeil.Money.payLe _ _ _ _ _ _ q70 (@HeckeWeil.Money.payZero 1638400 _) (HeckeWeil.Money.weakenEq _ _ Real.log_one)
         have q72 := HeckeWeil.Money.payLeaf 0 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0))
         have q73 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q72
         have q74 := HeckeWeil.Money.payLeft _ _ _ q69 _ (HeckeWeil.Money.payRight _ _ _ q31 _ q73)
         have q75 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) + (HeckeWeil.Money.scale 3276800 (Real.log
           (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) + (HeckeWeil.Money.scale 4915200 (Real.log
           (HeckeWeil.Money.NormLemma.qp 78124 0)) + (HeckeWeil.Money.scale 37683200 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q74
         let q76 := HeckeWeil.Money.scale 4915200 (Real.log 1) + q24
         let q77 := HeckeWeil.Money.scale 113557503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999487400512052 1 + HeckeWeil.Money.scale 1638400
           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 163839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999260538163600
           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q76) + q53
         have q78 := HeckeWeil.Money.payLeaf 1638400 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0))
         have q79 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) _ q78
         have q80 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4915200 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0)) + (HeckeWeil.Money.scale 37683200 (Real.log
           (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q79
         let q81 := q31 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0)) + HeckeWeil.Money.scale 1638400 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) + q69
         have q82 := HeckeWeil.Money.payRight _ _ _ q77 _ (HeckeWeil.Money.payRight _ _ _ q81 _ q80)
         let q83 := q81 + (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) + (HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 1638400
           (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) + (HeckeWeil.Money.scale 4915200 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0)) + (HeckeWeil.Money.scale 37683200 (Real.log
           (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
         let q84 := q81 + (HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) + (HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 1638400
           (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) + (HeckeWeil.Money.scale 4915200 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0)) + (HeckeWeil.Money.scale 37683200 (Real.log
           (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
         let q85 := q77 + q84
         have q86 := HeckeWeil.Money.payScale 1638400 1 (q77 + q83) q85 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) q82
         have q87 := HeckeWeil.Money.payLeaf 1638400 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))
         have q88 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0))) _ q87
         have q89 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0))) _ q88
         have q90 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4915200 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0)) + (HeckeWeil.Money.scale 37683200 (Real.log
           (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q89
         have q91 := HeckeWeil.Money.payRight _ _ _ q77 _ (HeckeWeil.Money.payRight _ _ _ q81 _ q90)
         have q92 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q77 _ q75) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q86 q91) (@HeckeWeil.Money.weakenEq _ _
           (@HeckeWeil.Money.LogConst.splitLog 99999999999999999999999 11920928955078124 1 8388607 rfl))
         have q93 := HeckeWeil.Money.stepLL _ _ _ q65 (HeckeWeil.Money.stepLL _ _ _ q71 q92)
         have q94 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q48 q62) q93
         have q95 := HeckeWeil.Money.payLeaf 163839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999260538163600 37683200 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
         have q96 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 113557503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999487400512052 1 + HeckeWeil.Money.scale 1638400
           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q76 _ q95)
         have q97 := HeckeWeil.Money.payLeft _ _ _ q84 _ (HeckeWeil.Money.payLeft _ _ _ q53 _ q96)
         have q98 := HeckeWeil.Money.payScale 1638400 23 q85 (HeckeWeil.Money.scale 113557503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999487400512052 1 + HeckeWeil.Money.scale 1638400
           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 163839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999260575846800
           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q76) + q53 + q84) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q97
         have q99 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999260575846800 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
           (HeckeWeil.Money.payLeft _ _ _ q24 _ q66)
         have q100 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 113557503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999487400512052 1 + HeckeWeil.Money.scale 1638400
           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q99
         have q101 := HeckeWeil.Money.payLeft _ _ _ q84 _ (HeckeWeil.Money.payLeft _ _ _ q53 _ q100)
         have q102 := HeckeWeil.Money.payLe _ _ _ _ _ _ q91 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q98 q101) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 8388607 1 23 0 rfl))
         have q103 := HeckeWeil.Money.payLeaf 3276800 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0))
         have q104 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) _ q103
         have q105 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0))) _ q104
         have q106 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4915200 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0)) + (HeckeWeil.Money.scale 37683200 (Real.log
           (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q105
         let q107 := HeckeWeil.Money.scale 113557503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999487400512052 1 + HeckeWeil.Money.scale 1638400
           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 163839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999260575846800
           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q25) + q53
         have q108 := HeckeWeil.Money.payRight _ _ _ q107 _ (HeckeWeil.Money.payRight _ _ _ q81 _ q106)
         have q109 := HeckeWeil.Money.payScale 1638400 2 (q107 + q83) (q107 + (q81 + (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) + (HeckeWeil.Money.scale 6553600 (Real.log
           (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) + (HeckeWeil.Money.scale 4915200 (Real.log
           (HeckeWeil.Money.NormLemma.qp 78124 0)) + (HeckeWeil.Money.scale 37683200 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log
           (HeckeWeil.Money.NormLemma.qp 390624 0)) q108
         have q110 := HeckeWeil.Money.payLeaf 4915200 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0))
         have q111 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 37683200 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q110
         have q112 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) + (HeckeWeil.Money.scale 6553600 (Real.log
           (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)))) _ q111
         have q113 := HeckeWeil.Money.payRight _ _ _ q107 _ (HeckeWeil.Money.payRight _ _ _ q81 _ q112)
         have q114 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1638400 q83 q84 _ _ (HeckeWeil.Money.payRight _ _ _ q81 _ q80)) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q109 q113) (@HeckeWeil.Money.weakenEq _ _
           (@HeckeWeil.Money.LogConst.splitLog 11920928955078124 390624 2 78124 rfl))
         have q115 := HeckeWeil.Money.payLeaf 6553600 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0))
         have q116 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 37683200 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q115
         have q117 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) + (HeckeWeil.Money.scale 3276800 (Real.log
           (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)))) _ q116
         have q118 := HeckeWeil.Money.payRight _ _ _ q107 _ (HeckeWeil.Money.payRight _ _ _ q81 _ q117)
         have q119 := HeckeWeil.Money.payScale 3276800 1 (q107 + (q81 + (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) + (HeckeWeil.Money.scale 3276800 (Real.log
           (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) + (HeckeWeil.Money.scale 6553600 (Real.log
           (HeckeWeil.Money.NormLemma.qp 78124 0)) + (HeckeWeil.Money.scale 37683200 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))))
           (q107 + (q81 + (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) + (HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 1638400
           (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) + (HeckeWeil.Money.scale 9830400 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0)) + (HeckeWeil.Money.scale 37683200 (Real.log
           (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0)) q118
         have q120 := HeckeWeil.Money.payLeaf 37683200 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
         have q121 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q120
         have q122 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9830400 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0))) _ q121
         have q123 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) + (HeckeWeil.Money.scale 3276800 (Real.log
           (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)))) _ q122
         have q124 := HeckeWeil.Money.payRight _ _ _ q107 _ (HeckeWeil.Money.payRight _ _ _ q81 _ q123)
         have q125 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 3276800 _ _ q107 _ (@HeckeWeil.Money.payRight 3276800 _ _ q81 _ (@HeckeWeil.Money.payLeft 3276800 _ _ _ _ q105)))
           (HeckeWeil.Money.payPlus _ _ _ _ _ _ q119 q124) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 390624 78124 1 4 rfl))
         have q126 := HeckeWeil.Money.stepLL _ _ _ q102 (HeckeWeil.Money.stepLL _ _ _ q114 q125)
         have q127 := HeckeWeil.Money.payLeaf 4915200 4915200 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0))
         have q128 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q127
         have q129 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) + (HeckeWeil.Money.scale 3276800 (Real.log
           (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)))) _ q128
         have q130 := HeckeWeil.Money.payRight _ _ _ q107 _ (HeckeWeil.Money.payRight _ _ _ q81 _ q129)
         have q131 := HeckeWeil.Money.payLeaf 40960000 34406400 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
         have q132 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q131
         have q133 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4915200 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0))) _ q132
         have q134 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) + (HeckeWeil.Money.scale 3276800 (Real.log
           (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)))) _ q133
         have q135 := HeckeWeil.Money.payRight _ _ _ q107 _ (HeckeWeil.Money.payRight _ _ _ q81 _ q134)
         let q136 := q81 + (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) + (HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 1638400
           (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) + (HeckeWeil.Money.scale 4915200 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0)) + (HeckeWeil.Money.scale 75366400 (Real.log
           (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
         have q137 := HeckeWeil.Money.payScale 4915200 7 (q107 + (q81 + (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) + (HeckeWeil.Money.scale 3276800 (Real.log
           (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) + (HeckeWeil.Money.scale 4915200 (Real.log
           (HeckeWeil.Money.NormLemma.qp 78124 0)) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (q107 + q136) (Real.log
           (HeckeWeil.Money.NormLemma.qp 4 0)) q135
         have q138 := HeckeWeil.Money.payLeaf 6553600 4915200 (Real.log 1)
         have q139 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999260575846800 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
           (HeckeWeil.Money.payLeft _ _ _ q24 _ q138)
         have q140 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 113557503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999487400512052 1 + HeckeWeil.Money.scale 1638400
           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q139
         have q141 := HeckeWeil.Money.payLeft _ _ _ q136 _ (HeckeWeil.Money.payLeft _ _ _ q53 _ q140)
         have q142 := HeckeWeil.Money.payLe _ _ _ _ _ _ q130 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q137 q141) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 78124 4 7 0 rfl))
         have q143 := HeckeWeil.Money.payLeaf 68812800 6553600 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
         have q144 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q143
         have q145 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4915200 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0))) _ q144
         have q146 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) + (HeckeWeil.Money.scale 3276800 (Real.log
           (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)))) _ q145
         let q147 := HeckeWeil.Money.scale 113557503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999487400512052 1 + HeckeWeil.Money.scale 1638400
           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 163839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999260575846800
           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 11468800 (Real.log 1) + q24))
         let q148 := q147 + q53
         have q149 := HeckeWeil.Money.payRight _ _ _ q148 _ (HeckeWeil.Money.payRight _ _ _ q81 _ q146)
         let q150 := q81 + (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) + (HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 1638400
           (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) + (HeckeWeil.Money.scale 4915200 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0)) + (HeckeWeil.Money.scale 68812800 (Real.log
           (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
         have q151 := HeckeWeil.Money.payScale 3276800 2 (q148 + q150) (q148 + (q81 + (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) + (HeckeWeil.Money.scale 3276800 (Real.log
           (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) + (HeckeWeil.Money.scale 4915200 (Real.log
           (HeckeWeil.Money.NormLemma.qp 78124 0)) + (HeckeWeil.Money.scale 75366400 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log
           (HeckeWeil.Money.NormLemma.qp 4 0)) q149
         have q152 := HeckeWeil.Money.payLeaf 0 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
         have q153 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 75366400 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q152
         have q154 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4915200 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0))) _ q153
         have q155 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) + (HeckeWeil.Money.scale 3276800 (Real.log
           (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)))) _ q154
         have q156 := HeckeWeil.Money.payRight _ _ _ q148 _ (HeckeWeil.Money.payRight _ _ _ q81 _ q155)
         have q157 := HeckeWeil.Money.payLeft _ _ _ q22 _ (@HeckeWeil.Money.payRight 3276800 q52 _ q40 _ (@HeckeWeil.Money.payLeft 3276800 _ _ q51 _ (@HeckeWeil.Money.payLeaf 3276800 3276800 _)))
         have q158 := HeckeWeil.Money.payLeft _ _ _ q150 _ (HeckeWeil.Money.payRight _ _ _ q147 _ q157)
         have q159 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q151 q156) q158 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 4 2 3 rfl))
         have q160 := HeckeWeil.Money.payLeaf 163839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999260569293200 6553600 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
         let q161 := HeckeWeil.Money.scale 8192000 (Real.log 1) + q24
         have q162 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 113557503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999487400512052 1 + HeckeWeil.Money.scale 1638400
           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q161 _ q160)
         let q163 := q40 + (HeckeWeil.Money.scale 6553600 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q51)
         let q164 := q163 + q22
         have q165 := HeckeWeil.Money.payLeft _ _ _ q150 _ (HeckeWeil.Money.payLeft _ _ _ q164 _ q162)
         let q166 := HeckeWeil.Money.scale 113557503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999487400512052 1 + HeckeWeil.Money.scale 1638400
           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 163839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999260569293200
           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q161)
         let q167 := q166 + q164
         have q168 := HeckeWeil.Money.payScale 3276800 2 (q167 + q150) (HeckeWeil.Money.scale 113557503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999487400512052 1 + HeckeWeil.Money.scale 1638400
           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 163839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999260575846800
           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q161) + q164 + q150) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q165
         have q169 := HeckeWeil.Money.payLeaf 8192000 3276800 (Real.log 1)
         have q170 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999260575846800 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
           (HeckeWeil.Money.payLeft _ _ _ q24 _ q169)
         have q171 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 113557503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999487400512052 1 + HeckeWeil.Money.scale 1638400
           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q170
         have q172 := HeckeWeil.Money.payLeft _ _ _ q150 _ (HeckeWeil.Money.payLeft _ _ _ q164 _ q171)
         have q173 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 68812800 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q152
         have q174 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4915200 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0))) _ q173
         have q175 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) + (HeckeWeil.Money.scale 3276800 (Real.log
           (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)))) _ q174
         have q176 := HeckeWeil.Money.payRight _ _ _ q167 _ (HeckeWeil.Money.payRight _ _ _ q81 _ q175)
         have q177 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q168 q172) q176 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
         have q178 := HeckeWeil.Money.stepLL _ _ _ q142 (HeckeWeil.Money.stepLL _ _ _ q159 q177)
         have q179 := HeckeWeil.Money.stepLL _ _ _ q94 (HeckeWeil.Money.stepLL _ _ _ q126 q178)
         have q180 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0)) + HeckeWeil.Money.scale 1638400 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _
           (HeckeWeil.Money.payLeaf 0 1638400 q30)
         have q181 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) + (HeckeWeil.Money.scale 3276800 (Real.log
           (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) + (HeckeWeil.Money.scale 4915200 (Real.log
           (HeckeWeil.Money.NormLemma.qp 78124 0)) + (HeckeWeil.Money.scale 68812800 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
           (HeckeWeil.Money.payLeft _ _ _ q69 _ q180)
         let q182 := HeckeWeil.Money.scale 0 q30
         have q183 := HeckeWeil.Money.payLeft _ _ _ q69 _ (HeckeWeil.Money.payRight _ _ _ q182 _ q73)
         have q184 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) + (HeckeWeil.Money.scale 3276800 (Real.log
           (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) + (HeckeWeil.Money.scale 4915200 (Real.log
           (HeckeWeil.Money.NormLemma.qp 78124 0)) + (HeckeWeil.Money.scale 68812800 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q183
         have q185 := HeckeWeil.Money.payRight _ _ _ q163 _ (@HeckeWeil.Money.payRight 1638400 q21 _ q17 _ (@HeckeWeil.Money.payRight 1638400 q20 _ _ _ (@HeckeWeil.Money.payLeaf 1638400 1638400 _)))
         let q186 := q182 + (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0)) + HeckeWeil.Money.scale 1638400 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
         let q187 := q186 + q69 + (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) + (HeckeWeil.Money.scale 3276800 (Real.log
           (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) + (HeckeWeil.Money.scale 4915200 (Real.log
           (HeckeWeil.Money.NormLemma.qp 78124 0)) + (HeckeWeil.Money.scale 68812800 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
         have q188 := HeckeWeil.Money.payLeft _ _ _ q187 _ (HeckeWeil.Money.payRight _ _ _ q166 _ q185)
         have q189 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q167 _ q184) q188
         have q196 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q3) _ (HeckeWeil.Money.payLeaf 0 1 q2)
         have q197 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Nat.cast j)) _ q196
         let q198 := HeckeWeil.Money.scale 1 q14
         let q199 := HeckeWeil.Money.scale 1 q15
         let q200 := q198 + q199
         let q201 := HeckeWeil.Money.scale 1 q4 + q200
         have q202 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 1 _))) (HeckeWeil.Money.payLeft _ _ _ q201 _ q197)
         let q203 := HeckeWeil.Money.scale 0 q2
         have q204 := HeckeWeil.Money.payRight _ _ _ q203 _ (HeckeWeil.Money.payLeaf 1 1 q3)
         have q205 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Nat.cast j)) _ q204
         have q207 := HeckeWeil.Money.payLeft _ _ _ q200 _ (HeckeWeil.Money.payLeaf 1 1 q4)
         let q208 := HeckeWeil.Money.scale 0 (Nat.cast j) + (q203 + HeckeWeil.Money.scale 2 q3)
         have q209 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q208 _ q207)
         have q210 := HeckeWeil.Money.payLeft _ _ _ q199 _ (HeckeWeil.Money.payLeaf 1 1 q14)
         let q211 := HeckeWeil.Money.scale 2 q4
         have q212 := HeckeWeil.Money.payRight 1 q200 (HeckeWeil.Money.scale 2 q14 + q199) q211 q14 q210
         have q214 := HeckeWeil.Money.payRight _ _ _ q198 _ (HeckeWeil.Money.payLeaf 1 1 q15)
         let q215 := q203 + HeckeWeil.Money.scale 1 q3
         let q216 := HeckeWeil.Money.scale 0 (Nat.cast j) + q215
         have q217 := HeckeWeil.Money.payRight _ _ _ q216 _ (HeckeWeil.Money.payRight _ _ _ q211 _ q214)
         let q220 := q211 + (q198 + HeckeWeil.Money.scale 2 q15)
         have q221 := HeckeWeil.Money.payLeft _ _ _ q215 _ (HeckeWeil.Money.payLeaf 0 1 (Nat.cast j))
         have q226 := fun (q190 : q3 = q3) (q191 : q14 = q14) (q192 : q15 = q15) (q193 : @LE.le ℝ _ 0 (Nat.cast j)) (q194 : q4 ≤ q2) => have q206 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q202 (HeckeWeil.Money.payLeft _ _ _ q201 _ q205)
           (HeckeWeil.Money.flipEq _ _ q190) :); have q213 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q209 (HeckeWeil.Money.payRight _ _ _ q208 _ q212) (HeckeWeil.Money.flipEq _ _ q191) :); have q218 := (HeckeWeil.Money.payLe _ _ _ _ _ _
           (@HeckeWeil.Money.payPlus 1 _ _ _ q3 q14 (@HeckeWeil.Money.payLeft 1 _ q208 _ q3 q205) (HeckeWeil.Money.payRight _ _ _ q208 _ q212)) q217 (HeckeWeil.Money.flipEq _ _ q192) :); have q219 := (HeckeWeil.Money.stepLL _ _ _ q206
           (HeckeWeil.Money.stepLL _ _ _ q213 q218) :); have q222 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payZero 1 (q216 + q220)) (HeckeWeil.Money.payLeft _ _ _ q220 _ q221) q193 :); have q225 := (fun (q195 : q15 < 0) =>
           have q223 := (HeckeWeil.Money.stepLT _ _ _ q222 (@HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ q15 _ (@HeckeWeil.Money.payRight 1 _ q220 _ q15 (HeckeWeil.Money.payRight _ _ _ q211 _ q214))
           (@HeckeWeil.Money.payZero 1 _) q195) (@HeckeWeil.Money.payLe 1 _ _ _ q4 q2 (@HeckeWeil.Money.payRight 1 q201 _ _ q4 q207) (HeckeWeil.Money.payLeft _ _ _ q201 _ q197) q194)) :); (HeckeWeil.Money.crash _
           (HeckeWeil.Money.stepLT _ _ _ q219 q223) :) :); (HeckeWeil.Money.refuteLt _ _ q225 :)
         have q227 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast j))
         have q228 := HeckeWeil.Money.protectCut _ q226 (HeckeWeil.Money.NormLemma.rr q3) (HeckeWeil.Money.NormLemma.rr q14) (HeckeWeil.Money.NormLemma.rr q15) q227 (@HeckeWeil.Money.Translate.yes _ _
           (@HeckeWeil.Money.Translate.n_le _ _ q4 q2 (@HeckeWeil.Money.NormLemma.rr q4) (@HeckeWeil.Money.NormLemma.rr q2)) (@Iff.mp _ _ (@Fin.le_def k _ _) h))
         have q229 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.DB.evenNN q8 1) q228
         have q230 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
         have q231 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 20)
         have q232 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 20
         have q233 := HeckeWeil.Money.NormLemma.qp_pow 9 0 21 999999999999999999999 0 rfl
         have q234 := HeckeWeil.Money.NormLemma.tr _ _ _ q231 (HeckeWeil.Money.NormLemma.tr _ _ _ q232 q233)
         have q235 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 21) q234
         have q236 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q235
         have q237 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)
         have q238 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 21) (HeckeWeil.Money.NormLemma.tr _ _ _ q236 q237)
         have q239 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q238 (HeckeWeil.Money.Translate.rsub q3 q4)
         have q240 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q7) (HeckeWeil.Money.NormLemma.qp_nat 99)
         have q241 := HeckeWeil.Money.NormLemma.ticomm q7 (HeckeWeil.Money.NormLemma.qp 99 0)
         have q242 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q239 (HeckeWeil.Money.NormLemma.tr _ _ _ q240 q241)
         have q243 := HeckeWeil.Money.NormLemma.tiass (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0) q15 q8
         have q244 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm q15 q8)
           (@HeckeWeil.Money.NormLemma.tiass _ q7 q15))) (@HeckeWeil.Money.NormLemma.tr _ _ q29 (@HeckeWeil.Money.NormLemma.tiass' _ _ q19) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q19 q19
           (@HeckeWeil.Money.NormLemma.qp_mul 999999999999999999999 0 99 0 99999999999999999999999 0 rfl) (@HeckeWeil.Money.NormLemma.rr q19)))
         have q245 := HeckeWeil.Money.NormLemma.tr _ _ _ q242 (HeckeWeil.Money.NormLemma.tr _ _ _ q243 q244)
         have q246 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q7 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 2)))) _ (HeckeWeil.Money.Translate.rpowN (Param.L u) 2) (@HeckeWeil.Money.NormLemma.tr _ _ q10
           (@HeckeWeil.Money.NormLemma.co₂ _ _ q8 _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q240 q241) (@HeckeWeil.Money.NormLemma.qp_nat 1)) (@HeckeWeil.Money.NormLemma.rpnat q8 1))
         have q247 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.Translate.rsub q3 q4) q246
         have q248 := HeckeWeil.Money.NormLemma.tr _ _ _ q247 (HeckeWeil.Money.NormLemma.ticomm q15 q10)
         have q249 := HeckeWeil.Money.Translate.r_le q6 _ _ _ q245 q248
         have q253 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 3276800 1638400 q23)
         have q254 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999260569293200 (Real.log
           (HeckeWeil.Money.NormLemma.qp 1 0))) _ q253
         have q255 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 113557503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999487400512052 1 + HeckeWeil.Money.scale 1638400
           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q254
         have q256 := HeckeWeil.Money.payLeft _ _ _ q187 _ (HeckeWeil.Money.payLeft _ _ _ q164 _ q255)
         have q257 := HeckeWeil.Money.payRight _ _ _ q163 _ (@HeckeWeil.Money.payRight 1638400 q21 _ q17 q18 (@HeckeWeil.Money.payLeft 1638400 _ _ q20 q18 (@HeckeWeil.Money.payLeaf 1638400 1638400 q18)))
         have q258 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 113557503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999487400512052 1 + HeckeWeil.Money.scale 1638400
           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 163839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999260569293200
           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 8192000 (Real.log 1) + HeckeWeil.Money.scale 4915200 q23))) _ q257
         have q259 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q256 (HeckeWeil.Money.payLeft _ _ _ q187 _ q258)
         have q262 := HeckeWeil.Money.DB.scaleSame 99999999999999999999999 0 q19
         have q265 := fun (q260 : 0 < q29) => have q264 := (fun (q261 : q19 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.Same.np q262 q261) q260 :); (HeckeWeil.Money.refuteLe _ _ q264 :)
         let q268 := q17 + (HeckeWeil.Money.scale 3276800 q18 + q20)
         have q269 := HeckeWeil.Money.payLeft _ _ _ q268 _ (@HeckeWeil.Money.payRight 3276800 q52 _ q40 _ (@HeckeWeil.Money.payLeft 3276800 _ _ q51 _ (@HeckeWeil.Money.payLeaf 3276800 3276800 _)))
         let q270 := HeckeWeil.Money.scale 8192000 (Real.log 1) + HeckeWeil.Money.scale 1638400 q23
         let q271 := HeckeWeil.Money.scale 163839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999260569293200 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q270
         let q272 := HeckeWeil.Money.scale 113557503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999487400512052 1 + HeckeWeil.Money.scale 1638400
           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q271
         have q273 := HeckeWeil.Money.payLeft _ _ _ q187 _ (HeckeWeil.Money.payRight _ _ _ q272 _ q269)
         have q274 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 1638400 3276800 q23)
         have q275 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999260569293200 (Real.log
           (HeckeWeil.Money.NormLemma.qp 1 0))) _ q274
         have q276 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 113557503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999487400512052 1 + HeckeWeil.Money.scale 1638400
           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q275
         have q277 := HeckeWeil.Money.payLeft _ _ _ (q163 + q268) _ q276
         have q278 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q273 (HeckeWeil.Money.payLeft _ _ _ q187 _ q277)
         have q279 := HeckeWeil.Money.payLeft _ _ _ q187 _ (@HeckeWeil.Money.payRight 3276800 _ _ q272 q9 (@HeckeWeil.Money.payLeft 3276800 _ _ q268 q9 (@HeckeWeil.Money.payLeft 3276800 q40 q41 q52 q9
           (HeckeWeil.Money.payLeaf 0 3276800 q9))))
         have q285 := fun (q280 : 0 < q19) (q281 : 0 ≤ q15) => have q284 := (fun (q282 : q7 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q282 q281) q280 :); (HeckeWeil.Money.refuteLe _ _ q284 :)
         have q289 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 1638400 1638400 q11)
         have q290 := HeckeWeil.Money.payLeft _ _ _ q22 _ (HeckeWeil.Money.payRight _ _ _ q41 _ q289)
         have q291 := HeckeWeil.Money.payLeft _ _ _ q187 _ (HeckeWeil.Money.payRight _ _ _ q272 _ q290)
         have q292 := HeckeWeil.Money.payRight _ _ _ (q41 + q52) _ (@HeckeWeil.Money.payRight 1638400 q21 _ q17 q18 (@HeckeWeil.Money.payLeft 1638400 _ _ q20 q18 (@HeckeWeil.Money.payLeaf 1638400 1638400 q18)))
         have q293 := HeckeWeil.Money.payLeft _ _ _ q187 _ (HeckeWeil.Money.payRight _ _ _ q272 _ q292)
         have q294 := HeckeWeil.Money.payRight _ _ _ q272 _ (@HeckeWeil.Money.payRight 1638400 q22 _ q42 q16 (@HeckeWeil.Money.payLeft 1638400 q17 _ q21 q16 (@HeckeWeil.Money.payLeaf 1638400 1638400 q16)))
         have q300 := fun (q295 : 0 < q19) (q296 : 0 ≤ q7) => have q299 := (fun (q297 : q15 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q296 q297) q295 :); (HeckeWeil.Money.refuteLe _ _ q299 :)
         have q305 := HeckeWeil.Money.payLeaf 0 1638400 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
         have q306 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0))) _ q305
         let q307 := HeckeWeil.Money.scale 0 (Real.log q33) + HeckeWeil.Money.scale 3276800 (Real.log (Real.exp
           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
         have q308 := HeckeWeil.Money.payLeft _ _ _ (q35 + q307) _ (HeckeWeil.Money.payRight _ _ _ q182 _ q306)
         have q309 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) + (HeckeWeil.Money.scale 3276800 (Real.log
           (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) + (HeckeWeil.Money.scale 4915200 (Real.log
           (HeckeWeil.Money.NormLemma.qp 78124 0)) + (HeckeWeil.Money.scale 68812800 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q308
         let q310 := q42 + (HeckeWeil.Money.scale 3276800 q16 + q21)
         let q311 := q272 + q310
         have q312 := HeckeWeil.Money.payRight _ _ _ q186 _ (@HeckeWeil.Money.payRight 1638400 q307 _ q35 _ (@HeckeWeil.Money.payLeft 1638400 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 1638400 _)))
         have q313 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) + (HeckeWeil.Money.scale 3276800 (Real.log
           (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) + (HeckeWeil.Money.scale 4915200 (Real.log
           (HeckeWeil.Money.NormLemma.qp 78124 0)) + (HeckeWeil.Money.scale 68812800 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q312
         have q314 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q311 _ q309) (HeckeWeil.Money.payRight _ _ _ q311 _ q313)
         let q315 := q182 + (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
         have q316 := HeckeWeil.Money.payRight _ _ _ q315 _ (@HeckeWeil.Money.payLeft 1638400 q35 _ q307 _ (@HeckeWeil.Money.payLeaf 1638400 1638400 _))
         have q317 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) + (HeckeWeil.Money.scale 3276800 (Real.log
           (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) + (HeckeWeil.Money.scale 4915200 (Real.log
           (HeckeWeil.Money.NormLemma.qp 78124 0)) + (HeckeWeil.Money.scale 68812800 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q316
         let q319 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q33)
         have q323 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q34) _ (HeckeWeil.Money.payLeaf 0 1 q319)
         let q324 := HeckeWeil.Money.scale 1 q7
         have q325 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q319) _ (HeckeWeil.Money.payLeaf 1 1 q34)
         have q331 := fun (q318 : q319 = q34) (q320 : 0 < q7) (q321 : q7 ≤ q319) => have q326 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q324 _ q323) (HeckeWeil.Money.payRight _ _ _ q324 _ q325)
           (HeckeWeil.Money.weakenEq _ _ q318) :); have q327 := (HeckeWeil.Money.stepLT _ _ _ q326 (@HeckeWeil.Money.payLt 0 _ _ _ _ q7 (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payLeft 1 q324 _ _ q7
           (@HeckeWeil.Money.payLeaf 1 1 q7)) q320) :); have q330 := (fun (q322 : q34 ≤ 0) => have q328 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q34 _ (@HeckeWeil.Money.payRight 1 _ _ _ q34 q325)
           (@HeckeWeil.Money.payZero 1 _) q322) (@HeckeWeil.Money.payLe 1 _ _ _ q7 q319 (@HeckeWeil.Money.payLeft 1 q324 _ _ q7 (@HeckeWeil.Money.payLeaf 1 1 q7)) (HeckeWeil.Money.payRight _ _ _ q324 _ q323) q321) :);
           (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTL _ _ _ q327 q328) :) :); (HeckeWeil.Money.refuteLe _ _ q330 :)
         have q332 := HeckeWeil.Money.NormLemma.ticomm q33 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
         have q333 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
         have q334 := HeckeWeil.Money.DB.rpPos _ q33 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
         have q335 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u))
         have q336 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q33)
         have q337 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q336
         have q338 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q337
         have q339 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q335 q338) (Param.r_eq u)
         have q340 := HeckeWeil.Money.stepTL _ _ _ q334 (HeckeWeil.Money.flipEq _ _ q339)
         have q341 := HeckeWeil.Money.DB.logPosLe _ _ q340 (HeckeWeil.Money.weakenEq _ _ q339)
         have q345 := HeckeWeil.Money.payLeaf 0 113557503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999487400512052 1
         have q346 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q345
         have q347 := HeckeWeil.Money.payLeft _ _ _ q310 _ (HeckeWeil.Money.payLeft _ _ _ q271 _ q346)
         let q348 := HeckeWeil.Money.scale 3276800 (Real.log q34)
         let q349 := q315 + (q348 + q307) + (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) + (HeckeWeil.Money.scale 3276800 (Real.log
           (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) + (HeckeWeil.Money.scale 4915200 (Real.log
           (HeckeWeil.Money.NormLemma.qp 78124 0)) + (HeckeWeil.Money.scale 68812800 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
         let q350 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 1638400 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q271 + q310 + q349
         have q351 := HeckeWeil.Money.payScale 16383999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999926042492 6931 q350 (q311 + q349) 1 (HeckeWeil.Money.payLeft _ _ _ q349 _ q347)
         have q352 := HeckeWeil.Money.payLeaf 163839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999260569293200 163839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999260424920000
           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
         have q353 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 1638400
           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q270 _ q352)
         have q354 := HeckeWeil.Money.payLeft _ _ _ q349 _ (HeckeWeil.Money.payLeft _ _ _ q310 _ q353)
         let q355 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 1638400
           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 327679999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998520994213200
           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q270) + q310 + q349
         have q356 := HeckeWeil.Money.payScale 16383999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999926042492 10000 q350 q355 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q354
         have q357 := HeckeWeil.Money.payLt _ _ _ _ _ _ q351 q356 HeckeWeil.Money.LogConst.lower
         have q360 := HeckeWeil.Money.payLeaf 163839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999260462603200 163839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999260531610000
           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
         have q361 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 1638400
           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q270 _ q360)
         have q362 := HeckeWeil.Money.payLeft _ _ _ q349 _ (HeckeWeil.Money.payLeft _ _ _ q310 _ q361)
         let q363 := HeckeWeil.Money.scale 163839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999260462603200 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q270
         let q364 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 1638400 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q363 + q310 + q349
         have q365 := HeckeWeil.Money.payScale 16383999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999926053161 10000 q364 q355 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q362
         have q366 := HeckeWeil.Money.payLeaf 0 113573887999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999487400512052 1
         have q367 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q366
         have q368 := HeckeWeil.Money.payLeft _ _ _ q310 _ (HeckeWeil.Money.payLeft _ _ _ q363 _ q367)
         let q369 := HeckeWeil.Money.scale 113573887999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999487400512052 1 + HeckeWeil.Money.scale 1638400
           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q363
         let q370 := q369 + q310
         have q371 := HeckeWeil.Money.payScale 16383999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999926053161 6932 q364 (q370 + q349) 1 (HeckeWeil.Money.payLeft _ _ _ q349 _ q368)
         have q372 := HeckeWeil.Money.payLt _ _ _ _ _ _ q365 q371 HeckeWeil.Money.LogConst.upper
         have q373 := HeckeWeil.Money.payRight _ _ _ q315 _ (@HeckeWeil.Money.payRight 1638400 _ q307 q348 _ (@HeckeWeil.Money.payRight 1638400 _ _ _ _ (@HeckeWeil.Money.payLeaf 1638400 1638400 _)))
         have q374 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) + (HeckeWeil.Money.scale 3276800 (Real.log
           (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) + (HeckeWeil.Money.scale 4915200 (Real.log
           (HeckeWeil.Money.NormLemma.qp 78124 0)) + (HeckeWeil.Money.scale 68812800 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q373
         have q375 := HeckeWeil.Money.payRight _ _ _ q315 _ (@HeckeWeil.Money.payRight 1638400 _ q36 q348 _ (@HeckeWeil.Money.payLeft 1638400 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 1638400 _)))
         have q376 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) + (HeckeWeil.Money.scale 3276800 (Real.log
           (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) + (HeckeWeil.Money.scale 4915200 (Real.log
           (HeckeWeil.Money.NormLemma.qp 78124 0)) + (HeckeWeil.Money.scale 68812800 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q375
         have q377 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9)
           (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
           (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
         have q378 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q377
         have q379 := HeckeWeil.Money.NormLemma.tr _ _ _ q378 (@HeckeWeil.Money.NormLemma.ti1' _)
         have q380 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q379
         have q381 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q380) (HeckeWeil.Money.NormLemma.rr q33)
         have q382 := HeckeWeil.Money.Translate.yes _ _ q381 (Param.t_big u)
         have q383 := HeckeWeil.Money.DB.logPosLe _ _ (@Real.exp_pos _) q382
         have q384 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q370 _ q374) (HeckeWeil.Money.payRight _ _ _ q370 _ q376) q383
         have q385 := HeckeWeil.Money.payRight _ _ _ q369 _ (@HeckeWeil.Money.payRight 1638400 q22 _ q42 q16 (@HeckeWeil.Money.payLeft 1638400 q17 _ q21 q16 (@HeckeWeil.Money.payLeaf 1638400 1638400 q16)))
         let q386 := q348 + q36
         have q387 := HeckeWeil.Money.payLeft _ _ _ (q315 + q386 + (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) + (HeckeWeil.Money.scale 3276800 (Real.log
           (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) + (HeckeWeil.Money.scale 4915200 (Real.log
           (HeckeWeil.Money.NormLemma.qp 78124 0)) + (HeckeWeil.Money.scale 68812800 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ q385
         have q388 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _
           (HeckeWeil.Money.payLeaf 0 1638400 q30)
         have q389 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) + (HeckeWeil.Money.scale 3276800 (Real.log
           (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) + (HeckeWeil.Money.scale 4915200 (Real.log
           (HeckeWeil.Money.NormLemma.qp 78124 0)) + (HeckeWeil.Money.scale 68812800 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
           (HeckeWeil.Money.payLeft _ _ _ q386 _ q388)
         let q390 := q369 + q43
         let q393 := q31 + (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
         have q394 := HeckeWeil.Money.payRight _ _ _ q393 _ (@HeckeWeil.Money.payLeft 1638400 q35 q348 q36 _ (@HeckeWeil.Money.payLeaf 1638400 1638400 _))
         have q395 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) + (HeckeWeil.Money.scale 3276800 (Real.log
           (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) + (HeckeWeil.Money.scale 4915200 (Real.log
           (HeckeWeil.Money.NormLemma.qp 78124 0)) + (HeckeWeil.Money.scale 68812800 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q394
         have q396 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 1638400 1638400 q23)
         have q397 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999260462603200 (Real.log
           (HeckeWeil.Money.NormLemma.qp 1 0))) _ q396
         have q398 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 113573887999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999487400512052 1 + HeckeWeil.Money.scale 1638400
           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q397
         let q399 := q393 + q37 + (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) + (HeckeWeil.Money.scale 3276800 (Real.log
           (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) + (HeckeWeil.Money.scale 4915200 (Real.log
           (HeckeWeil.Money.NormLemma.qp 78124 0)) + (HeckeWeil.Money.scale 68812800 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
         have q400 := HeckeWeil.Money.payLeft _ _ _ q399 _ (HeckeWeil.Money.payLeft _ _ _ q43 _ q398)
         have q404 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q319) _ (HeckeWeil.Money.payLeaf 0 1 q34)
         have q405 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q34) _ (HeckeWeil.Money.payLeaf 1 1 q319)
         have q410 := fun (q401 : q319 = q34) (q402 : q319 ≤ q7) => have q406 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q324 _ q404) (HeckeWeil.Money.payRight _ _ _ q324 _ q405)
           (HeckeWeil.Money.flipEq _ _ q401) :); have q409 := (fun (q403 : q7 < q34) => have q407 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q319 q7 (HeckeWeil.Money.payRight _ _ _ q324 _ q405)
           (@HeckeWeil.Money.payLeft 1 q324 _ _ q7 (@HeckeWeil.Money.payLeaf 1 1 q7)) q402) (@HeckeWeil.Money.payLt 0 _ _ _ q7 q34 (@HeckeWeil.Money.payLeft 1 q324 _ _ q7 (@HeckeWeil.Money.payLeaf 1 1 q7))
           (HeckeWeil.Money.payRight _ _ _ q324 _ q404) q403) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q406 q407) :) :); (HeckeWeil.Money.refuteLt _ _ q409 :)
         have q411 := HeckeWeil.Money.DB.logPosLe _ _ q334 (HeckeWeil.Money.flipEq _ _ q339)
         have q412 := HeckeWeil.Money.protectCut _ q410 (HeckeWeil.Money.DB.rpLog _ _ _ q332 q333) q411
         have q415 := HeckeWeil.Money.payLeaf 6553600 1638400 (Real.log 1)
         have q416 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999260462603200 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
           (HeckeWeil.Money.payLeft _ _ _ q24 _ q415)
         have q417 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 113573887999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999487400512052 1 + HeckeWeil.Money.scale 1638400
           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q416
         have q418 := HeckeWeil.Money.payLeft _ _ _ q399 _ (HeckeWeil.Money.payLeft _ _ _ q43 _ q417)
         have q419 := HeckeWeil.Money.payLeaf 163839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999260462603200 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
         have q420 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 113573887999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999487400512052 1 + HeckeWeil.Money.scale 1638400
           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q25 _ q419)
         have q421 := HeckeWeil.Money.payLeft _ _ _ q399 _ (HeckeWeil.Money.payLeft _ _ _ q43 _ q420)
         let q422 := HeckeWeil.Money.scale 113573887999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999487400512052 1 + HeckeWeil.Money.scale 1638400
           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 163839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999260465880000
           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q25) + q43
         have q423 := HeckeWeil.Money.payScale 1638400 2 (HeckeWeil.Money.scale 113573887999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999487400512052 1 + HeckeWeil.Money.scale 1638400
           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 163839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999260462603200
           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q25) + q43 + q399) (q422 + q399) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q421
         have q424 := HeckeWeil.Money.payLeft _ _ _ q37 _ (@HeckeWeil.Money.payRight 1638400 _ _ q31 _ q306)
         have q425 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) + (HeckeWeil.Money.scale 3276800 (Real.log
           (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) + (HeckeWeil.Money.scale 4915200 (Real.log
           (HeckeWeil.Money.NormLemma.qp 78124 0)) + (HeckeWeil.Money.scale 68812800 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q424
         have q426 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q423 (HeckeWeil.Money.payRight _ _ _ q422 _ q425)
         have q427 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
         have q433 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
         have q437 := fun (q428 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q429 : HeckeWeil.Money.scale 10000 (Real.log
           (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q431 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
           (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q428 :);
           have q432 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _
           (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) q429 :); have q436 := (fun (q430 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
           have q434 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q433 q430 :);
           have q435 := (HeckeWeil.Money.stepTT _ _ _ q431 (HeckeWeil.Money.stepTT _ _ _ q432 q434) :); (HeckeWeil.Money.crash _ q435 :) :); (HeckeWeil.Money.refuteLt _ _ q436 :)
         have q438 := HeckeWeil.Money.protectCut _ q437 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
         have q439 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
           (HeckeWeil.Money.Bridge.dyadic _ _ _ q427 2) HeckeWeil.Money.DB.onePos q438
         have q440 := HeckeWeil.Money.payLeaf 37683200 31129600 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
         have q441 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q440
         have q442 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4915200 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0))) _ q441
         have q443 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) + (HeckeWeil.Money.scale 3276800 (Real.log
           (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)))) _ q442
         have q444 := HeckeWeil.Money.payRight _ _ _ q422 _ (HeckeWeil.Money.payRight _ _ _ q38 _ q443)
         let q445 := q422 + q39
         have q446 := HeckeWeil.Money.payScale 7600 4096 q445 (q422 + (q38 + (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) + (HeckeWeil.Money.scale 3276800 (Real.log
           (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) + (HeckeWeil.Money.scale 4915200 (Real.log
           (HeckeWeil.Money.NormLemma.qp 78124 0)) + (HeckeWeil.Money.scale 68812800 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log
           (HeckeWeil.Money.NormLemma.qp 4 0)) q444
         have q447 := HeckeWeil.Money.payLeaf 163839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999260465880000 72283600 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
         have q448 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 113573887999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999487400512052 1 + HeckeWeil.Money.scale 1638400
           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q25 _ q447)
         have q449 := HeckeWeil.Money.payLeft _ _ _ q39 _ (HeckeWeil.Money.payLeft _ _ _ q43 _ q448)
         have q450 := HeckeWeil.Money.payScale 7600 9511 q445 q44 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q449
         have q451 := HeckeWeil.Money.LogConst.powBound 4 1 4096 9511 rfl
         have q452 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q418 q426 q439) (HeckeWeil.Money.payLe _ _ _ _ _ _ q446 q450 q451)
         have q455 := fun (q1 : ¬q6 ≤ q5 * Param.L u ^ 2) => have q250 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q249 q1) :); have q251 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.stepLT _ _ _ q229 q250) :);
           have q252 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q167 _ q181) q189 (HeckeWeil.Money.weakenEq _ _ q251) :); have q266 := (HeckeWeil.Money.protectCut _ q265
           (HeckeWeil.Money.stepLT _ _ _ q229 q250) :); have q267 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q266) :); have q286 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q7)
           (HeckeWeil.Money.protectCut _ q285 q266 q228) :); have q287 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q286) :); have q288 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q188 q259 q267)
           (HeckeWeil.Money.payLe _ _ _ _ _ _ q278 q279 q287) :); have q301 := (HeckeWeil.Money.relax _ _ (HeckeWeil.Money.protectCut _ q285 q266 q228) :); have q302 := (HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 2 q286)
           (HeckeWeil.Money.protectCut _ q300 q266 q301) :); have q303 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q302) :); have q304 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q291 q293)
           (HeckeWeil.Money.payLeft _ _ _ q187 _ q294) q303 :); have q342 := (HeckeWeil.Money.protectCut _ q331 (HeckeWeil.Money.DB.rpLog _ _ _ q332 q333) (HeckeWeil.Money.protectCut _ q285 q266 q228) q341 :);
           have q343 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q342) :); have q344 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q314 (HeckeWeil.Money.payRight _ _ _ q311 _ q317) q343 :);
           have q358 := (HeckeWeil.Money.stepLT _ _ _ q304 (HeckeWeil.Money.stepLT _ _ _ q344 q357) :); have q359 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q252 q288) q358 :);
           have q391 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q387 (HeckeWeil.Money.payRight _ _ _ q390 _ q389) (@HeckeWeil.Money.DB.logPosLt _ q29 q302 q250) :); have q392 := (HeckeWeil.Money.stepTT _ _ _ q372
           (HeckeWeil.Money.stepLT _ _ _ q384 q391) :); have q413 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q34) _ _ _ (HeckeWeil.Money.Bridge.right q7) q342 q412 :);
           have q414 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q390 _ q395) q400 q413 :); have q453 := (HeckeWeil.Money.stepTL _ _ _ q392 (HeckeWeil.Money.stepLL _ _ _ q414 q452) :);
           have q454 := (HeckeWeil.Money.stepLT _ _ _ q179 (HeckeWeil.Money.stepTT _ _ _ q359 q453) :); (HeckeWeil.Money.crash _ q454 :)
         exact byContradiction q455)))

private lemma loc (hp : P ∈ grid u.D) {ι : Type} [Fintype ι]
    (a : ι ≃ Leaf d j k) (ε τ R) (h : LocParams u d j k ε τ R) :
    Localizes E u (fun i => (a i).1.1) P ε τ R
      ((c.family A P d j k).submatrix a a) :=
  Packet.localizes (((reference A hd).site_grid hp).safe hj).clear h hd hp c.m_bound
    c.slack (c.arch_coarse A hd hj hp) a _ (fun i l => c.copy_family A hd hj hp (a i) (a l))

end

private def single : Coord d j ≃ Leaf d j 1 where
  toFun i := (i,0)
  invFun i := i.1
  left_inv _ := rfl
  right_inv _ := Prod.ext rfl (Subsingleton.elim ..)

/-- Cleared formal and torsion tests. -/
@[no_expose] def arch : ArchKit A where
  formal := c.family A 0
  tor d j t := (c.family A (A.iso t).val d j 1).submatrix single single
  formal_good d j _ hd hj k :=
    ⟨c.rank A hd hj (zero_mem _), c.integral A hd hj (zero_mem _),
      c.bound A hd hj (zero_mem _), c.tri A hd hj (zero_mem _),
      c.loc A hd hj (zero_mem _) (Equiv.refl _)⟩
  tor_good d j _ hd hj t := by
    have hp := (A.iso t).property
    refine ⟨?_, fun x y => c.integral A hd hj hp (single x) (single y), ?_,
      c.loc A hd hj hp single⟩
    · rw [Matrix.rank_submatrix, c.rank A hd hj hp, Fintype.card_congr single]
    · intro x y v
      have := c.bound A hd hj hp (single x) (single y) v
      rw [show (single x).2 = (single y).2 from rfl, add_sub_cancel_right] at this
      exact this

variable [NeZero d] (hd : d ∣ u.D) (hj : Dyad j)

lemma formal :
    Copy ((c.arch A).formal d j k) (((reference A hd).packet hj).test 0 c.m k) :=
  c.copy_family A hd hj (zero_mem _)

lemma tor (t : u.Γ) :
    Copy ((c.arch A).tor d j t)
      ((c.m:ℂ)^j • ((reference A hd).packet hj).center (A.iso t).val) :=
  fun x y => (c.copy_family A hd hj (A.iso t).property (single x) (single y)).trans
    (Packet.test_one _ _ _ x y)

end Caliber
end OAI.NumberTheory.ShaFiniteness.Jets
