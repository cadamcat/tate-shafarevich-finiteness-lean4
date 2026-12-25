-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Assembly.Rounds
public import OAI.NumberTheory.ShaAV.SF.Assembly.MeterAux

/- Modified from ShaFiniteness.Assembly.Schedule; see also credits in ShaFiniteness. -/

/-!
# The switching schedule

Readings at all stages and their endpoint gain.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly
open OAI.NumberTheory.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm

variable {u : ParamV} {n k : ℕ}
variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

namespace CodeV
variable (c : CodeV u k) (s : Site w B) (l : LayoutV u (WordV u n k))

def endpoint (j : Fin (n+1)) : s.X :=
  dil (normerV u) (s.meter.read (c.tRead l j))

def moving (j : Fin n) (i : Fin (k+1)) : s.X :=
  dil (normerV u) (s.meter.read (c.midRead l j i))

def base (j : Fin (n+1)) : s.X :=
  dil (normerV u) (s.meter.read (c.r l j))

lemma endpoint_add (j) :
    c.endpoint s l j = cadd (c.base s l j) (signalV s l) := by
  unfold endpoint base signalV
  rw [← dil_cadd]
  exact congrArg _ (s.meter.read_prod (c.balanced_t l j))

lemma moving_tail (j i) :
    dist (c.moving s l j i) (trim (c.base s l j.castSucc) (c.moving s l j i)) ≤ tailV u := by
  have joint : s.meter.read (c.midRead l j i) =
      cadd (s.meter.read (c.r l j.castSucc)) (s.meter.read (c.minus l j i)) :=
    s.meter.read_prod (c.balanced_mid l j i)
  unfold moving base
  rw [joint, dil_cadd]
  exact dist_trim_leV s _ (c.balanced_minus l j i)

lemma span : dist (c.endpoint s l (Fin.last n)) (c.endpoint s l 0) = shrinkV u * √n := by
  have refines (x y) (h : c.tRead l (Fin.last n) x = c.tRead l (Fin.last n) y) :
      c.tRead l 0 x = c.tRead l 0 y := by
    simp only [tRead, r, Function.comp_apply, pref_last,
      Prod.mk.injEq, Equiv.apply_eq_iff_eq] at h ⊢
    rw [h.1,h.2]
    exact ⟨rfl,rfl⟩
  have card :
      (Nat.card (Pref u n k (Fin.last n) × u.Γ) : ℝ) =
        (Nat.card (Pref u n k 0 × u.Γ) : ℝ) * (Nat.card u.Γ : ℝ)^n := by
    unfold Pref
    simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin, Fin.val_last, Fin.val_zero,
      pow_zero, mul_one, Nat.cast_mul, Nat.cast_pow]
    ring
  have h₁ : (Nat.card (Pref u n k 0 × u.Γ) : ℝ) ≠ 0 := by
    exact_mod_cast (c.balanced_t l 0).card_pos.ne'
  have h₂ : (Nat.card u.Γ : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  unfold endpoint
  rw [dist_dil normer_posV.le, normerV, mul_assoc]
  congr 1
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, s.meter.dist_read_sq (c.balanced_t l _) (c.balanced_t l _) refines,
    card, Real.log_mul h₁ (pow_ne_zero _ h₂), Real.log_pow, add_sub_cancel_left, s.normalized,
    inv_pow, Real.sq_sqrt u.g_pos.le, ← ParamV.g, Real.sq_sqrt (by positivity)]
  rw [one_mul, mul_left_comm, inv_mul_cancel₀ u.g_pos.ne', mul_one]

lemma reset (j) :
    cadd (c.moving s l j (Fin.last k)) (signalV s l) = c.endpoint s l j.succ := by
  obtain ⟨e,he⟩ := c.renewal l j
  have joint := (c.balanced_t l j.succ).equiv e
  simp_rw [he] at joint
  have read := s.meter.read_equiv (c.balanced_t l j.succ) e
  simp_rw [he] at read
  rw [s.meter.read_prod joint] at read
  unfold moving signalV endpoint
  rw [← dil_cadd, read]

def schedule : Schedule s.meter (movesV l c.τ) (signalV s l) where
  T := c.endpoint s l
  D := c.moving s l
  A j := c.base s l j.castSucc
  ch_S := (ch_signalV s l).mono (subset_univ _)
  ch_D j i := (s.meter.ch_read (c.balanced_mid l j i) (dependsOn_univ _)).dil _
  start j := by rw [moving, mid_zero, endpoint]
  renew := c.reset s l
  span := by rw [c.span s l]; exact mul_le_of_le_one_left (by positivity) (by (set_option backward.isDefEq.respectTransparency false in
                                                                               let q2 : ℝ := Nat.cast u.Y
                                                                               let q3 := q2 ^ 4
                                                                               have q4 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log q3)) _ (HeckeWeil.Money.payLeaf 0 4 (Real.log q2))
                                                                               let q5 := Real.log q3⁻¹
                                                                               let q6 := HeckeWeil.Money.scale 1 q5 + HeckeWeil.Money.scale 4 (Real.log (Real.exp
                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                                               have q7 := HeckeWeil.Money.payRight _ _ _
                                                                                 (HeckeWeil.Money.scale 40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 4
                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1
                                                                                 (Real.log 1))) _ (HeckeWeil.Money.payLeft _ _ _ q6 _ q4)
                                                                               let q8 := HeckeWeil.Money.scale 1 (Real.log q3) + HeckeWeil.Money.scale 0 (Real.log q2)
                                                                               have q9 := HeckeWeil.Money.payScale 1 4
                                                                                 (HeckeWeil.Money.scale 40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 4
                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1
                                                                                 (Real.log 1)) + (q8 + q6)) (HeckeWeil.Money.scale 40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 4
                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1
                                                                                 (Real.log 1)) + (HeckeWeil.Money.scale 1 (Real.log q3) + HeckeWeil.Money.scale 4 (Real.log q2) + q6)) (Real.log q2) q7
                                                                               have q10 := HeckeWeil.Money.payRight _ _ _
                                                                                 (HeckeWeil.Money.scale 40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 4
                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1
                                                                                 (Real.log 1))) _ (@HeckeWeil.Money.payLeft 1 q8 _ q6 _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)))
                                                                               have q11 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q2 4)
                                                                               have q12 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4 (Real.log (Real.exp
                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _
                                                                                 (HeckeWeil.Money.payLeaf 0 1 q5)
                                                                               have q13 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Real.log q3) + HeckeWeil.Money.scale 0 (Real.log q2)) _ q12
                                                                               have q14 := HeckeWeil.Money.payRight _ _ _
                                                                                 (HeckeWeil.Money.scale 40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 4
                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1
                                                                                 (Real.log 1))) _ q13
                                                                               have q15 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log q2)) _ (HeckeWeil.Money.payLeaf 1 1 (Real.log q3))
                                                                               have q16 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q5 + HeckeWeil.Money.scale 4 (Real.log (Real.exp
                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q15
                                                                               have q17 := HeckeWeil.Money.payRight _ _ _
                                                                                 (HeckeWeil.Money.scale 40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 4
                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1
                                                                                 (Real.log 1))) _ q16
                                                                               have q18 := HeckeWeil.Money.payLe _ _ _ _ _ _ q14 (HeckeWeil.Money.payNeg _ _ _ _ q17) (HeckeWeil.Money.weakenEq _ _ (Real.log_inv q3))
                                                                               have q19 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q9 q10 q11) q18
                                                                               let q20 := q8 + (HeckeWeil.Money.scale 0 q5 + HeckeWeil.Money.scale 4 (Real.log (Real.exp
                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
                                                                               let q21 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4
                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1
                                                                                 (Real.log 1)) + q20
                                                                               have q22 := HeckeWeil.Money.payScale 4 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q21
                                                                                 (HeckeWeil.Money.scale 40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 4
                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1
                                                                                 (Real.log 1)) + q20) 1 (@HeckeWeil.Money.payLeft 40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ _ _
                                                                                 (@HeckeWeil.Money.payLeft 40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ _ _
                                                                                 (@HeckeWeil.Money.payLeaf 0 40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
                                                                               have q23 := HeckeWeil.Money.payLeaf 4 4
                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                               have q24 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log 1)) _ q23
                                                                               have q25 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q24
                                                                               have q26 := HeckeWeil.Money.payScale 4 1 q21 (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 8
                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1
                                                                                 (Real.log 1)) + q20) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                                 (HeckeWeil.Money.payLeft _ _ _ q20 _ q25)
                                                                               have q27 := HeckeWeil.Money.payLe _ _ _ _ _ _ q22 q26 (@HeckeWeil.Money.flipEq _ _
                                                                                 (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                                                               have q28 := HeckeWeil.Money.payLeaf 4 4 (Real.log (Real.exp
                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                                               have q29 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q5) _ q28
                                                                               have q30 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4
                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1
                                                                                 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ q8 _ q29)
                                                                               have q31 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q20 _ q25) q30 (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                                                                               have q32 := HeckeWeil.Money.stepLL _ _ _ q19 (HeckeWeil.Money.stepLL _ _ _ q27 q31)
                                                                               let q33 := q8 + (HeckeWeil.Money.scale 0 q5 + HeckeWeil.Money.scale 8 (Real.log (Real.exp
                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
                                                                               have q34 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4
                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
                                                                                 (HeckeWeil.Money.payLeaf 1 1 (Real.log 1))
                                                                               have q35 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q34
                                                                               have q36 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 1 _) (HeckeWeil.Money.payLeft _ _ _ q33 _ q35) (HeckeWeil.Money.flipEq _ _ Real.log_one)
                                                                               have q37 := HeckeWeil.Money.payZero 40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                                                                                 (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4
                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2
                                                                                 (Real.log 1)) + q33)
                                                                               have q38 := HeckeWeil.Money.payLeaf 0 40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                                               have q39 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4
                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2
                                                                                 (Real.log 1)) _ q38
                                                                               have q40 := HeckeWeil.Money.payLt _ _ _ _ _ _ q37 (HeckeWeil.Money.payLeft _ _ _ q33 _ q39) HeckeWeil.Money.DB.onePos
                                                                               have q41 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) (HeckeWeil.Money.NormLemma.qp_nat 3)
                                                                               have q42 := HeckeWeil.Money.NormLemma.tr _ _ _ q41 (HeckeWeil.Money.NormLemma.rpnat q2 3)
                                                                               have q43 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN q2 4) q42
                                                                               have q44 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q43)
                                                                               have q45 := HeckeWeil.Money.NormLemma.tr _ _ _ q44 (HeckeWeil.Money.NormLemma.ti1' (q3⁻¹))
                                                                               have q46 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 (q2 ^ 4 :)) q45
                                                                               have q47 := HeckeWeil.Money.Translate.r_le (shrinkV u) _ _ _ q46 (HeckeWeil.Money.NormLemma.rr 1)
                                                                               have q50 := HeckeWeil.Money.payRight _ _ _
                                                                                 (HeckeWeil.Money.scale 40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) _ q34
                                                                               have q51 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8 (Real.log (Real.exp
                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _
                                                                                 (HeckeWeil.Money.payLeaf 0 1 q5)
                                                                               have q52 := HeckeWeil.Money.payRight _ _ _
                                                                                 (HeckeWeil.Money.scale 40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 4
                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1
                                                                                 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ q8 _ q51)
                                                                               have q54 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                               have q55 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
                                                                                 (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _
                                                                                 (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                                                 (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                                               have q56 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q55
                                                                               have q57 := HeckeWeil.Money.NormLemma.tr _ _ _ q56 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                                               have q58 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q57
                                                                               have q59 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q58) (HeckeWeil.Money.NormLemma.rr q2)
                                                                               have q60 := HeckeWeil.Money.Translate.yes _ _ q59 (ParamV.y_big u)
                                                                               have q61 := HeckeWeil.Money.DB.logPosLe _ _ (@Real.exp_pos _) q60
                                                                               have q62 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 4 _ _ _ _ (@HeckeWeil.Money.payRight 4 q6 _ q8 _
                                                                                 (@HeckeWeil.Money.payRight 4 _ _ _ _ q28))) q7 q61
                                                                               have q65 := fun (q1 : ¬shrinkV u ≤ 1) => have q48 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q47 q1) :);
                                                                                 have q49 := (HeckeWeil.Money.DB.logPosLt _ _ HeckeWeil.Money.DB.onePos q48 :); have q53 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                                 (HeckeWeil.Money.payLeft _ _ _ q33 _ q50) q52 q49 :); have q63 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q36 q40)
                                                                                 (HeckeWeil.Money.stepTL _ _ _ q53 q62) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q32 q63) :)
                                                                               exact Classical.byContradiction q65))
  tail_le j i := (c.moving_tail s l j i).trans tail_boundV
  exists_move _ _ _ := range_nonempty _
  step_D j i b g hg := by
    unfold moving
    rw [Meter.act, gateAct_dil, ← Meter.act, s.meter.act_read g
      (c.balanced_mid l _ _) (c.balanced_mid l _ _)
      (c.step_mid l j i b g hg)]
  step_A j i b g hg := by
    unfold base
    rw [Meter.act, gateAct_dil, ← Meter.act, s.meter.act_read g (c.balanced_r l _)
      (c.balanced_r l j.castSucc) (by simp [c.fixed_r l j i b g hg])]

end CodeV
end Assembly
end OAI.NumberTheory.ShaFiniteness
