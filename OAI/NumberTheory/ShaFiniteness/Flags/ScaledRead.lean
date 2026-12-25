-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Flags.Reading
public import OAI.NumberTheory.ShaFiniteness.Base

/-!
# Scaled readings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR ProbabilityTheory

variable (u : Param)

def Param.ratio := (Real.sqrt u.h)⁻¹

lemma Param.ratio_pos : 0 < u.ratio := by (set_option backward.isDefEq.respectTransparency false in
                                           have q2 := HeckeWeil.Money.NormLemma.ticomm (Nat.cast u.t) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                           have q3 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                           have q4 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q2 q3)
                                           have q5 := HeckeWeil.Money.payLeaf 0 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)
                                           have q6 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale (nat_lit 1) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))) _ q5
                                           have q7 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (Nat.cast (r u)))) _ q6
                                           have q8 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))
                                           have q9 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) _ q8
                                           have q10 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (Nat.cast (r u)))) _ q9
                                           have q11 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                           have q12 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
                                           have q13 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q12
                                           have q14 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q13
                                           have q15 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast (r u))) q14
                                           have q16 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.Translate.yes _ _ q15 (r_eq u))
                                           have q17 := HeckeWeil.Money.payLe _ _ _ _ _ _ q10 (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)) (HeckeWeil.Money.DB.logPosLe _ _ q11 q16)
                                           have q18 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q7 q10 q4) q17
                                           let q20 := √(Real.log (Nat.cast (r u)))
                                           have q24 := fun (q19 : q20 ≤ 0) => have q23 := (fun (q21 : 0 < Real.log (Nat.cast (r u))) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.sqrtP _ q21) q19 :);
                                             (HeckeWeil.Money.refuteLt _ _ q23 :)
                                           have q29 := fun (q25 : q20⁻¹ ≤ 0) => have q28 := (fun (q26 : 0 < q20) => have q27 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q20) q26 :);
                                             (HeckeWeil.Money.absurdLt _ _ q27 q25 :) :); (HeckeWeil.Money.refuteLt _ _ q28 :)
                                           have q31 := HeckeWeil.Money.payLeaf 1 1 (Real.log (Nat.cast (r u)))
                                           have q32 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale (nat_lit 0) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) * Nat.cast u.t) + HeckeWeil.Money.scale (nat_lit 1)
                                             (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))) _ q31
                                           have q33 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale (nat_lit 1) (Real.log (Nat.cast (r u))) + (HeckeWeil.Money.scale (nat_lit 0) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1)
                                             (nat_lit 0)) * Nat.cast u.t) + HeckeWeil.Money.scale (nat_lit 1) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))))
                                           have q43 := fun (q35 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q36 : HeckeWeil.Money.scale 10000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q38 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _
                                             (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                             (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q35 :); have q39 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _
                                             (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q36 :);
                                             have q42 := (fun (q37 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q40 := (HeckeWeil.Money.stepTL _ _ _ q39 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
                                             (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q37) :); (HeckeWeil.Money.crash _
                                             (HeckeWeil.Money.stepTT _ _ _ q38 q40) :) :); (HeckeWeil.Money.refuteLe _ _ q42 :)
                                           have q44 := HeckeWeil.Money.protectCut _ q43 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                           have q45 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                           have q46 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                             (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                             (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                           have q47 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q46
                                           have q48 := HeckeWeil.Money.NormLemma.tr _ _ _ q47 (@HeckeWeil.Money.NormLemma.ti1' _)
                                           have q49 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q48
                                           have q50 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q49) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
                                           have q51 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) (HeckeWeil.Money.Translate.yes _ _ q50 (t_big u))
                                           have q52 := HeckeWeil.Money.payLt _ _ _ _ _ _ q33 q7 (HeckeWeil.Money.DB.mulPP _ _ q44 q51)
                                           have q54 := fun (q1 : ¬0 < ratio u) => have q30 := (HeckeWeil.Money.protectCut _ q29 (HeckeWeil.Money.refuteLt _ (q20⁻¹) q1) :); have q34 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q32 q33
                                             (HeckeWeil.Money.protectCut _ q24 q30) :); have q53 := (HeckeWeil.Money.stepLT _ _ _ q18 (HeckeWeil.Money.stepLT _ _ _ q34 q52) :); (HeckeWeil.Money.crash _ q53 :)
                                           exact Classical.byContradiction q54)

lemma Param.ratio_sq : u.ratio ^ 2 = u.h⁻¹ := by
  rw [Param.ratio, inv_pow, Real.sq_sqrt u.h_pos.le]

namespace Meter

variable {α β : Type*} {r : TapeBits → α} {s : TapeBits → β}
variable {X : Type*} [Flags X] (m : Meter X)

lemma size_dil_read_sq (hr : Balanced r) {c : ℝ} (hc : 0 ≤ c) :
    size (dil c (m.read r)) ^ 2 = rate X * (c ^ 2 * Real.log (Nat.card α)) := by
  rw [size_dil hc, mul_pow, m.size_read_sq hr, mul_left_comm]

lemma law_dil_read (hr : Balanced r) {c : ℝ} (hc : 0 ≤ c) :
    displ 0 (dil c (m.read r)) = ENNReal.ofReal (rate X) •
        gaussianReal 0 (c ^ 2 * Real.log (Nat.card α)).toNNReal := by
  obtain ⟨g, q, e⟩ := m.exists_read_reg hr
  rw [e, act, ← gateAct_dil, marginal_gateAct, ← m.dial_smul hc, m.dial_law,
    varianceBits_smul, q.variance]

/-- Normalized reading flag. -/
def f (m : Meter X) (u : Param) (r : TapeBits → α) : X :=
  dil u.ratio (m.read r)

lemma size_f_sq (hr : Balanced r) :
    size (m.f u r) ^ 2 = rate X * (Real.log (Nat.card α) / u.h) := by
  rw [f, m.size_dil_read_sq hr u.ratio_pos.le, u.ratio_sq, div_eq_inv_mul]

lemma law_f (hr : Balanced r) :
    displ 0 (m.f u r) = ENNReal.ofReal (rate X) •
        gaussianReal 0 (Real.log (Nat.card α) / u.h).toNNReal := by
  rw [f, m.law_dil_read hr u.ratio_pos.le, u.ratio_sq, div_eq_inv_mul]

@[simp] lemma len_f (r : TapeBits → α) : len (m.f u r) = 0 := by
  simp [f, len_dil u.ratio_pos.le]

lemma dist_f (r : TapeBits → α) (s : TapeBits → β) :
    dist (m.f u r) (m.f u s) = u.ratio * dist (m.read r) (m.read s) := by
  rw [f, f, dist_dil u.ratio_pos.le]

lemma dist_f_sq (hr : Balanced r) (hs : Balanced s)
    (h : ∀ x y, r x = r y → s x = s y) :
    dist (m.f u r) (m.f u s) ^ 2 =
      rate X * ((Real.log (Nat.card α) - Real.log (Nat.card β)) / u.h) := by
  rw [dist_f, mul_pow, m.dist_read_sq hr hs h, u.ratio_sq]
  ring

lemma pair_f (hr : Balanced r) (hs : Balanced s)
    (h : ∀ x y, r x = r y → s x = s y) :
    pair (m.f u r) (m.f u s) =
      rate X * (Real.log (Nat.card β) / u.h) := by
  rw [f, f, pair_dil_left u.ratio_pos.le, pair_dil_right u.ratio_pos.le, m.pair_read hr hs h,
    ← mul_assoc, ← sq, u.ratio_sq]
  ring

lemma ch_f (hr : Balanced r) {I : Set ℕ} (d : DependsOn r I) : m.Ch I (m.f u r) :=
  (m.ch_read hr d).dil _

lemma f_congr (hr : Balanced r) (hs : Balanced s)
    (h : ∀ x y, r x = r y ↔ s x = s y) : m.f u r = m.f u s :=
  congrArg _ (m.read_congr hr hs h)

lemma f_reg (q : Reg α) : m.f u q = dil u.ratio (m.dial (ones q.bits)) := by
  rw [f, m.read_reg]

lemma act_f (g : Gate) (hr : Balanced r) (hs : Balanced s)
    (h : ∀ x y, r x = r y ↔ s (g x) = s (g y)) :
    m.act g (m.f u r) = m.f u s := by
  rw [f, f, ← m.act_read g hr hs h, act, gateAct_dil]

lemma act_f_eq (hr : Balanced r) (g : Gate) :
    m.act g (m.f u r) = m.f u (fun w => r (g⁻¹ w)) :=
  m.act_f u g hr (hr.gate _) (by simp)

lemma f_prod (h : Balanced (fun w => (r w, s w))) :
    m.f u (fun w => (r w, s w)) = cadd (m.f u r) (m.f u s) := by
  rw [f, f, f, m.read_prod h, dil_cadd]

end Meter
end OAI.NumberTheory.ShaFiniteness
