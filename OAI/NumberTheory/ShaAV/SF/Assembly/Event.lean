-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Base
public import OAI.NumberTheory.ShaFiniteness.Assembly.Event

/- Modified from ShaFiniteness.Assembly.Event; see also credits in ShaFiniteness. -/

/-!
# Reduction test on a horizontal event

Construction from the degree rebate of a Link comparing reduction after
a (possibly varying) gate to reduction without a gate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Terminal Stage

namespace Assembly

/-- Horizontal event, choice of gate per leg, and lower bound on event size. -/
structure EventV (u : ParamV) (D : Script) (p : Nat.Primes) where
  ev : Finset (FinEmb D.K p)
  gate : FinEmb D.K p → Gate
  mass : D.g ≤ ev.card * (2 * u.P / u.X ^ 60)

namespace EventV
variable {u : ParamV} {D : Script} {p : Nat.Primes} (E : EventV u D p)
variable (S : Cabinet D) (d : ℝ)

lemma card_pos : 0 < (E.ev.card : ℝ) := by
  exact pos_of_mul_pos_left (D.g_pos.trans_le E.mass) (by (set_option backward.isDefEq.respectTransparency false in
                                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                           let q4 : ℝ := Nat.cast (Param.r u.base)
                                                           let q5 := q4 ^ 60
                                                           let q6 := q5⁻¹ * ParamV.P u
                                                           have q11 := fun (q3 : q6 < 0) (q7 : 0 ≤ q5⁻¹) => have q10 := (fun (q8 : 0 ≤ ParamV.P u) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ q7 q8) q3 :);
                                                             (HeckeWeil.Money.refuteLe _ _ q10 :)
                                                           have q16 := fun (q12 : HeckeWeil.Money.NormLemma.qp 1 0 * q6 < 0) => have q15 := (fun (q13 : 0 ≤ q6) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.DB.Same.nn q6 _
                                                             (@HeckeWeil.Money.DB.scaleSame 1 0 q6) q13) q12 :); (HeckeWeil.Money.refuteLe _ _ q15 :)
                                                           have q17 := HeckeWeil.Money.Translate.rdiv (2 * ParamV.P u) (ParamV.X u ^ 60 :)
                                                           have q18 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                                                           have q19 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q4 (Nat.cast (OfNat.ofNat (nat_lit 60)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 60)
                                                             (@HeckeWeil.Money.NormLemma.tr _ _ q5 (@HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _ (@HeckeWeil.Money.NormLemma.rr q4) (@HeckeWeil.Money.NormLemma.qp_nat 59))
                                                             (@HeckeWeil.Money.NormLemma.rpnat q4 59))
                                                           have q20 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q18 (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q19)
                                                           have q21 := HeckeWeil.Money.NormLemma.tr _ _ _ q20 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q6
                                                             (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm _ _)))
                                                           have q22 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) (HeckeWeil.Money.NormLemma.tr _ _ _ q17 q21)
                                                           have q24 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q5) (HeckeWeil.Money.DB.evenNN q4 30)
                                                           have q26 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q4 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100)
                                                             (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _ (@HeckeWeil.Money.NormLemma.rr q4) (@HeckeWeil.Money.NormLemma.qp_nat 99))
                                                             (@HeckeWeil.Money.NormLemma.rpnat q4 99))
                                                           have q27 := HeckeWeil.Money.Translate.r_le _ _ _ _ q26 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                                                           have q28 := HeckeWeil.Money.Translate.yes _ _ q27 (@And.left _ _ (@ParamV.P_bounds u))
                                                           have q29 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.DB.evenNN q4 50) q28
                                                           have q30 := fun (q1 : (¬0 ≤ 2 * ParamV.P u / ParamV.X u ^ 60 :)) => have q23 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q22 q1) :);
                                                             have q25 := (HeckeWeil.Money.protectCut _ q11 (HeckeWeil.Money.protectCut _ q16 q23) q24 :); (HeckeWeil.Money.badPair _ _ q25 q29 :)
                                                           exact Classical.byContradiction q30))

lemma ne : E.ev.Nonempty := Finset.card_pos.mp (by exact_mod_cast E.card_pos)

lemma rebate {x y} (hx : (S.V d).Good x) (hy : (S.V d).Good y) :
    let ht := fun z => - (S.V d).price z
    ∑ i ∈ E.ev, loss ((S.V d).trace ⟨p,i⟩ u.P) x y ≤
      D.g * ((ht x + ht y) - (ht (x ⊓ y) + ht (x ⊔ y))) := by
  let v : FinEmb D.K p ↪ FinPlace D.K := ⟨fun i => ⟨p,i⟩, by intro; simp⟩
  have h := WC.Bundle.loss_rebate hx hy (E.ev.map v) u.P
  simp only [Finset.sum_map, Script.wt, ← Finset.mul_sum] at h
  dsimp only
  rw [← inv_mul_le_iff₀ D.g_pos]
  linarith! only [h]

def probe : Probe.{1,1} {z | (S.V d).Good z} E.ev where
  lattice := (S.V d).lattice_good
  bot_mem := (S.V d).good_bot
  top_mem := (S.V d).good_top
  ne := E.ne
  g := D.g
  hn := D.g_pos.le
  ht x := - (S.V d).price x
  nn {x} hx := by
    have h := (S.neutral d).le x
    rw [WC.Bundle.Good.price hx] at h
    exact neg_nonneg.mpr (WithBot.coe_le_coe.mp h)
  ht_bot := by rw [(S.V d).price_bot, neg_zero]
  ht_top := by rw [(S.V d).price_top, (S.neutral d).mass, neg_zero]
  M i := ((S.V d).bar ⟨p,i⟩ u.P).Cut
  q i := (S.V d).trace ⟨p,i⟩ u.P ∘ S.sendMotion d (E.gate i)
  r i := (S.V d).trace ⟨p,i⟩ u.P
  p := u.P
  pos := u.P_pos
  gradeR i := (S.V d).grade_trace _ u.P_pos.le
  gradeQ i := by
    simpa only [mul_one] using ((S.V d).grade_trace ⟨p,i⟩ u.P_pos.le).comp
      (S.sendMotion d (E.gate i)).embed.toGrade
  inv i _ _ _ _ := by
    refine (S.send_gate_integral d (E.gate i)).dist_trace_map
      (S.send_gate_integral d (E.gate i)⁻¹) (fun x => ?_) _ u.P_pos.le _ _
    change (S.send (Op.gate ((E.gate i)⁻¹)) d d * S.send (Op.gate (E.gate i)) d d) x = _
    rw [← S.send_gate_mul, inv_mul_cancel, S.send_gate_one]
    rfl
  rebate := E.rebate S d

lemma free {x y} (hx : (S.V d).Neutral x) (hy : (S.V d).Neutral y)
    (h : ∀ i ∈ E.ev, S.sendMotion d (E.gate i) x = y) :
    (E.probe S d).link.Free x y :=
  (E.probe S d).free hx.good hy.good
    (neg_eq_zero.mpr hx.price) (neg_eq_zero.mpr hy.price)
    (fun i hi => congrArg ((S.V d).trace _ _) (h i hi))

end EventV
end Assembly
end OAI.NumberTheory.ShaFiniteness
