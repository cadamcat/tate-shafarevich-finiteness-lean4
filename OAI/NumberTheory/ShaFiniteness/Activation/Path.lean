-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Activation.Railing
import OAI.NumberTheory.ShaFiniteness.Activation.Perturb

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits EC Pas Param Stage Obj OAI.NumberTheory.HeckeWeil.AR Jets

namespace Tape

variable {D : Script} {S : Square D} (t : Tape S)

structure Turn (f : D.R) : Prop where
  rat : f.Rat D.n
  bij : Function.Bijective (t.act f)

variable [t.Register] {f g : D.R}

lemma turn_eligible {safe} (h : Eligible D.n safe f) : t.Turn f := ⟨h.rat, h.act t⟩

lemma turn_gate (a) : t.Turn (Op.gate a) := ⟨Op.rat_gate _, t.act_gate_bijective _⟩

lemma turn_plain {A : NSA.Obj.{0}} {p : HP D.S A} (h : Plain D.n p f) : t.Turn f :=
  ⟨h.rat, t.specRank.bijective h.rat h.pure h.unit⟩

lemma low {ε} (h : Low D.n ε f) : len (t.act f).range ≤ ε := by
  obtain ⟨L,F,R,a,b,c,d,k,rfl⟩ := h
  rw [t.act_mul (a.mul b) c, t.act_mul a b, ← Hom.map_top, Hom.mul_map, Hom.mul_map]
  refine (Hom.len_map_le ..).trans ((len_mono (Hom.map_le_range ..)).trans ?_)
  rwa [t.len_act_range b d]

variable {t}

lemma Turn.mul (h : t.Turn f) (k : t.Turn g) : t.Turn (f*g) :=
  ⟨h.rat.mul k.rat, by rw [t.act_mul h.rat k.rat]; exact h.bij.comp k.bij⟩

variable [FlagTheory.{1}]

lemma Turn.warp_mul (h : t.Turn f) (k : t.Turn g) (x : F t.Cut) :
    warp (t.act (f*g)) x = warp (t.act f) (warp (t.act g) x) := by
  rw [t.act_mul h.rat k.rat, OAI.NumberTheory.ShaFiniteness.warp_mul h.bij k.bij]

lemma Turn.near (h : t.Turn f) (k : t.Turn g) {u : Param}
    (e : Low D.n (tiny u) (f-g)) {x : F t.Cut} (c : InCap (-C0 + -r0) C0 x) :
    dist (warp (t.act f) x) (warp (t.act g) x) ≤ 1 / u.P ^ (8*A) := by
  apply le_of_sq_le_sq _ (by (set_option backward.isDefEq.respectTransparency false in
                              have q2 := HeckeWeil.Money.Translate.rdiv 1 (P u ^ (8 * A) :)
                              have q3 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast (r u))) (HeckeWeil.Money.NormLemma.qp_nat 99)
                              have q4 := HeckeWeil.Money.NormLemma.rpnat (Nat.cast (r u)) 99
                              have q5 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (r u)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100)
                                (HeckeWeil.Money.NormLemma.tr _ _ _ q3 q4)
                              have q6 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 7) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                              have q7 := HeckeWeil.Money.NormLemma.qp_mul 7 0 1999 0 15999 0 rfl
                              have q8 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 8 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 8 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q6 q7)
                              have q9 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q5 q8
                              let q10 : ℝ := Nat.cast (r u) ^ 100
                              have q11 := HeckeWeil.Money.NormLemma.tr _ _ _ q9 (HeckeWeil.Money.NormLemma.rpnat q10 15999)
                              have q12 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 8) * A)) :) _ (HeckeWeil.Money.Translate.rpowN (P u) (8 * A)) q11
                              have q13 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q12)
                              have q14 := HeckeWeil.Money.NormLemma.ti1' ((q10 ^ 16000)⁻¹ :)
                              have q15 := HeckeWeil.Money.NormLemma.tr _ _ _ q2 (HeckeWeil.Money.NormLemma.tr _ _ _ q13 q14)
                              have q16 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) q15
                              have q18 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame (q10 ^ 16000 :)) (HeckeWeil.Money.DB.evenNN q10 8000)
                              have q19 := fun (q1 : (¬0 ≤ 1 / P u ^ (8 * A) :)) => have q17 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q16 q1) :); (HeckeWeil.Money.badPair _ _ q17 q18 :)
                              exact Classical.byContradiction q19))
  refine (dist_sq_warp_le_rank (by (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := HeckeWeil.Money.NormLemma.qp_pos 6499999999999999999999 0
                                    have q3 := HeckeWeil.Money.NormLemma.qp_pos 99999999999999999999 0
                                    have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                    have q5 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
                                    have q6 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
                                    have q7 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
                                    have q8 := HeckeWeil.Money.NormLemma.tr _ _ _ q5 (HeckeWeil.Money.NormLemma.tr _ _ _ q6 q7)
                                    have q9 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q8
                                    have q10 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q9
                                    have q11 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                                    have q12 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q10 q11)
                                    have q13 := HeckeWeil.Money.NormLemma.co Neg.neg _ _ (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 63) q12)
                                      (@HeckeWeil.Money.NormLemma.qp_mul 63 0 99999999999999999999 0 6399999999999999999999 0 rfl))
                                    have q14 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q12) q13
                                    have q15 := HeckeWeil.Money.NormLemma.qp_add 99999999999999999999 0 6399999999999999999999 0 6499999999999999999999 0 rfl
                                    have q16 := HeckeWeil.Money.NormLemma.tr _ _ _ q14 (HeckeWeil.Money.NormLemma.plboth _ _ _ q15)
                                    have q17 := HeckeWeil.Money.Translate.r_le (-C0 + -r0) C0 _ _ q16 q12
                                    have q21 := fun (q1 : ¬-C0 + -r0 ≤ C0) => have q18 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q17 q1) :); have q19 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.relax _ _ q3)
                                      (HeckeWeil.Money.relax _ _ q18) :); (HeckeWeil.Money.badPair _ _ (HeckeWeil.Money.DB.negGt _ q2) q19 :)
                                    exact Classical.byContradiction q21)) c h.bij k.bij).trans ?_
  rw [← t.act_sub h.rat k.rat]
  exact (mul_le_mul_of_nonneg_left (t.low e) (by positivity)).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                         let q3 := 2 * (C0 - (-C0 + -r0)) ^ 2 * tiny u
                                                                         have q4 := HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                                           (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                                                           (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) HeckeWeil.Money.LogConst.lower
                                                                         have q5 := HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _
                                                                           (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                                           (@HeckeWeil.Money.payLeaf 0 48045692 _))) HeckeWeil.Money.LogConst.upper
                                                                         have q6 := HeckeWeil.Money.payLeaf 69320000 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                         have q7 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1) _ q6
                                                                         let q9 : ℝ := Nat.cast u.t
                                                                         let q10 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q9
                                                                         have q15 := fun (q8 : q10 ≤ 0) (q11 : 0 < q9) => have q14 := (fun (q12 : 0 < Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) => HeckeWeil.Money.absurdLt _ _
                                                                           (HeckeWeil.Money.DB.mulPP _ _ q12 q11) q8 :); (HeckeWeil.Money.refuteLt _ _ q14 :)
                                                                         let q17 : ℝ := Nat.cast (r u)
                                                                         let q18 := q17 ^ 100
                                                                         let q19 := Real.log q18
                                                                         let q20 := Real.log q17
                                                                         let q21 := q18 ^ 16000
                                                                         let q22 := Real.log q21
                                                                         let q23 := q21⁻¹
                                                                         let q24 := Real.log q23
                                                                         let q25 := Real.log (q23 ^ 2)
                                                                         let q26 := HeckeWeil.Money.scale 2 q24
                                                                         let q27 := q18 ^ 40000
                                                                         let q28 := Real.log q27
                                                                         let q29 := q27⁻¹
                                                                         let q30 := Real.log q29
                                                                         let q31 := Real.log (HeckeWeil.Money.NormLemma.qp 87119999999999999999999999999999999999999999 0 * q29)
                                                                         let q32 := Real.log (HeckeWeil.Money.NormLemma.qp 87119999999999999999999999999999999999999999 0) + q30
                                                                         let q33 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q9)
                                                                         let q34 := HeckeWeil.Money.scale 4096 q10
                                                                         let q56 := HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036143448000 q24
                                                                         let q57 := HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 q28
                                                                         let q58 := q56 + (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 q25 + q57)
                                                                         let q59 := HeckeWeil.Money.scale 869000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000722868960000000 q19
                                                                         have q60 := HeckeWeil.Money.payLeaf 0 17380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014457379200000000 q20
                                                                         let q61 := HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036143448000 q22
                                                                         have q62 := HeckeWeil.Money.payRight _ _ _ q59 _ (HeckeWeil.Money.payLeft _ _ _ q61 _ q60)
                                                                         let q63 := HeckeWeil.Money.scale 17380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014457379200000000 q10
                                                                         let q64 := q63 + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 (Real.log 1)
                                                                         let q65 := HeckeWeil.Money.scale 3171158525000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002637896507436 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + q64
                                                                         let q66 := HeckeWeil.Money.scale 2198247089530000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 219824708953
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q65
                                                                         have q67 := HeckeWeil.Money.payRight _ _ _ q66 _ (HeckeWeil.Money.payLeft _ _ _ q58 _ q62)
                                                                         let q68 := HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 q30
                                                                         let q69 := HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 q31
                                                                         let q70 := q69 + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 87119999999999999999999999999999999999999999 0))
                                                                         let q71 := q68 + q70
                                                                         let q72 := HeckeWeil.Money.scale 17380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014457379200000000 q33
                                                                         let q73 := HeckeWeil.Money.scale 219824708953 (Real.log q10)
                                                                         let q74 := HeckeWeil.Money.scale 219824708953 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q73
                                                                         let q75 := q72 + q74
                                                                         let q76 := HeckeWeil.Money.scale 219824708953 (Real.log q9)
                                                                         let q77 := q76 + (HeckeWeil.Money.scale 219824708953 (Real.log (Real.exp
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0))) + (HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036143448000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 9578945301184511 0)) + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1088 0))))
                                                                         let q78 := q71 + q75 + q77
                                                                         let q79 := HeckeWeil.Money.scale 0 q20
                                                                         let q80 := q79 + q61
                                                                         let q81 := q59 + q80
                                                                         let q82 := q59 + (HeckeWeil.Money.scale 17380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014457379200000000 q20 + q61)
                                                                         let q83 := q82 + q58
                                                                         let q84 := q66 + q83 + q78
                                                                         have q85 := HeckeWeil.Money.payScale 173800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000144573792000000 100
                                                                           (q66 + (q81 + q58) + q78) q84 q20 (HeckeWeil.Money.payLeft _ _ _ q78 _ q67)
                                                                         have q86 := HeckeWeil.Money.payRight _ _ _ q66 _
                                                                           (@HeckeWeil.Money.payLeft 173800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000144573792000000 q81 _ q58 q19
                                                                           (@HeckeWeil.Money.payLeft 173800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000144573792000000 q59 _ q80 q19
                                                                           (@HeckeWeil.Money.payLeaf 869000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000722868960000000 173800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000144573792000000 q19)))
                                                                         have q88 := HeckeWeil.Money.payRight _ _ _
                                                                           (HeckeWeil.Money.scale 1042800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000867442752000000 q19) _
                                                                           (@HeckeWeil.Money.payRight 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036143448000 _ q61 q79 q22
                                                                           (@HeckeWeil.Money.payLeaf 0 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036143448000 q22))
                                                                         have q89 := HeckeWeil.Money.payRight _ _ _ q66 _ (HeckeWeil.Money.payLeft _ _ _ q58 _ q88)
                                                                         have q90 := HeckeWeil.Money.payLeaf 1042800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000867442752000000 695200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000578295168000000 q19
                                                                         let q91 := q79 + HeckeWeil.Money.scale 0 q22
                                                                         have q92 := HeckeWeil.Money.payLeft _ _ _ q58 _ (HeckeWeil.Money.payLeft _ _ _ q91 _ q90)
                                                                         have q93 := HeckeWeil.Money.payLeft _ _ _ q78 _ (HeckeWeil.Money.payRight _ _ _ q66 _ q92)
                                                                         let q94 := HeckeWeil.Money.scale 1738000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001445737920000000 q19
                                                                         have q95 := HeckeWeil.Money.payScale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036143448000 16000
                                                                           (q66 + (HeckeWeil.Money.scale 1042800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000867442752000000 q19 + q91 + q58) + q78)
                                                                           (q66 + (q94 + q91 + q58) + q78) q19 q93
                                                                         have q97 := HeckeWeil.Money.payRight _ _ _ q94 _
                                                                           (@HeckeWeil.Money.payRight 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036143448000 _ q61 q79 q22
                                                                           (@HeckeWeil.Money.payLeaf 0 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036143448000 q22))
                                                                         have q98 := HeckeWeil.Money.payRight _ _ _ q66 _ (HeckeWeil.Money.payLeft _ _ _ q58 _ q97)
                                                                         have q99 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q78 _ q98)
                                                                         let q100 := q94 + q80
                                                                         have q101 := HeckeWeil.Money.payLeaf 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036143448000 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036143448000 q24
                                                                         have q102 := HeckeWeil.Money.payLeft _ _ _
                                                                           (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 q25 + q57) _ q101
                                                                         have q103 := HeckeWeil.Money.payRight _ _ _ q66 _ (HeckeWeil.Money.payRight _ _ _ q100 _ q102)
                                                                         have q105 := HeckeWeil.Money.payRight _ _ _ q100 _
                                                                           (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 _ _ q56 q25
                                                                           (@HeckeWeil.Money.payLeft 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 _ _ q57 q25
                                                                           (@HeckeWeil.Money.payLeaf 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 q25)))
                                                                         have q106 := HeckeWeil.Money.payLeft _ _ _ q78 _ (HeckeWeil.Money.payRight _ _ _ q66 _ q105)
                                                                         have q108 := HeckeWeil.Money.payLeaf 869000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000722868960000000 869000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000722868960000000 q19
                                                                         let q109 := HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036143448000 q25
                                                                         let q110 := q56 + (q109 + q57)
                                                                         have q111 := HeckeWeil.Money.payLeft _ _ _ q110 _ (HeckeWeil.Money.payLeft _ _ _ q80 _ q108)
                                                                         have q112 := HeckeWeil.Money.payLeft _ _ _ q78 _ (HeckeWeil.Money.payRight _ _ _ q66 _ q111)
                                                                         let q113 := q81 + q110
                                                                         let q114 := q66 + q113
                                                                         have q115 := HeckeWeil.Money.payScale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 40000 (q114 + q78)
                                                                           (q66 + (q100 + q110) + q78) q19 q112
                                                                         have q116 := HeckeWeil.Money.payRight _ _ _ q81 _
                                                                           (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 _ _ q56 q28
                                                                           (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 q57 _ q109 q28
                                                                           (@HeckeWeil.Money.payLeaf 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 q28)))
                                                                         have q117 := HeckeWeil.Money.payLeft _ _ _ q78 _ (HeckeWeil.Money.payRight _ _ _ q66 _ q116)
                                                                         have q121 := HeckeWeil.Money.payLeft _ _ _ q77 _
                                                                           (@HeckeWeil.Money.payLeft 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 _ q71 q75 q30
                                                                           (@HeckeWeil.Money.payLeft 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 _ q68 q70 q30
                                                                           (@HeckeWeil.Money.payLeaf 0 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 q30)))
                                                                         have q122 := HeckeWeil.Money.payRight _ _ _
                                                                           (q66 + (q81 + (q56 + (q109 + HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036143448000 q28)))) _ q121
                                                                         have q124 := HeckeWeil.Money.payLeaf 0 2198247089530000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                                         have q125 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 219824708953
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q124
                                                                         have q126 := HeckeWeil.Money.payLeft _ _ _ q113 _ (HeckeWeil.Money.payLeft _ _ _ q65 _ q125)
                                                                         let q127 := HeckeWeil.Money.scale 0 q30
                                                                         let q128 := q127 + q70 + q75
                                                                         let q129 := q128 + q77
                                                                         let q130 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 219824708953
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q65
                                                                         let q131 := q130 + q113
                                                                         let q132 := q131 + q129
                                                                         have q133 := HeckeWeil.Money.payScale 219824708953 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q132
                                                                           (q114 + q129) 1 (HeckeWeil.Money.payLeft _ _ _ q129 _ q126)
                                                                         have q134 := HeckeWeil.Money.payLeaf 219824708953 219824708953
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                         have q135 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q134
                                                                         have q136 := HeckeWeil.Money.payLeft _ _ _ q113 _ (HeckeWeil.Money.payLeft _ _ _ q65 _ q135)
                                                                         have q137 := HeckeWeil.Money.payScale 219824708953 1 q132 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 439649417906
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q65 + q113 + q129)
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                           (HeckeWeil.Money.payLeft _ _ _ q129 _ q136)
                                                                         have q139 := HeckeWeil.Money.payLeaf 219824708953 219824708953 (Real.log (Real.exp
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                                         have q140 := HeckeWeil.Money.payLeft _ _ _
                                                                           (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0))) _ q139
                                                                         have q141 := HeckeWeil.Money.payLeft _ _ _
                                                                           (HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036143448000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 9578945301184511 0)) + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1088 0)))) _ (HeckeWeil.Money.payRight _ _ _ q76 _ q140)
                                                                         have q142 := HeckeWeil.Money.payRight _ _ _ q131 _ (HeckeWeil.Money.payRight _ _ _ q128 _ q141)
                                                                         have q145 := HeckeWeil.Money.payLeaf 0 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 (Real.log 1)
                                                                         have q146 := HeckeWeil.Money.payRight _ _ _
                                                                           (HeckeWeil.Money.scale 3171158525000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002637896507436 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ q63 _ q145)
                                                                         have q147 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 219824708953
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q146
                                                                         let q148 := q76 + (HeckeWeil.Money.scale 439649417906 (Real.log (Real.exp
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)))
                                                                         let q149 := q148 + (HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036143448000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 9578945301184511 0)) + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1088 0))))
                                                                         have q150 := HeckeWeil.Money.payLeft _ _ _ (q128 + q149) _ (HeckeWeil.Money.payLeft _ _ _ q113 _ q147)
                                                                         have q152 := HeckeWeil.Money.payLeft _ _ _ q75 _
                                                                           (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 _ q70 q127 _
                                                                           (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 _ _ q69 _
                                                                           (@HeckeWeil.Money.payLeaf 0 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 _)))
                                                                         let q153 := q63 + HeckeWeil.Money.scale 0 (Real.log 1)
                                                                         let q154 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 219824708953
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 3171158525000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002637896507436
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q153) + q113
                                                                         have q155 := HeckeWeil.Money.payRight _ _ _ q154 _ (HeckeWeil.Money.payLeft _ _ _ q149 _ q152)
                                                                         have q156 := HeckeWeil.Money.payLeaf 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0))
                                                                         have q157 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 439649417906 (Real.log (Real.exp
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q156
                                                                         have q158 := HeckeWeil.Money.payLeft _ _ _
                                                                           (HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036143448000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 9578945301184511 0)) + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1088 0)))) _ (HeckeWeil.Money.payRight _ _ _ q76 _ q157)
                                                                         let q159 := q127 + (q69 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 87119999999999999999999999999999999999999999 0))) + q75
                                                                         have q160 := HeckeWeil.Money.payRight _ _ _ q154 _ (HeckeWeil.Money.payRight _ _ _ q159 _ q158)
                                                                         let q161 := q76 + (HeckeWeil.Money.scale 439649417906 (Real.log (Real.exp
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036143448000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)))
                                                                         let q162 := q159 + (q161 + (HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036143448000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 9578945301184511 0)) + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1088 0)))))
                                                                         let q163 := q154 + q162
                                                                         have q164 := HeckeWeil.Money.payScale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 1
                                                                           (q154 + (q159 + q149)) q163 (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) q160
                                                                         have q165 := HeckeWeil.Money.payLeaf 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 9578945301184511 0))
                                                                         have q166 := HeckeWeil.Money.payLeft _ _ _
                                                                           (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 1088 0))) _ q165
                                                                         have q167 := HeckeWeil.Money.payRight _ _ _
                                                                           (HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036143448000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q166
                                                                         have q168 := HeckeWeil.Money.payRight _ _ _ q159 _ (HeckeWeil.Money.payRight _ _ _ q161 _ q167)
                                                                         have q169 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q164 (HeckeWeil.Money.payRight _ _ _ q154 _ q168)
                                                                         have q171 := HeckeWeil.Money.payLeaf 3171158525000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002637896507436 934175000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000777084132000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                         have q172 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 219824708953
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
                                                                           (HeckeWeil.Money.payLeft _ _ _ q153 _ q171)
                                                                         have q173 := HeckeWeil.Money.payLeft _ _ _ q162 _ (HeckeWeil.Money.payLeft _ _ _ q113 _ q172)
                                                                         let q174 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 219824708953
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4105333525000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003414980639436
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q153) + q113
                                                                         have q175 := HeckeWeil.Money.payScale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 43 q163
                                                                           (q174 + q162) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q173
                                                                         have q176 := HeckeWeil.Money.payLeaf 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1088 0))
                                                                         have q177 := HeckeWeil.Money.payRight _ _ _
                                                                           (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 9578945301184511 0))) _ q176
                                                                         have q178 := HeckeWeil.Money.payRight _ _ _
                                                                           (HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036143448000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q177
                                                                         have q179 := HeckeWeil.Money.payRight _ _ _ q159 _ (HeckeWeil.Money.payRight _ _ _ q161 _ q178)
                                                                         have q180 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q175 (HeckeWeil.Money.payRight _ _ _ q174 _ q179)
                                                                         have q184 := HeckeWeil.Money.payLeaf 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036143448000 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036143448000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))
                                                                         have q185 := HeckeWeil.Money.payLeft _ _ _
                                                                           (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 9578945301184511 0)) + HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036143448000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1088 0))) _ q184
                                                                         have q186 := HeckeWeil.Money.payRight _ _ _ q159 _ (HeckeWeil.Money.payRight _ _ _ q148 _ q185)
                                                                         let q187 := q148 + (HeckeWeil.Money.scale 86900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000072286896000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 9578945301184511 0)) + HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036143448000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1088 0))))
                                                                         let q188 := q159 + q187
                                                                         have q189 := HeckeWeil.Money.payScale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 2
                                                                           (q174 + (q159 + (q148 + (HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036143448000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 9578945301184511 0)) + HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036143448000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1088 0))))))) (q174 + q188) (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))
                                                                           (HeckeWeil.Money.payRight _ _ _ q174 _ q186)
                                                                         have q190 := HeckeWeil.Money.payRight _ _ _
                                                                           (HeckeWeil.Money.scale 4105333525000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003414980639436 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ q63 _ q145)
                                                                         have q191 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 219824708953
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q190
                                                                         have q192 := HeckeWeil.Money.payLeft _ _ _ q188 _ (HeckeWeil.Money.payLeft _ _ _ q113 _ q191)
                                                                         have q194 := HeckeWeil.Money.payLeaf 0 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 q31
                                                                         have q195 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 87119999999999999999999999999999999999999999 0))) _ q194
                                                                         have q196 := HeckeWeil.Money.payLeft _ _ _ q75 _ (HeckeWeil.Money.payRight _ _ _ q127 _ q195)
                                                                         let q197 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 219824708953
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4105333525000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003414980639436
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q64) + q113
                                                                         have q198 := HeckeWeil.Money.payRight _ _ _ q197 _ (HeckeWeil.Money.payLeft _ _ _ q187 _ q196)
                                                                         let q199 := HeckeWeil.Money.scale 0 q31
                                                                         have q200 := HeckeWeil.Money.payLeaf 0 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 87119999999999999999999999999999999999999999 0))
                                                                         have q201 := HeckeWeil.Money.payRight _ _ _ q127 _ (HeckeWeil.Money.payRight _ _ _ q199 _ q200)
                                                                         have q202 := HeckeWeil.Money.payLeft _ _ _ q187 _ (HeckeWeil.Money.payLeft _ _ _ q75 _ q201)
                                                                         have q203 := HeckeWeil.Money.payLeaf 0 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 q30
                                                                         have q204 := HeckeWeil.Money.payLeft _ _ _
                                                                           (q199 + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 87119999999999999999999999999999999999999999 0))) _ q203
                                                                         have q205 := HeckeWeil.Money.payLeft _ _ _ q187 _ (HeckeWeil.Money.payLeft _ _ _ q75 _ q204)
                                                                         have q206 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q197 _ q202) (HeckeWeil.Money.payRight _ _ _ q197 _ q205)
                                                                         have q208 := HeckeWeil.Money.payLeaf 0 17380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014457379200000000 q10
                                                                         have q209 := HeckeWeil.Money.payLeft _ _ _
                                                                           (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 (Real.log 1)) _ q208
                                                                         have q210 := HeckeWeil.Money.payRight _ _ _
                                                                           (HeckeWeil.Money.scale 4105333525000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003414980639436 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 1 0))) _ q209
                                                                         have q211 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 219824708953
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q210
                                                                         let q212 := q68 + (q199 + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 87119999999999999999999999999999999999999999 0)))
                                                                         have q213 := HeckeWeil.Money.payLeft _ _ _ (q212 + q75 + q187) _ (HeckeWeil.Money.payLeft _ _ _ q113 _ q211)
                                                                         have q214 := HeckeWeil.Money.payLeft _ _ _ q187 _
                                                                           (@HeckeWeil.Money.payRight 17380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014457379200000000 q75 _ q212 q33
                                                                           (@HeckeWeil.Money.payLeft 17380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014457379200000000 q72 _ q74 q33
                                                                           (@HeckeWeil.Money.payLeaf 17380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014457379200000000 17380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014457379200000000 q33)))
                                                                         let q215 := HeckeWeil.Money.scale 0 q10
                                                                         let q216 := q215 + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 (Real.log 1)
                                                                         let q217 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 219824708953
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4105333525000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003414980639436
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q216) + q113
                                                                         have q220 := HeckeWeil.Money.payLeaf 0 219824708953 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                         let q221 := HeckeWeil.Money.scale 34760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028914758400000000 q33
                                                                         have q222 := HeckeWeil.Money.payRight _ _ _ q221 _ (HeckeWeil.Money.payLeft _ _ _ q73 _ q220)
                                                                         let q223 := HeckeWeil.Money.scale 0 (Real.log q9) + (HeckeWeil.Money.scale 439649417906 (Real.log (Real.exp
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)))
                                                                         let q224 := q223 + (HeckeWeil.Money.scale 86900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000072286896000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 9578945301184511 0)) + HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036143448000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1088 0))))
                                                                         have q225 := HeckeWeil.Money.payLeft _ _ _ q224 _ (HeckeWeil.Money.payRight _ _ _ q212 _ q222)
                                                                         have q226 := HeckeWeil.Money.payLeaf 0 219824708953 (Real.log q9)
                                                                         have q227 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 439649417906 (Real.log (Real.exp
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0))) _ q226
                                                                         have q228 := HeckeWeil.Money.payLeft _ _ _
                                                                           (HeckeWeil.Money.scale 86900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000072286896000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 9578945301184511 0)) + HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036143448000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1088 0)))) _ q227
                                                                         have q229 := HeckeWeil.Money.payRight _ _ _ (q212 + (q221 + q74)) _ q228
                                                                         have q230 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q217 _ q225) (HeckeWeil.Money.payRight _ _ _ q217 _ q229)
                                                                         have q231 := HeckeWeil.Money.payLeaf 219824708953 219824708953 (Real.log q10)
                                                                         have q232 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q231
                                                                         have q233 := HeckeWeil.Money.payRight _ _ _ q212 _ (HeckeWeil.Money.payRight _ _ _ q221 _ q232)
                                                                         have q234 := HeckeWeil.Money.payRight _ _ _ q217 _ (HeckeWeil.Money.payLeft _ _ _ q224 _ q233)
                                                                         let q236 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 439649417906 (Real.log q10)
                                                                         let q237 := q212 + (q221 + q236)
                                                                         let q238 := q237 + (q223 + (HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036143448000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 9578945301184511 0)) + HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036143448000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1088 0)))))
                                                                         let q239 := q217 + q238
                                                                         have q240 := HeckeWeil.Money.payScale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041592000 869 q239
                                                                           (q217 + (q237 + q224)) (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))
                                                                           (@HeckeWeil.Money.payRight 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036143448000 _ _ q217 _
                                                                           (@HeckeWeil.Money.payRight 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036143448000 _ q224 _ _
                                                                           (@HeckeWeil.Money.payRight 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036143448000 _ _ q223 _ q185)))
                                                                         have q241 := HeckeWeil.Money.payLeaf 4105333525000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003414980639436 2017800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001678486752000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                         have q242 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 219824708953
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
                                                                           (HeckeWeil.Money.payLeft _ _ _ q216 _ q241)
                                                                         have q243 := HeckeWeil.Money.payLeft _ _ _ q238 _ (HeckeWeil.Money.payLeft _ _ _ q113 _ q242)
                                                                         let q244 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 219824708953
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 6123133525000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005093467391436
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q216) + q113
                                                                         let q245 := q244 + q238
                                                                         have q246 := HeckeWeil.Money.payScale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041592000 40356 q239 q245
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q243
                                                                         let q247 := q237 + (q223 + (HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036143448000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 9578945301184511 0)) + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1088 0)))))
                                                                         let q248 := q244 + q247
                                                                         have q249 := HeckeWeil.Money.payScale 5431250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004517931 4000 q248 q245
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1088 0))
                                                                           (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 _ q238 q244 _
                                                                           (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 _ _ q237 _
                                                                           (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 _ _ q223 _ q178)))
                                                                         have q250 := HeckeWeil.Money.payLeaf 6123133525000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005093467391436 219183525000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000182325623436
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                         have q251 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 219824708953
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
                                                                           (HeckeWeil.Money.payLeft _ _ _ q216 _ q250)
                                                                         have q252 := HeckeWeil.Money.payLeft _ _ _ q247 _ (HeckeWeil.Money.payLeft _ _ _ q113 _ q251)
                                                                         let q253 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 219824708953
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 6342317050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005275793014872
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q216)
                                                                         let q254 := q253 + q113
                                                                         have q255 := HeckeWeil.Money.payScale 5431250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004517931 40356 q248
                                                                           (q254 + q247) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q252
                                                                         have q258 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log q9)) _ q140
                                                                         have q259 := HeckeWeil.Money.payLeft _ _ _
                                                                           (HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036143448000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 9578945301184511 0)) + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1088 0)))) _ q258
                                                                         have q260 := HeckeWeil.Money.payRight _ _ _ q254 _ (HeckeWeil.Money.payRight _ _ _ q237 _ q259)
                                                                         have q261 := HeckeWeil.Money.payRight _ _ _ q254 _ (@HeckeWeil.Money.payRight 219824708953 _ q77 q237 _ (@HeckeWeil.Money.payLeft 219824708953 _ _ _ _
                                                                           (@HeckeWeil.Money.payLeft 219824708953 _ q76 _ _ q226)))
                                                                         have q262 := HeckeWeil.Money.payLeft _ _ _ q77 _
                                                                           (@HeckeWeil.Money.payRight 17380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014457379200000000 _ _ q212 q33
                                                                           (@HeckeWeil.Money.payLeft 17380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014457379200000000 q72 q221 q236 q33
                                                                           (@HeckeWeil.Money.payLeaf 17380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014457379200000000 17380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014457379200000000 q33)))
                                                                         have q264 := HeckeWeil.Money.payRight _ _ _ q82 _
                                                                           (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 _ _ q56 q25
                                                                           (@HeckeWeil.Money.payLeft 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 _ q109 q57 q25
                                                                           (@HeckeWeil.Money.payLeaf 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 q25)))
                                                                         let q265 := q72 + q236
                                                                         let q266 := q212 + q265 + q77
                                                                         have q267 := HeckeWeil.Money.payLeft _ _ _ q266 _ (HeckeWeil.Money.payRight _ _ _ q253 _ q264)
                                                                         have q268 := HeckeWeil.Money.payLeft _ _ _ q265 _
                                                                           (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 _ q70 q68 q31
                                                                           (@HeckeWeil.Money.payLeft 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 q199 q69 _ q31 q194))
                                                                         have q269 := HeckeWeil.Money.payRight _ _ _ (q253 + q83) _ (HeckeWeil.Money.payLeft _ _ _ q77 _ q268)
                                                                         have q272 := HeckeWeil.Money.payLeft _ _ _ (q71 + q265 + q77) _
                                                                           (@HeckeWeil.Money.payLeft 17380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014457379200000000 q253 _ q83 q10
                                                                           (@HeckeWeil.Money.payRight 17380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014457379200000000 _ _ _ q10
                                                                           (@HeckeWeil.Money.payRight 17380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014457379200000000 q216 q64 _ q10 q209)))
                                                                         have q274 := HeckeWeil.Money.payLeaf 6342317050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002637896507436 2637896507436
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                         have q275 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 219824708953
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
                                                                           (HeckeWeil.Money.payLeft _ _ _ q64 _ q274)
                                                                         let q276 := q71 + (q72 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q73)) + q77
                                                                         have q277 := HeckeWeil.Money.payLeft _ _ _ q276 _ (HeckeWeil.Money.payLeft _ _ _ q83 _ q275)
                                                                         let q278 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 219824708953
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 6342317050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002637896507436
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q64) + q83
                                                                         let q279 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 219824708953
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 6342317050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005275793014872
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q64) + q83
                                                                         have q280 := HeckeWeil.Money.payScale 219824708953 12 (q278 + q276) (q279 + q276) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q277
                                                                         have q281 := HeckeWeil.Money.payRight _ _ _ q279 _ (@HeckeWeil.Money.payLeft 219824708953 _ _ q77 _ (@HeckeWeil.Money.payRight 219824708953 _ q265 q71 _
                                                                           (@HeckeWeil.Money.payRight 219824708953 _ q236 q72 _ q232)))
                                                                         have q282 := HeckeWeil.Money.payRight _ _ _ q278 _ (@HeckeWeil.Money.payLeft 219824708953 _ _ q77 _ (@HeckeWeil.Money.payRight 219824708953 _ q75 q71 _
                                                                           (@HeckeWeil.Money.payRight 219824708953 _ q74 q72 _ (HeckeWeil.Money.payLeft _ _ _ q73 _ q220))))
                                                                         have q283 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                         have q287 := HeckeWeil.Money.payLeaf 3171158525000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002637896507436 3171158525000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                         have q288 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 219824708953
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
                                                                           (HeckeWeil.Money.payLeft _ _ _ q64 _ q287)
                                                                         have q289 := HeckeWeil.Money.payLeft _ _ _ q78 _ (HeckeWeil.Money.payLeft _ _ _ q83 _ q288)
                                                                         let q290 := q130 + q83 + q78
                                                                         have q291 := HeckeWeil.Money.payScale 317115852500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000 q290
                                                                           (q278 + q78) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q289
                                                                         have q292 := HeckeWeil.Money.payScale 317115852500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6932 q290 q84 1
                                                                           (@HeckeWeil.Money.payLeft 2198247089530000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q78 _
                                                                           (@HeckeWeil.Money.payLeft 2198247089530000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q130 q66 q83 _
                                                                           (HeckeWeil.Money.payLeft _ _ _ q65 _ q125)))
                                                                         have q297 := fun (q16 : q19 = HeckeWeil.Money.scale 100 q20 → q22 = HeckeWeil.Money.scale 16000 q19 → q24 = -q22 → q25 = q26 → q28 = HeckeWeil.Money.scale 40000 q19 → q30 = -q28 → Real.log 1 = 0 → Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 87119999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 9578945301184511 0) → Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 9578945301184511 0) = HeckeWeil.Money.scale 43 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 1088 0) → Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0) = HeckeWeil.Money.scale 2 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + Real.log 1 → q31 = q32 → q33 = q10 → HeckeWeil.Money.scale 869 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) ≤ HeckeWeil.Money.scale 40356 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) → HeckeWeil.Money.scale 4000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 1088 0)) ≤ HeckeWeil.Money.scale 40356 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) → q33 ≤ q20 → q25 < q31 → 0 < q10 → q34 ≤ Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) (q35 : q25 < q31) (q36 : q33 ≤ q20) (q37 : q33 = q10) (q38 : q31 = q32) (q39 : Real.log (Real.exp
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ Real.log q9)
                                                                           (q40 : HeckeWeil.Money.scale 4000 (Real.log (HeckeWeil.Money.NormLemma.qp 1088 0)) ≤ HeckeWeil.Money.scale 40356 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                           (q41 : HeckeWeil.Money.scale 869 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) ≤ HeckeWeil.Money.scale 40356 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 1 0))) (q42 : Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0) = HeckeWeil.Money.scale 2 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + Real.log 1) (q43 : Real.log (HeckeWeil.Money.NormLemma.qp 9578945301184511 0) = HeckeWeil.Money.scale 43 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1088 0)) (q44 : Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 87119999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 9578945301184511 0)) (q45 : HeckeWeil.Money.scale 10000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q46 : Real.log 1 = 0) (q47 : Real.log (Real.exp
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                           (q48 : HeckeWeil.Money.scale 1
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                                                                           (q49 : q30 = -q28) (q50 : q28 = HeckeWeil.Money.scale 40000 q19) (q51 : q25 = q26) (q52 : q24 = -q22) (q53 : q22 = HeckeWeil.Money.scale 16000 q19)
                                                                           (q54 : q19 = HeckeWeil.Money.scale 100 q20) => have q87 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q85 (HeckeWeil.Money.payLeft _ _ _ q78 _ q86)
                                                                           (HeckeWeil.Money.flipEq _ _ q54) :); have q96 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q78 _ q89) q95
                                                                           (@HeckeWeil.Money.weakenEq q22 _ q53) :); have q104 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q99 (HeckeWeil.Money.payLeft _ _ _ q78 _ q103)
                                                                           (@HeckeWeil.Money.flipEq q24 _ q52) :); have q107 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                           (@HeckeWeil.Money.payScale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 2 _ _ q24
                                                                           (HeckeWeil.Money.payLeft _ _ _ q78 _ q103)) q106 (HeckeWeil.Money.flipEq _ _ q51) :); have q118 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q115 q117
                                                                           (@HeckeWeil.Money.flipEq q28 _ q50) :); have q119 := (HeckeWeil.Money.stepLL _ _ _ q104 (HeckeWeil.Money.stepLL _ _ _ q107 q118) :);
                                                                           have q120 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q87 q96) q119 :); have q123 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q122
                                                                           (@HeckeWeil.Money.payNeg 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 _ _ q28
                                                                           (@HeckeWeil.Money.payLeft 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 q114 _ _ q28
                                                                           (HeckeWeil.Money.payRight _ _ _ q66 _ q116))) (@HeckeWeil.Money.weakenEq q30 _ q49) :); have q138 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q133 q137
                                                                           (@HeckeWeil.Money.flipEq _ _ q48) :); have q143 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q129 _ q136) q142
                                                                           (@HeckeWeil.Money.flipEq _ _ q47) :); have q144 := (HeckeWeil.Money.stepLL _ _ _ q123 (HeckeWeil.Money.stepLL _ _ _ q138 q143) :);
                                                                           have q151 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q150
                                                                           (@HeckeWeil.Money.payZero 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 _)
                                                                           (HeckeWeil.Money.weakenEq _ _ q46) :); have q170 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q155 q169 (@HeckeWeil.Money.weakenEq _ _ q44) :);
                                                                           have q181 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q154 _ q168) q180 (@HeckeWeil.Money.weakenEq _ _ q43) :);
                                                                           have q182 := (HeckeWeil.Money.stepLL _ _ _ q151 (HeckeWeil.Money.stepLL _ _ _ q170 q181) :); have q183 := (HeckeWeil.Money.stepLL _ _ _ q120
                                                                           (HeckeWeil.Money.stepLL _ _ _ q144 q182) :); have q193 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                           (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 _ _ q174 _
                                                                           (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 _ _ q159 _
                                                                           (@HeckeWeil.Money.payLeft 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018071724000 q148 q161 _ _
                                                                           (HeckeWeil.Money.payRight _ _ _ q76 _ q157)))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q189 q192) (@HeckeWeil.Money.weakenEq _ _ q42) :);
                                                                           have q207 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q198 q206 (HeckeWeil.Money.weakenEq _ _ q38) :); have q218 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q213
                                                                           (HeckeWeil.Money.payRight _ _ _ q217 _ q214) (HeckeWeil.Money.flipEq _ _ q37) :); have q219 := (HeckeWeil.Money.stepLL _ _ _ q193
                                                                           (HeckeWeil.Money.stepLL _ _ _ q207 q218) :); have q256 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q240 q246 q41)
                                                                           (HeckeWeil.Money.payLe _ _ _ _ _ _ q249 q255 q40) :); have q263 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q254 _ q262)
                                                                           (@HeckeWeil.Money.payLeft 17380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014457379200000000 q254 _ _ q20
                                                                           (@HeckeWeil.Money.payRight 17380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014457379200000000 q113 _ q253 q20
                                                                           (@HeckeWeil.Money.payLeft 17380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014457379200000000 q81 q82 q110 q20 q62))) q36 :);
                                                                           have q270 := (HeckeWeil.Money.stepLT _ _ _ q263 (HeckeWeil.Money.payLt _ _ _ _ _ _ q267 q269 q35) :); have q271 := (HeckeWeil.Money.stepLT _ _ _
                                                                           (HeckeWeil.Money.payLe _ _ _ _ _ _ q260 q261 q39) q270 :); have q296 := (fun (q55 : 0 < q10) => have q235 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q230 q234
                                                                           (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.mulLogP _ q9 q55)) :); have q257 := (HeckeWeil.Money.stepLL _ _ _ q219 (HeckeWeil.Money.stepLL _ _ _ q235 q256) :);
                                                                           have q273 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                           (@HeckeWeil.Money.payZero 17380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014457379200000000 _) q272 q55 :);
                                                                           have q284 := (q16 q54 q53 q52 q51 q50 q49 q46 q44 q43 q42 q38 q37 q41 q40 q36 q35 q55 :); have q285 := (HeckeWeil.Money.Bridge.cmpLe _ q34 _
                                                                           (@HeckeWeil.Money.Bridge.dyadic _ q10 _ (@HeckeWeil.Money.Bridge.right q10) 12) _ _ _ q283 q55 q284 :); have q286 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                           (HeckeWeil.Money.payPlus _ _ _ _ _ _ q280 q281) q282 q285 :); have q293 := (HeckeWeil.Money.stepLT _ _ _ q286 (HeckeWeil.Money.payLt _ _ _ _ _ _ q291 q292 q45) :);
                                                                           have q294 := (HeckeWeil.Money.stepTT _ _ _ q271 (HeckeWeil.Money.stepTT _ _ _ q273 q293) :); have q295 := (HeckeWeil.Money.stepLT _ _ _ q183
                                                                           (HeckeWeil.Money.stepLT _ _ _ q257 q294) :); (HeckeWeil.Money.crash _ q295 :) :); (HeckeWeil.Money.refuteLt _ _ q296 :)
                                                                         let q316 := HeckeWeil.Money.scale 2780800000000 q10
                                                                         let q317 := HeckeWeil.Money.scale 507385364 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q316
                                                                         let q318 := HeckeWeil.Money.scale 3476000 (Real.log 1) + HeckeWeil.Money.scale 139040000000 q19
                                                                         let q319 := q317 + q318
                                                                         let q320 := HeckeWeil.Money.scale 6952000 q24
                                                                         let q321 := q320 + HeckeWeil.Money.scale 3476000 q25
                                                                         let q322 := HeckeWeil.Money.scale 6952000 q22
                                                                         have q323 := HeckeWeil.Money.payLeft _ _ _ q322 _ (HeckeWeil.Money.payLeaf 0 2780800000000 q20)
                                                                         have q324 := HeckeWeil.Money.payRight _ _ _ q319 _ (HeckeWeil.Money.payLeft _ _ _ q321 _ q323)
                                                                         let q325 := HeckeWeil.Money.scale 3476000 q28
                                                                         let q326 := q325 + HeckeWeil.Money.scale 3476000 q30
                                                                         let q327 := HeckeWeil.Money.scale 3476000 q31
                                                                         let q328 := q327 + HeckeWeil.Money.scale 3476000 (Real.log (HeckeWeil.Money.NormLemma.qp 87119999999999999999999999999999999999999999 0))
                                                                         let q329 := HeckeWeil.Money.scale 2780800000000 q33
                                                                         let q330 := q329 + HeckeWeil.Money.scale 3476000 (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0))
                                                                         let q331 := q330 + (HeckeWeil.Money.scale 6952000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 3476000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 9578945301184511 0)) + HeckeWeil.Money.scale 3476000 (Real.log (HeckeWeil.Money.NormLemma.qp 1088 0))))
                                                                         let q332 := q326 + q328 + q331
                                                                         let q333 := q79 + q322
                                                                         let q334 := q333 + q321
                                                                         let q335 := HeckeWeil.Money.scale 2780800000000 q20 + q322 + q321
                                                                         let q336 := q319 + q335 + q332
                                                                         have q337 := HeckeWeil.Money.payScale 27808000000 100 (q319 + q334 + q332) q336 q20 (HeckeWeil.Money.payLeft _ _ _ q332 _ q324)
                                                                         have q338 := HeckeWeil.Money.payLeft _ _ _ q334 _ (@HeckeWeil.Money.payRight 27808000000 q318 _ q317 q19 (@HeckeWeil.Money.payRight 27808000000 _ _ _ q19
                                                                           (@HeckeWeil.Money.payLeaf 139040000000 27808000000 q19)))
                                                                         have q340 := HeckeWeil.Money.payLeft _ _ _ q321 _ (@HeckeWeil.Money.payRight 6952000 _ q322 q79 q22 (@HeckeWeil.Money.payLeaf 0 6952000 q22))
                                                                         let q341 := q317 + (HeckeWeil.Money.scale 3476000 (Real.log 1) + HeckeWeil.Money.scale 166848000000 q19)
                                                                         have q342 := HeckeWeil.Money.payLeft _ _ _ q332 _ (HeckeWeil.Money.payRight _ _ _ q341 _ q340)
                                                                         let q343 := q91 + q321
                                                                         have q344 := HeckeWeil.Money.payLeaf 166848000000 111232000000 q19
                                                                         have q345 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3476000 (Real.log 1)) _ q344
                                                                         have q346 := HeckeWeil.Money.payLeft _ _ _ q343 _ (HeckeWeil.Money.payRight _ _ _ q317 _ q345)
                                                                         let q347 := q317 + (HeckeWeil.Money.scale 3476000 (Real.log 1) + HeckeWeil.Money.scale 278080000000 q19)
                                                                         have q348 := HeckeWeil.Money.payScale 6952000 16000 (q341 + q343 + q332) (q347 + q343 + q332) q19 (HeckeWeil.Money.payLeft _ _ _ q332 _ q346)
                                                                         have q350 := HeckeWeil.Money.payRight _ _ _ q347 _ (@HeckeWeil.Money.payRight 6952000 q321 _ q333 q24 (@HeckeWeil.Money.payLeft 6952000 q320 _ _ q24
                                                                           (@HeckeWeil.Money.payLeaf 6952000 6952000 q24)))
                                                                         have q352 := HeckeWeil.Money.payRight _ _ _ q347 _ (@HeckeWeil.Money.payRight 3476000 q321 _ q333 q25 (@HeckeWeil.Money.payRight 3476000 _ _ q320 q25
                                                                           (@HeckeWeil.Money.payLeaf 3476000 3476000 q25)))
                                                                         let q355 := q333 + (q320 + HeckeWeil.Money.scale 6952000 q25)
                                                                         have q356 := HeckeWeil.Money.payLeft _ _ _ q355 _ (@HeckeWeil.Money.payRight 139040000000 q318 _ q317 q19 (@HeckeWeil.Money.payRight 139040000000 _ _ _ q19
                                                                           (@HeckeWeil.Money.payLeaf 139040000000 139040000000 q19)))
                                                                         let q357 := q319 + q355
                                                                         have q358 := HeckeWeil.Money.payScale 3476000 40000 (q357 + q332) (q347 + q355 + q332) q19 (HeckeWeil.Money.payLeft _ _ _ q332 _ q356)
                                                                         have q359 := HeckeWeil.Money.payLeft _ _ _ q331 _ (@HeckeWeil.Money.payLeft 3476000 q326 _ q328 q28 (@HeckeWeil.Money.payLeft 3476000 q325 _ _ q28
                                                                           (@HeckeWeil.Money.payLeaf 3476000 3476000 q28)))
                                                                         have q361 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6952000 q28) _ (HeckeWeil.Money.payLeaf 0 3476000 q30)
                                                                         have q362 := HeckeWeil.Money.payLeft _ _ _ q331 _ (HeckeWeil.Money.payLeft _ _ _ q328 _ q361)
                                                                         have q363 := HeckeWeil.Money.payLeft _ _ _ q331 _ (@HeckeWeil.Money.payLeft 3476000 _ _ q328 q28 (@HeckeWeil.Money.payLeft 3476000 q325 _ q127 q28
                                                                           (@HeckeWeil.Money.payLeaf 3476000 3476000 q28)))
                                                                         have q364 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q357 _ q363)
                                                                         have q366 := HeckeWeil.Money.payLeft _ _ _ q355 _ (@HeckeWeil.Money.payRight 3476000 _ q318 q317 _ (@HeckeWeil.Money.payLeft 3476000 _ _ _ _
                                                                           (@HeckeWeil.Money.payLeaf 0 3476000 _)))
                                                                         let q367 := q325 + q127
                                                                         have q368 := HeckeWeil.Money.payLeft _ _ _ (q367 + q328 + q331) _ q366
                                                                         have q370 := HeckeWeil.Money.payLeft _ _ _ q331 _ (@HeckeWeil.Money.payRight 3476000 _ q328 q367 _ (@HeckeWeil.Money.payRight 3476000 _ _ q327 _
                                                                           (@HeckeWeil.Money.payLeaf 0 3476000 _)))
                                                                         let q371 := HeckeWeil.Money.scale 0 (Real.log 1) + HeckeWeil.Money.scale 139040000000 q19
                                                                         let q372 := q317 + q371 + q355
                                                                         let q373 := q367 + (q327 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 87119999999999999999999999999999999999999999 0)))
                                                                         have q374 := HeckeWeil.Money.payLeaf 3476000 3476000 (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0))
                                                                         have q375 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6952000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 3476000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 9578945301184511 0)) + HeckeWeil.Money.scale 3476000 (Real.log (HeckeWeil.Money.NormLemma.qp 1088 0)))) _
                                                                           (HeckeWeil.Money.payRight _ _ _ q329 _ q374)
                                                                         have q376 := HeckeWeil.Money.payRight _ _ _ q372 _ (HeckeWeil.Money.payRight _ _ _ q373 _ q375)
                                                                         let q377 := q329 + HeckeWeil.Money.scale 6952000 (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0))
                                                                         let q378 := q373 + (q377 + (HeckeWeil.Money.scale 6952000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 3476000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 9578945301184511 0)) + HeckeWeil.Money.scale 3476000 (Real.log (HeckeWeil.Money.NormLemma.qp 1088 0)))))
                                                                         let q379 := q372 + q378
                                                                         have q380 := HeckeWeil.Money.payScale 3476000 1 (q372 + (q373 + q331)) q379 (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) q376
                                                                         have q381 := HeckeWeil.Money.payLeaf 3476000 3476000 (Real.log (HeckeWeil.Money.NormLemma.qp 9578945301184511 0))
                                                                         have q382 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3476000 (Real.log (HeckeWeil.Money.NormLemma.qp 1088 0))) _ q381
                                                                         have q383 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6952000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q382
                                                                         have q384 := HeckeWeil.Money.payRight _ _ _ q373 _ (HeckeWeil.Money.payRight _ _ _ q377 _ q383)
                                                                         have q385 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q380 (HeckeWeil.Money.payRight _ _ _ q372 _ q384)
                                                                         have q387 := HeckeWeil.Money.payLeft _ _ _ q355 _ (@HeckeWeil.Money.payLeft 149468000 q317 _ q371 _ (@HeckeWeil.Money.payLeft 149468000 _ _ q316 _
                                                                           (@HeckeWeil.Money.payLeaf 507385364 149468000 _)))
                                                                         let q388 := HeckeWeil.Money.scale 656853364 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q316
                                                                         let q389 := q388 + q371 + q355
                                                                         have q390 := HeckeWeil.Money.payScale 3476000 43 q379 (q389 + q378) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q378 _ q387)
                                                                         have q391 := HeckeWeil.Money.payLeaf 3476000 3476000 (Real.log (HeckeWeil.Money.NormLemma.qp 1088 0))
                                                                         have q392 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3476000 (Real.log (HeckeWeil.Money.NormLemma.qp 9578945301184511 0))) _ q391
                                                                         have q393 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6952000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q392
                                                                         have q394 := HeckeWeil.Money.payRight _ _ _ q373 _ (HeckeWeil.Money.payRight _ _ _ q377 _ q393)
                                                                         have q395 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q390 (HeckeWeil.Money.payRight _ _ _ q389 _ q394)
                                                                         have q399 := HeckeWeil.Money.payLeaf 6952000 6952000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))
                                                                         have q400 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3476000 (Real.log (HeckeWeil.Money.NormLemma.qp 9578945301184511 0)) + HeckeWeil.Money.scale 6952000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1088 0))) _ q399
                                                                         have q401 := HeckeWeil.Money.payRight _ _ _ q373 _ (HeckeWeil.Money.payRight _ _ _ q330 _ q400)
                                                                         let q402 := q330 + (HeckeWeil.Money.scale 13904000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 3476000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 9578945301184511 0)) + HeckeWeil.Money.scale 6952000 (Real.log (HeckeWeil.Money.NormLemma.qp 1088 0))))
                                                                         let q403 := q373 + q402
                                                                         have q404 := HeckeWeil.Money.payScale 3476000 2 (q389 + (q373 + (q330 + (HeckeWeil.Money.scale 6952000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 3476000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 9578945301184511 0)) + HeckeWeil.Money.scale 6952000 (Real.log (HeckeWeil.Money.NormLemma.qp 1088 0))))))) (q389 + q403) (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) (HeckeWeil.Money.payRight _ _ _ q389 _ q401)
                                                                         have q405 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 139040000000 q19) _ (HeckeWeil.Money.payLeaf 0 3476000 (Real.log 1))
                                                                         have q406 := HeckeWeil.Money.payLeft _ _ _ q355 _ (HeckeWeil.Money.payRight _ _ _ q388 _ q405)
                                                                         have q407 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q404 (HeckeWeil.Money.payLeft _ _ _ q403 _ q406)
                                                                         have q409 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 87119999999999999999999999999999999999999999 0))) _
                                                                           (HeckeWeil.Money.payLeaf 0 3476000 q31)
                                                                         have q410 := HeckeWeil.Money.payLeft _ _ _ q402 _ (HeckeWeil.Money.payRight _ _ _ q367 _ q409)
                                                                         let q411 := q388 + q318 + q355
                                                                         have q412 := HeckeWeil.Money.payLeaf 0 3476000 (Real.log (HeckeWeil.Money.NormLemma.qp 87119999999999999999999999999999999999999999 0))
                                                                         have q413 := HeckeWeil.Money.payRight _ _ _ q367 _ (HeckeWeil.Money.payRight _ _ _ q199 _ q412)
                                                                         have q414 := HeckeWeil.Money.payRight _ _ _ q411 _ (HeckeWeil.Money.payLeft _ _ _ q402 _ q413)
                                                                         have q415 := HeckeWeil.Money.payLeft _ _ _ (q199 + HeckeWeil.Money.scale 3476000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 87119999999999999999999999999999999999999999 0))) _ (@HeckeWeil.Money.payRight 3476000 q127 _ q325 q30
                                                                           (HeckeWeil.Money.payLeaf 0 3476000 q30))
                                                                         have q416 := HeckeWeil.Money.payRight _ _ _ q411 _ (HeckeWeil.Money.payLeft _ _ _ q402 _ q415)
                                                                         have q418 := HeckeWeil.Money.payLeft _ _ _ q355 _ (@HeckeWeil.Money.payLeft 2780800000000 _ q388 q318 q10 (@HeckeWeil.Money.payRight 2780800000000 q215 q316 _ q10
                                                                           (@HeckeWeil.Money.payLeaf 0 2780800000000 q10)))
                                                                         let q419 := q326 + (q199 + HeckeWeil.Money.scale 3476000 (Real.log (HeckeWeil.Money.NormLemma.qp 87119999999999999999999999999999999999999999 0)))
                                                                         have q420 := HeckeWeil.Money.payLeft _ _ _ (q419 + q402) _ q418
                                                                         have q421 := HeckeWeil.Money.payLeaf 2780800000000 2780800000000 q33
                                                                         have q422 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3476000 (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0))) _ q421
                                                                         have q423 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 13904000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 3476000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 9578945301184511 0)) + HeckeWeil.Money.scale 6952000 (Real.log (HeckeWeil.Money.NormLemma.qp 1088 0)))) _ q422
                                                                         let q424 := HeckeWeil.Money.scale 656853364 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q215 + q318 + q355
                                                                         have q425 := HeckeWeil.Money.payRight _ _ _ q424 _ (HeckeWeil.Money.payRight _ _ _ q419 _ q423)
                                                                         let q427 := HeckeWeil.Money.scale 5561600000000 q33 + HeckeWeil.Money.scale 3476000 (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0))
                                                                         let q428 := q419 + (q427 + (HeckeWeil.Money.scale 6952000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 3476000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 9578945301184511 0)) + HeckeWeil.Money.scale 6952000 (Real.log (HeckeWeil.Money.NormLemma.qp 1088 0)))))
                                                                         let q429 := q424 + q428
                                                                         have q430 := HeckeWeil.Money.payScale 8000 869 q429 (q424 + (q419 + (q427 + (HeckeWeil.Money.scale 13904000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 3476000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 9578945301184511 0)) + HeckeWeil.Money.scale 6952000 (Real.log (HeckeWeil.Money.NormLemma.qp 1088 0))))))) (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) (@HeckeWeil.Money.payRight 6952000 _ _ q424 _ (@HeckeWeil.Money.payRight 6952000 _ _ q419 _
                                                                           (@HeckeWeil.Money.payRight 6952000 _ _ _ _ q400)))
                                                                         have q431 := HeckeWeil.Money.payLeaf 656853364 322848000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                         have q432 := HeckeWeil.Money.payLeft _ _ _ q318 _ (HeckeWeil.Money.payLeft _ _ _ q215 _ q431)
                                                                         have q433 := HeckeWeil.Money.payLeft _ _ _ q428 _ (HeckeWeil.Money.payLeft _ _ _ q355 _ q432)
                                                                         let q434 := HeckeWeil.Money.scale 979701364 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q215 + q318 + q355
                                                                         let q435 := q434 + q428
                                                                         have q436 := HeckeWeil.Money.payScale 8000 40356 q429 q435 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q433
                                                                         let q439 := q419 + (q427 + (HeckeWeil.Money.scale 6952000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 3476000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 9578945301184511 0)) + HeckeWeil.Money.scale 3476000 (Real.log (HeckeWeil.Money.NormLemma.qp 1088 0)))))
                                                                         let q440 := q434 + q439
                                                                         have q441 := HeckeWeil.Money.payScale 869 4000 q440 q435 (Real.log (HeckeWeil.Money.NormLemma.qp 1088 0)) (@HeckeWeil.Money.payRight 3476000 _ q428 q434 _
                                                                           (@HeckeWeil.Money.payRight 3476000 _ _ q419 _ (@HeckeWeil.Money.payRight 3476000 _ _ q427 _ q393)))
                                                                         have q442 := HeckeWeil.Money.payLeaf 979701364 35069364 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                         have q443 := HeckeWeil.Money.payLeft _ _ _ q318 _ (HeckeWeil.Money.payLeft _ _ _ q215 _ q442)
                                                                         have q444 := HeckeWeil.Money.payLeft _ _ _ q439 _ (HeckeWeil.Money.payLeft _ _ _ q355 _ q443)
                                                                         let q445 := HeckeWeil.Money.scale 1014770728 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q215 + q318
                                                                         let q446 := q445 + q355
                                                                         have q447 := HeckeWeil.Money.payScale 869 40356 q440 (q446 + q439) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q444
                                                                         have q450 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2780800000000 q20 + q322) _ (@HeckeWeil.Money.payRight 3476000 _ _ q320 q25
                                                                           (@HeckeWeil.Money.payLeaf 3476000 3476000 q25))
                                                                         let q451 := q419 + q331
                                                                         have q452 := HeckeWeil.Money.payLeft _ _ _ q451 _ (HeckeWeil.Money.payRight _ _ _ q445 _ q450)
                                                                         have q453 := HeckeWeil.Money.payRight _ _ _ (q445 + q335) _ (@HeckeWeil.Money.payLeft 3476000 q419 _ q331 q31 (@HeckeWeil.Money.payRight 3476000 _ q328 q326 q31
                                                                           (@HeckeWeil.Money.payLeft 3476000 q199 q327 _ q31 (HeckeWeil.Money.payLeaf 0 3476000 q31))))
                                                                         have q454 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1014770728 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                                           (HeckeWeil.Money.payLeaf 0 702549549056 q10)
                                                                         have q455 := HeckeWeil.Money.payLeft _ _ _ q335 _ (HeckeWeil.Money.payLeft _ _ _ q318 _ q454)
                                                                         have q457 := HeckeWeil.Money.payLeaf 507385364 507385364 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                         have q458 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 702549549056 q10) _ q457
                                                                         have q459 := HeckeWeil.Money.payLeft _ _ _ q335 _ (HeckeWeil.Money.payLeft _ _ _ q318 _ q458)
                                                                         have q460 := HeckeWeil.Money.payLeft _ _ _ q335 _ (@HeckeWeil.Money.payLeft 2078250450944 _ q317 q318 q10 (@HeckeWeil.Money.payRight 2078250450944 _ q316 _ q10
                                                                           (@HeckeWeil.Money.payLeaf 702549549056 2078250450944 q10)))
                                                                         have q461 := HeckeWeil.Money.payScale 507385364 4096 (HeckeWeil.Money.scale 507385364 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 702549549056 q10 + q318 + q335 + q332) q336 q10 (HeckeWeil.Money.payLeft _ _ _ q332 _ q460)
                                                                         have q467 := fun (q298 : q19 = HeckeWeil.Money.scale 100 q20) (q299 : q22 = HeckeWeil.Money.scale 16000 q19) (q300 : q24 = -q22) (q301 : q25 = q26)
                                                                           (q302 : q28 = HeckeWeil.Money.scale 40000 q19) (q303 : q30 = -q28) (q304 : Real.log 1 = 0) (q305 : Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 87119999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 9578945301184511 0)) (q306 : Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 9578945301184511 0) = HeckeWeil.Money.scale 43 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 1088 0)) (q307 : Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0) = HeckeWeil.Money.scale 2 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + Real.log 1) (q308 : q31 = q32) (q309 : q33 = q10) (q310 : HeckeWeil.Money.scale 869 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) ≤ HeckeWeil.Money.scale 40356 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q311 : HeckeWeil.Money.scale 4000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1088 0)) ≤ HeckeWeil.Money.scale 40356 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q312 : q33 ≤ q20) (q313 : q25 < q31)
                                                                           (q314 : 0 < q10) => have q339 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q337 (HeckeWeil.Money.payLeft _ _ _ q332 _ q338) (HeckeWeil.Money.flipEq _ _ q298) :);
                                                                           have q349 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q342 q348 (@HeckeWeil.Money.weakenEq q22 _ q299) :); have q351 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                           (@HeckeWeil.Money.payNeg 6952000 _ _ q22 (@HeckeWeil.Money.payLeft 6952000 _ _ q332 q22 (@HeckeWeil.Money.payRight 6952000 q343 q334 q347 q22 q340)))
                                                                           (HeckeWeil.Money.payLeft _ _ _ q332 _ q350) (@HeckeWeil.Money.flipEq q24 _ q300) :); have q353 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                           (@HeckeWeil.Money.payScale 3476000 2 _ _ q24 (HeckeWeil.Money.payLeft _ _ _ q332 _ q350)) (HeckeWeil.Money.payLeft _ _ _ q332 _ q352)
                                                                           (HeckeWeil.Money.flipEq _ _ q301) :); have q354 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q339 q349)
                                                                           (HeckeWeil.Money.stepLL _ _ _ q351 q353) :); have q360 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q358 (HeckeWeil.Money.payRight _ _ _ q357 _ q359)
                                                                           (@HeckeWeil.Money.flipEq q28 _ q302) :); have q365 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q357 _ q362) q364
                                                                           (@HeckeWeil.Money.weakenEq q30 _ q303) :); have q369 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q368 (@HeckeWeil.Money.payZero 3476000 _)
                                                                           (HeckeWeil.Money.weakenEq _ _ q304) :); have q386 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q372 _ q370) q385
                                                                           (@HeckeWeil.Money.weakenEq _ _ q305) :); have q396 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q372 _ q384) q395
                                                                           (@HeckeWeil.Money.weakenEq _ _ q306) :); have q397 := (HeckeWeil.Money.stepLL _ _ _ q369 (HeckeWeil.Money.stepLL _ _ _ q386 q396) :);
                                                                           have q398 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q360 q365) q397 :); have q408 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                           (@HeckeWeil.Money.payRight 3476000 _ _ q389 _ (@HeckeWeil.Money.payRight 3476000 _ _ q373 _ (@HeckeWeil.Money.payLeft 3476000 q330 q377 _ _
                                                                           (HeckeWeil.Money.payRight _ _ _ q329 _ q374)))) q407 (@HeckeWeil.Money.weakenEq _ _ q307) :); have q417 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                           (HeckeWeil.Money.payRight _ _ _ q411 _ q410) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q414 q416) (HeckeWeil.Money.weakenEq _ _ q308) :);
                                                                           have q426 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q420 q425 (HeckeWeil.Money.flipEq _ _ q309) :); have q437 := (HeckeWeil.Money.stepLL _ _ _ q426
                                                                           (HeckeWeil.Money.payLe _ _ _ _ _ _ q430 q436 q310) :); have q438 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q408 q417) q437 :);
                                                                           have q448 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2780800000000 _ q439 q446 q33 (@HeckeWeil.Money.payRight 2780800000000 q331 _ q419 q33
                                                                           (@HeckeWeil.Money.payLeft 2780800000000 q330 q427 _ q33 q422))) (@HeckeWeil.Money.payLeft 2780800000000 q446 _ _ q20
                                                                           (@HeckeWeil.Money.payRight 2780800000000 q355 _ q445 q20 (@HeckeWeil.Money.payLeft 2780800000000 q333 _ _ q20 q323))) q312 :);
                                                                           have q449 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q441 q447 q311) q448 :); have q456 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                           (@HeckeWeil.Money.payZero 702549549056 _) (HeckeWeil.Money.payLeft _ _ _ q332 _ q455) q314 :); have q466 := (fun (q315 : Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 1 0) < q34) => have q462 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q332 _ q459) q461 q315 :);
                                                                           have q463 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q452 q453 q313) (HeckeWeil.Money.stepTT _ _ _ q456 q462) :);
                                                                           have q464 := (HeckeWeil.Money.stepLT _ _ _ q438 (HeckeWeil.Money.stepLT _ _ _ q449 q463) :); have q465 := (HeckeWeil.Money.stepLT _ _ _
                                                                           (HeckeWeil.Money.stepLL _ _ _ q354 q398) q464 :); (HeckeWeil.Money.crash _ q465 :) :); (HeckeWeil.Money.refuteLt _ _ q466 :)
                                                                         have q468 := HeckeWeil.Money.DB.rpPos _ q9 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                         have q469 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q9)
                                                                         have q470 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q469
                                                                         have q471 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q470
                                                                         have q472 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q17) q471
                                                                         have q473 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.Translate.yes _ _ q472 (r_eq u))
                                                                         have q474 := HeckeWeil.Money.DB.evenPos _ 100 (HeckeWeil.Money.stepTL _ _ _ q468 q473)
                                                                         have q475 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q21) (HeckeWeil.Money.DB.evenPos _ 16000 q474)
                                                                         have q476 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                         have q477 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
                                                                         have q478 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
                                                                         have q479 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
                                                                         have q480 := HeckeWeil.Money.NormLemma.tr _ _ _ q477 (HeckeWeil.Money.NormLemma.tr _ _ _ q478 q479)
                                                                         have q481 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q480
                                                                         have q482 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q481
                                                                         have q483 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                                                                         have q484 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q482 q483)
                                                                         have q485 := HeckeWeil.Money.NormLemma.co Neg.neg _ _ (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                                           (@HeckeWeil.Money.NormLemma.qp_nat 63) q484) (@HeckeWeil.Money.NormLemma.qp_mul 63 0 99999999999999999999 0 6399999999999999999999 0 rfl))
                                                                         have q486 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q484) q485
                                                                         have q487 := HeckeWeil.Money.NormLemma.qp_add 99999999999999999999 0 6399999999999999999999 0 6499999999999999999999 0 rfl
                                                                         have q488 := HeckeWeil.Money.NormLemma.tr _ _ _ q486 (HeckeWeil.Money.NormLemma.plboth _ _ _ q487)
                                                                         have q489 := HeckeWeil.Money.NormLemma.nene (HeckeWeil.Money.NormLemma.qp 6499999999999999999999 0)
                                                                         have q490 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q488) q489
                                                                         have q491 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q484 q490
                                                                         have q492 := HeckeWeil.Money.NormLemma.qp_add 99999999999999999999 0 6499999999999999999999 0 6599999999999999999999 0 rfl
                                                                         have q493 := HeckeWeil.Money.NormLemma.tr _
                                                                           (OfScientific.ofScientific 1 false 20 + -(-OfScientific.ofScientific 1 false 20 + -(64 * OfScientific.ofScientific 1 false 20))) _ (HeckeWeil.Money.Translate.rsub C0
                                                                           (-C0 + -r0)) (HeckeWeil.Money.NormLemma.tr _ _ _ q491 q492)
                                                                         have q494 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q493 (HeckeWeil.Money.NormLemma.qp_nat 1)
                                                                         have q495 := HeckeWeil.Money.NormLemma.tr _ _ _ q494 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 1)
                                                                           (@HeckeWeil.Money.NormLemma.qp_pow 6599999999999999999999 0 2 43559999999999999999999999999999999999999999 0 rfl))
                                                                         have q496 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) q495
                                                                         have q497 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q496
                                                                         have q498 := HeckeWeil.Money.NormLemma.qp_mul 1 0 43559999999999999999999999999999999999999999 0 87119999999999999999999999999999999999999999 0 rfl
                                                                         have q499 := HeckeWeil.Money.Translate.rdiv 1 (P u ^ (20 * A) :)
                                                                         have q500 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q17) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                                                         have q501 := HeckeWeil.Money.NormLemma.tr _ _ _ q500 (HeckeWeil.Money.NormLemma.rpnat q17 99)
                                                                         have q502 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q17 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) q501
                                                                         have q503 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 19) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                                                                         have q504 := HeckeWeil.Money.NormLemma.qp_mul 19 0 1999 0 39999 0 rfl
                                                                         have q505 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 20 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 20 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q503 q504)
                                                                         have q506 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q502 q505
                                                                         have q507 := HeckeWeil.Money.NormLemma.tr _ _ _ q506 (HeckeWeil.Money.NormLemma.rpnat q18 39999)
                                                                         have q508 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 20) * A)) :) _
                                                                           (HeckeWeil.Money.Translate.rpowN (P u) (20 * A)) q507
                                                                         have q509 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q508)
                                                                         have q510 := HeckeWeil.Money.NormLemma.tr _ _ _ q509 (HeckeWeil.Money.NormLemma.ti1' q29)
                                                                         have q511 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q497 q498) (HeckeWeil.Money.NormLemma.tr _ _ _ q499 q510)
                                                                         have q512 := HeckeWeil.Money.Translate.rdiv 1 (P u ^ (8 * A) :)
                                                                         have q513 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 7) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                                                                         have q514 := HeckeWeil.Money.NormLemma.qp_mul 7 0 1999 0 15999 0 rfl
                                                                         have q515 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 8 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 8 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q513 q514)
                                                                         have q516 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q502 q515
                                                                         have q517 := HeckeWeil.Money.NormLemma.tr _ _ _ q516 (HeckeWeil.Money.NormLemma.rpnat q18 15999)
                                                                         have q518 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 8) * A)) :) _
                                                                           (HeckeWeil.Money.Translate.rpowN (P u) (8 * A)) q517
                                                                         have q519 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q518)
                                                                         have q520 := HeckeWeil.Money.NormLemma.tr _ _ _ q519 (HeckeWeil.Money.NormLemma.ti1' q23)
                                                                         have q521 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q512 q520) (HeckeWeil.Money.NormLemma.qp_nat 1)
                                                                         have q522 := HeckeWeil.Money.NormLemma.tr _ _ _ q521 (HeckeWeil.Money.NormLemma.rpnat q23 1)
                                                                         have q523 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) q522
                                                                         have q524 := HeckeWeil.Money.Translate.r_le q3 _ _ _ q511 q523
                                                                         have q527 := HeckeWeil.Money.NormLemma.ticomm q9 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                         have q528 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                         have q530 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                                           (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                                           (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                                         have q531 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q530
                                                                         have q532 := HeckeWeil.Money.NormLemma.tr _ _ _ q531 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                                         have q533 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q532
                                                                         have q534 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q533) (HeckeWeil.Money.NormLemma.rr q9)
                                                                         have q535 := HeckeWeil.Money.DB.logPosLe _ _ (@Real.exp_pos _) (HeckeWeil.Money.Translate.yes _ _ q534 (t_big u))
                                                                         have q536 := HeckeWeil.Money.LogConst.powBound 1088 1 4000 40356 rfl
                                                                         have q537 := HeckeWeil.Money.LogConst.powBound 95367431640624 1 869 40356 rfl
                                                                         have q538 := HeckeWeil.Money.LogConst.splitLog 9094947017729282379150390624 95367431640624 2 0 rfl
                                                                         have q539 := HeckeWeil.Money.LogConst.splitLog 9578945301184511 1 43 1088 rfl
                                                                         have q540 := HeckeWeil.Money.LogConst.splitLog 87119999999999999999999999999999999999999999 9094947017729282379150390624 1 9578945301184511 rfl
                                                                         have q541 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                                                                         have q546 := fun (q1 : (¬q3 ≤ (1 / P u ^ (8 * A)) ^ 2 :)) => have q525 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q524 q1) :);
                                                                           have q526 := (HeckeWeil.Money.DB.logPosLt _ _ (HeckeWeil.Money.DB.evenPos _ 2 q475) q525 :); have q529 := (HeckeWeil.Money.DB.mulLogP _ _
                                                                           (@HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.DB.evenNN q23 1) q525) :); have q542 := (HeckeWeil.Money.protectCut _ q297 (HeckeWeil.Money.protectCut _ q467) q526
                                                                           (HeckeWeil.Money.DB.logPosLe _ _ q468 q473) (HeckeWeil.Money.DB.rpLog _ _ _ q527 q528) q529 q535 q536 q537 q538 q539 q540 HeckeWeil.Money.LogConst.upper Real.log_one
                                                                           (@Real.log_exp _) q541 (Real.log_inv q27) (HeckeWeil.Money.DB.powLog q18 40000) (HeckeWeil.Money.DB.powLog q23 2) (Real.log_inv q21)
                                                                           (HeckeWeil.Money.DB.powLog q18 16000) (HeckeWeil.Money.DB.powLog q17 100) :); have q543 := (HeckeWeil.Money.protectCut _ q15 q542 (@HeckeWeil.Money.stepTL _ _ q9
                                                                           (@Real.exp_pos _) (HeckeWeil.Money.Translate.yes _ _ q534 (t_big u))) :); have q544 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q7
                                                                           (@HeckeWeil.Money.payZero 10000 _) q543 :); have q545 := (HeckeWeil.Money.stepTT _ _ _ q4 (HeckeWeil.Money.stepTL _ _ _ q5 q544) :); (HeckeWeil.Money.crash _ q545 :)
                                                                         exact Classical.byContradiction q546))

end Tape


namespace Arch.Prepared

variable [FlagTheory.{1}] {E : Geo} {u : Param} {D : ActData E u} {s : ℝ}
    {S : Square D.script} {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} {J : ArchKit D.arena}
    {W : Workshop D s} {M : Type} {l : Layout u M}
    {N : ℕ} [NeZero N] {y z : F t.Cut}

variable (p : Prepared t m J W l N y z) {R R' : D.script.R}


variable (fine : u.P ^ (100*A) ≤ N) {swt : Switch D.arena M}

include fine

lemma step (h : Eligible D.n l.safe R) (h' : Eligible D.n l.safe R')
    (tx : Tri W R) (k : Step W J l swt R R') :
    gap (unwarp (t.act R) p.padOffset) (unwarp (t.act R') p.padOffset) ≤
      1 / u.P ^ (7*A) := by
  rcases k with ⟨i,P,Q,a,b,e⟩ | ⟨Q,a,b,c,d,e,f⟩
  · rw [← gap_warp (t.act R'), warp_unwarp]
    refine (gap_le_d1 ..).trans ((d1_le ..).trans ?_)
    rw [t.rate_cut, Real.sqrt_one, one_mul]
    have s := t.turn_plain a.toPlain
    have q := t.turn_plain b.toPlain
    have j := t.turn_eligible (W.testO_eligible J l i (swt.β (some i)))
    have r := t.turn_eligible h
    have near := (t.turn_eligible h').near (((s.mul j).mul q).mul r)
      e (p.padOffset_cap.unwarp (t.act R))
    rw [((s.mul j).mul q).warp_mul r, warp_unwarp, (s.mul j).warp_mul q, p.warp_side b,
      s.warp_mul j] at near
    have le := (dist_warp (t.act P) _ _).trans_le
      (p.test_pad i _ (swt.β_bound (some i)))
    rw [p.warp_side a] at le
    exact (dist_triangle ..).trans ((add_le_add near le).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                                    let qq2 := 1 / Param.P u ^ (8 * A)
                                                                    let qq3 : ℝ := Nat.cast u.t
                                                                    let qq4 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq3
                                                                    let qq5 := HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000000 qq4
                                                                    let qq6 := HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq5
                                                                    let qq7 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq6
                                                                    let qq8 : ℝ := Nat.cast (Param.r u)
                                                                    let qq9 := qq8 ^ 100
                                                                    let qq10 := Real.log qq9
                                                                    let qq11 := HeckeWeil.Money.scale 136112946768375385385349842972707284582399999999999999999999999999999999999999999999999999999999998787015863578945915599916339364421762715484160000 qq10
                                                                    let qq12 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1) + qq11
                                                                    let qq13 := Real.log qq8
                                                                    have qq14 := HeckeWeil.Money.payLeaf 0 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000000 qq13
                                                                    let qq15 := qq9 ^ 14000
                                                                    let qq16 := Real.log qq15
                                                                    let qq17 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 qq16
                                                                    have qq18 := HeckeWeil.Money.payRight _ _ _ qq12 _ (HeckeWeil.Money.payLeft _ _ _ qq17 _ qq14)
                                                                    let qq19 := qq15⁻¹
                                                                    let qq20 := Real.log qq19
                                                                    let qq21 := qq9 ^ 16000
                                                                    let qq22 := Real.log qq21
                                                                    let qq23 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 qq22
                                                                    let qq24 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 qq20 + qq23
                                                                    let qq25 := qq21⁻¹
                                                                    let qq26 := Real.log qq25
                                                                    let qq27 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq3)
                                                                    let qq28 := HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000000 qq27
                                                                    let qq29 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 qq26 + qq28
                                                                    let qq30 := qq24 + qq29
                                                                    let qq31 := Real.log qq4
                                                                    let qq32 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 qq31
                                                                    let qq33 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq32
                                                                    let qq34 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log qq3)
                                                                    let qq35 := qq34 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.exp
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                                    let qq36 := qq33 + qq35
                                                                    let qq37 := qq30 + qq36
                                                                    have qq38 := HeckeWeil.Money.payLeft _ _ _ qq37 _ (HeckeWeil.Money.payRight _ _ _ qq7 _ qq18)
                                                                    let qq39 := HeckeWeil.Money.scale 0 qq13
                                                                    let qq40 := qq39 + qq17
                                                                    let qq41 := qq12 + qq40
                                                                    let qq42 := qq7 + qq41
                                                                    let qq43 := HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000000 qq13 + qq17
                                                                    let qq44 := qq12 + qq43
                                                                    let qq45 := qq7 + qq44
                                                                    have qq46 := HeckeWeil.Money.payScale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520000 100
                                                                      (qq42 + qq37) (qq45 + qq37) qq13 qq38
                                                                    have qq47 := HeckeWeil.Money.payRight _ _ _ qq7 _
                                                                      (@HeckeWeil.Money.payLeft 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520000 qq12 _ qq40 qq10
                                                                      (@HeckeWeil.Money.payRight 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520000 qq11 _ _ qq10
                                                                      (@HeckeWeil.Money.payLeaf 136112946768375385385349842972707284582399999999999999999999999999999999999999999999999999999999998787015863578945915599916339364421762715484160000 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520000 qq10)))
                                                                    have qq48 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog qq8 100)
                                                                    have qq49 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq46 (HeckeWeil.Money.payLeft _ _ _ qq37 _ qq47) qq48
                                                                    have qq50 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                                      (Real.log 1) + HeckeWeil.Money.scale 153127065114422308558518573344295695155199999999999999999999999999999999999999999999999999999999998635392846526314155049905881784974483054919680000 qq10) _
                                                                      (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ qq17 qq39 qq16
                                                                      (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 qq16))
                                                                    have qq51 := HeckeWeil.Money.payLeft _ _ _ qq37 _ (HeckeWeil.Money.payRight _ _ _ qq7 _ qq50)
                                                                    let qq52 := HeckeWeil.Money.scale 0 qq16
                                                                    let qq53 := qq39 + qq52
                                                                    have qq54 := HeckeWeil.Money.payLeaf 153127065114422308558518573344295695155199999999999999999999999999999999999999999999999999999999998635392846526314155049905881784974483054919680000 119098828422328462212181112601118874009599999999999999999999999999999999999999999999999999999999998938638880631577676149926796943869042376048640000 qq10
                                                                    have qq55 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1)) _ qq54
                                                                    have qq56 := HeckeWeil.Money.payRight _ _ _ qq7 _ (HeckeWeil.Money.payLeft _ _ _ qq53 _ qq55)
                                                                    let qq57 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                                      (Real.log 1) + HeckeWeil.Money.scale 272225893536750770770699685945414569164799999999999999999999999999999999999999999999999999999999997574031727157891831199832678728843525430968320000 qq10
                                                                    have qq58 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 14000
                                                                      (qq7 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                                      (Real.log 1) + HeckeWeil.Money.scale 153127065114422308558518573344295695155199999999999999999999999999999999999999999999999999999999998635392846526314155049905881784974483054919680000 qq10 + qq53) + qq37)
                                                                      (qq7 + (qq57 + qq53) + qq37) qq10 (HeckeWeil.Money.payLeft _ _ _ qq37 _ qq56)
                                                                    have qq59 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq51 qq58 (@HeckeWeil.Money.weakenEq qq16 _ (@HeckeWeil.Money.DB.powLog qq9 14000))
                                                                    have qq60 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 qq16
                                                                    have qq61 := HeckeWeil.Money.payRight _ _ _ qq57 _ (HeckeWeil.Money.payRight _ _ _ qq39 _ qq60)
                                                                    have qq62 := HeckeWeil.Money.payLeft _ _ _ qq37 _ (HeckeWeil.Money.payRight _ _ _ qq7 _ qq61)
                                                                    have qq63 := HeckeWeil.Money.payLeft _ _ _ qq36 _
                                                                      (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 qq24 _ qq29 qq20
                                                                      (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ qq23 qq20
                                                                      (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 qq20)))
                                                                    let qq64 := qq7 + (qq57 + qq40)
                                                                    have qq65 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ qq62) (HeckeWeil.Money.payRight _ _ _ qq64 _ qq63) (@HeckeWeil.Money.flipEq qq20 _
                                                                      (@Real.log_inv qq15))
                                                                    have qq66 := HeckeWeil.Money.payLeaf 136112946768375385385349842972707284582399999999999999999999999999999999999999999999999999999999998787015863578945915599916339364421762715484160000 136112946768375385385349842972707284582399999999999999999999999999999999999999999999999999999999998787015863578945915599916339364421762715484160000 qq10
                                                                    have qq67 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1)) _ qq66
                                                                    have qq68 := HeckeWeil.Money.payRight _ _ _ qq7 _ (HeckeWeil.Money.payLeft _ _ _ qq40 _ qq67)
                                                                    let qq69 := HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 qq20 + qq23
                                                                    let qq70 := qq69 + qq29 + qq36
                                                                    have qq71 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 16000
                                                                      (qq42 + qq70) (qq64 + qq70) qq10 (HeckeWeil.Money.payLeft _ _ _ qq70 _ qq68)
                                                                    have qq72 := HeckeWeil.Money.payLeft _ _ _ qq36 _
                                                                      (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 qq69 _ qq29 qq22
                                                                      (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 qq23 _ _ qq22
                                                                      (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 qq22)))
                                                                    have qq73 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq71 (HeckeWeil.Money.payRight _ _ _ qq42 _ qq72) (@HeckeWeil.Money.flipEq qq22 _ (@HeckeWeil.Money.DB.powLog qq9 16000))
                                                                    have qq74 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq49 qq59) (HeckeWeil.Money.stepLL _ _ _ qq65 qq73)
                                                                    have qq75 := HeckeWeil.Money.payRight _ _ _
                                                                      (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 qq20 + HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 qq22) _
                                                                      (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ qq28 qq26
                                                                      (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 qq26))
                                                                    have qq76 := HeckeWeil.Money.payRight _ _ _ qq42 _ (HeckeWeil.Money.payLeft _ _ _ qq36 _ qq75)
                                                                    let qq77 := HeckeWeil.Money.scale 0 qq26
                                                                    let qq78 := qq77 + qq28
                                                                    have qq79 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 qq22
                                                                    have qq80 := HeckeWeil.Money.payRight _ _ _
                                                                      (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 qq20) _ qq79
                                                                    have qq81 := HeckeWeil.Money.payLeft _ _ _ qq36 _ (HeckeWeil.Money.payLeft _ _ _ qq78 _ qq80)
                                                                    have qq82 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq42 _ qq81)
                                                                    have qq83 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq76 qq82 (@HeckeWeil.Money.weakenEq qq26 _ (@Real.log_inv qq21))
                                                                    have qq84 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                                    have qq85 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq84
                                                                    have qq86 := HeckeWeil.Money.payLeft _ _ _ qq41 _ (HeckeWeil.Money.payLeft _ _ _ qq6 _ qq85)
                                                                    let qq87 := qq69 + qq78
                                                                    let qq88 := qq87 + qq36
                                                                    let qq89 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq6
                                                                    let qq90 := qq89 + qq41
                                                                    let qq91 := qq90 + qq88
                                                                    have qq92 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq91
                                                                      (qq42 + qq88) 1 (HeckeWeil.Money.payLeft _ _ _ qq88 _ qq86)
                                                                    have qq93 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                    have qq94 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1) _ qq93
                                                                    have qq95 := HeckeWeil.Money.payLeft _ _ _ qq41 _ (HeckeWeil.Money.payLeft _ _ _ qq6 _ qq94)
                                                                    have qq96 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 qq91
                                                                      (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq6 + qq41 + qq88)
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                      (HeckeWeil.Money.payLeft _ _ _ qq88 _ qq95)
                                                                    have qq97 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq92 qq96 (@HeckeWeil.Money.flipEq _ _
                                                                      (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                                                    have qq98 := HeckeWeil.Money.payRight _ _ _ qq87 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq35 _ qq33 _
                                                                      (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq34 _
                                                                      (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                                                                    have qq99 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq88 _ qq95) (HeckeWeil.Money.payRight _ _ _ qq90 _ qq98) (@HeckeWeil.Money.flipEq _ _
                                                                      (@Real.log_exp _))
                                                                    have qq100 := HeckeWeil.Money.payRight _ _ _ qq89 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 qq12 _ qq40 _
                                                                      (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ qq11 _
                                                                      (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                                                                    let qq101 := qq33 + (qq34 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
                                                                    let qq102 := qq87 + qq101
                                                                    have qq103 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 589709341873986357182028194679254310453248 _) (HeckeWeil.Money.payLeft _ _ _ qq102 _ qq100)
                                                                      (HeckeWeil.Money.flipEq _ _ Real.log_one)
                                                                    have qq104 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq83 qq97) (HeckeWeil.Money.stepLL _ _ _ qq99 qq103)
                                                                    let qq105 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log 1) + qq11
                                                                    let qq106 := qq105 + qq40
                                                                    have qq107 := HeckeWeil.Money.payLeaf 0 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000000 qq4
                                                                    have qq108 := HeckeWeil.Money.payRight _ _ _
                                                                      (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq107
                                                                    have qq109 := HeckeWeil.Money.payRight _ _ _
                                                                      (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq108
                                                                    have qq110 := HeckeWeil.Money.payLeft _ _ _ qq102 _ (HeckeWeil.Money.payLeft _ _ _ qq106 _ qq109)
                                                                    have qq111 := HeckeWeil.Money.payLeft _ _ _ qq101 _
                                                                      (@HeckeWeil.Money.payRight 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000000 qq78 _ qq69 qq27
                                                                      (@HeckeWeil.Money.payRight 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000000 qq28 _ qq77 qq27
                                                                      (@HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000000 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000000 qq27)))
                                                                    let qq112 := HeckeWeil.Money.scale 0 qq4
                                                                    let qq113 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq112) + qq106
                                                                    have qq114 := HeckeWeil.Money.NormLemma.ticomm qq3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                    have qq115 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                    have qq116 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ qq114 qq115)
                                                                    have qq117 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq110 (HeckeWeil.Money.payRight _ _ _ qq113 _ qq111) qq116
                                                                    let qq118 := qq69 + (qq77 + HeckeWeil.Money.scale 3402823669209384634633746074317682114559999999999999999999999999999999999999999999999999999999999969675396589473647889997908484110544067887104000000 qq27)
                                                                    have qq119 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                    have qq120 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log qq3) + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _
                                                                      (HeckeWeil.Money.payLeft _ _ _ qq32 _ qq119)
                                                                    have qq121 := HeckeWeil.Money.payRight _ _ _ qq113 _ (HeckeWeil.Money.payRight _ _ _ qq118 _ qq120)
                                                                    have qq122 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (Real.log qq3)
                                                                    have qq123 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq122
                                                                    have qq124 := HeckeWeil.Money.payRight _ _ _ qq118 _ (HeckeWeil.Money.payRight _ _ _ qq33 _ qq123)
                                                                    have qq125 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq121 (HeckeWeil.Money.payRight _ _ _ qq113 _ qq124)
                                                                    have qq126 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 qq31
                                                                    have qq127 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq126
                                                                    have qq128 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log qq3) + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq127
                                                                    have qq129 := HeckeWeil.Money.payRight _ _ _ qq113 _ (HeckeWeil.Money.payRight _ _ _ qq118 _ qq128)
                                                                    have qq138 := fun (qq130 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq131 : HeckeWeil.Money.scale 10000
                                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq133 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                      (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _)))
                                                                      (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) qq130 :);
                                                                      have qq134 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _
                                                                      (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                                      (@HeckeWeil.Money.payLeaf 0 48045692 _))) qq131 :); have qq137 := (fun (qq132 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
                                                                      have qq135 := (HeckeWeil.Money.stepTL _ _ _ qq134 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                                                      (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) qq132) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ qq133 qq135) :) :);
                                                                      (HeckeWeil.Money.refuteLe _ _ qq137 :)
                                                                    have qq139 := HeckeWeil.Money.protectCut _ qq138 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                                    have qq140 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                    have qq141 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                                      (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                                      (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                                    have qq142 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq141
                                                                    have qq143 := HeckeWeil.Money.NormLemma.tr _ _ _ qq142 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                                    have qq144 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq143
                                                                    have qq145 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq144) (HeckeWeil.Money.NormLemma.rr qq3)
                                                                    have qq146 := HeckeWeil.Money.Translate.yes _ _ qq145 (t_big u)
                                                                    have qq147 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq146
                                                                    have qq148 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq139 qq147)
                                                                    have qq149 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq125 qq129 (HeckeWeil.Money.flipEq _ _ qq148)
                                                                    have qq150 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                    have qq151 := HeckeWeil.Money.payRight _ _ _
                                                                      (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
                                                                      (HeckeWeil.Money.payLeft _ _ _ qq112 _ qq150)
                                                                    let qq152 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 qq31
                                                                    let qq153 := qq118 + (qq152 + (HeckeWeil.Money.scale 0 (Real.log qq3) + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))))
                                                                    have qq154 := HeckeWeil.Money.payLeft _ _ _ qq153 _ (HeckeWeil.Money.payLeft _ _ _ qq106 _ qq151)
                                                                    let qq155 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq112
                                                                    let qq156 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq155 + qq106 + qq153
                                                                    have qq157 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 qq156
                                                                      (qq113 + qq153) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq154
                                                                    have qq158 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1
                                                                    have qq159 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq158
                                                                    have qq160 := HeckeWeil.Money.payLeft _ _ _ qq106 _ (HeckeWeil.Money.payLeft _ _ _ qq155 _ qq159)
                                                                    let qq161 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq155
                                                                    let qq162 := qq161 + qq106
                                                                    have qq163 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 qq156
                                                                      (qq162 + qq153) 1 (HeckeWeil.Money.payLeft _ _ _ qq153 _ qq160)
                                                                    have qq164 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq157 qq163 HeckeWeil.Money.LogConst.upper
                                                                    have qq165 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (Real.log (Real.exp
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                                    have qq166 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log qq3)) _ qq165
                                                                    have qq167 := HeckeWeil.Money.payRight _ _ _ qq118 _ (HeckeWeil.Money.payRight _ _ _ qq152 _ qq166)
                                                                    have qq168 := HeckeWeil.Money.payRight _ _ _ qq162 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq118 _
                                                                      (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ qq35 qq152 _
                                                                      (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ qq34 _ _ qq122)))
                                                                    have qq169 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq162 _ qq167) qq168 (@HeckeWeil.Money.DB.logPosLe _ qq3 (@Real.exp_pos _) qq146)
                                                                    have qq170 := HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq117 qq149) (HeckeWeil.Money.stepTL _ _ _ qq164 qq169)
                                                                    let qq171 := qq152 + qq35
                                                                    have qq172 := HeckeWeil.Money.payLeft _ _ _ qq171 _
                                                                      (@HeckeWeil.Money.payRight 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000000 qq78 _ qq69 qq27
                                                                      (@HeckeWeil.Money.payRight 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000000 qq28 _ qq77 qq27
                                                                      (@HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000000 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000000 qq27)))
                                                                    have qq173 := HeckeWeil.Money.DB.rpPos _ qq3 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                    have qq174 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq3)
                                                                    have qq175 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) qq174
                                                                    have qq176 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) qq175
                                                                    have qq177 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq8) qq176
                                                                    have qq178 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.Translate.yes _ _ qq177 (r_eq u))
                                                                    have qq179 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq162 _ qq172)
                                                                      (@HeckeWeil.Money.payLeft 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000000 qq162 _ _ qq13
                                                                      (@HeckeWeil.Money.payRight 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000000 qq106 _ qq161 qq13
                                                                      (@HeckeWeil.Money.payRight 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000000 qq40 qq43 qq105 qq13
                                                                      (HeckeWeil.Money.payLeft _ _ _ qq17 _ qq14)))) (HeckeWeil.Money.DB.logPosLe _ _ qq173 qq178)
                                                                    let qq180 := qq105 + qq43
                                                                    have qq181 := HeckeWeil.Money.payLeaf 0 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943551998267 qq4
                                                                    have qq182 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq181
                                                                    have qq183 := HeckeWeil.Money.payRight _ _ _
                                                                      (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq182
                                                                    let qq184 := qq87 + qq171
                                                                    have qq185 := HeckeWeil.Money.payLeft _ _ _ qq184 _ (HeckeWeil.Money.payLeft _ _ _ qq180 _ qq183)
                                                                    have qq186 := HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                      (@HeckeWeil.Money.payZero 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943551998267 _) qq185
                                                                      (HeckeWeil.Money.DB.mulPP _ _ qq139 qq147)
                                                                    have qq187 := HeckeWeil.Money.payLeft _ _ _ qq78 _
                                                                      (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ qq23 qq20
                                                                      (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 qq20))
                                                                    let qq188 := HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943551998267 qq4
                                                                    let qq189 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 0 (Real.log
                                                                      (HeckeWeil.Money.NormLemma.qp 1 0)) + qq188) + qq180
                                                                    have qq190 := HeckeWeil.Money.payRight _ _ _ qq189 _ (HeckeWeil.Money.payLeft _ _ _ qq171 _ qq187)
                                                                    have qq191 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760
                                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                    have qq192 := HeckeWeil.Money.payRight _ _ _
                                                                      (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
                                                                      (HeckeWeil.Money.payLeft _ _ _ qq188 _ qq191)
                                                                    let qq193 := qq24 + qq78 + qq171
                                                                    have qq194 := HeckeWeil.Money.payLeft _ _ _ qq193 _ (HeckeWeil.Money.payLeft _ _ _ qq180 _ qq192)
                                                                    let qq195 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760
                                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq188) + qq180
                                                                    have qq196 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 1
                                                                      (qq189 + qq193) (qq195 + qq193) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq194
                                                                    have qq197 := HeckeWeil.Money.payRight _ _ _ qq24 _
                                                                      (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 qq77 _ qq28 qq26
                                                                      (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 qq26))
                                                                    have qq198 := HeckeWeil.Money.payRight _ _ _ qq195 _ (HeckeWeil.Money.payLeft _ _ _ qq171 _ qq197)
                                                                    have qq199 := HeckeWeil.Money.DB.evenPos _ 100 (HeckeWeil.Money.stepTL _ _ _ qq173 qq178)
                                                                    have qq200 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq15) (HeckeWeil.Money.DB.evenPos _ 14000 qq199)
                                                                    let qq202 := qq25 + qq25
                                                                    let qq205 := HeckeWeil.Money.scale 2 qq25
                                                                    have qq206 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq19) _ (HeckeWeil.Money.payLeaf 0 1 qq202)
                                                                    have qq207 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq202 + HeckeWeil.Money.scale 1 qq19) _ (HeckeWeil.Money.payLeaf 2 1 qq25)
                                                                    have qq208 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq202 + HeckeWeil.Money.scale 1 qq19) _ (HeckeWeil.Money.payLeaf 3 1 qq25)
                                                                    have qq210 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq202) _ (HeckeWeil.Money.payLeaf 0 1 qq19)
                                                                    have qq211 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 qq25) _ qq210
                                                                    have qq212 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq19) _ (HeckeWeil.Money.payLeaf 0 1 qq202)
                                                                    have qq213 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 qq25) _ qq212
                                                                    have qq215 := HeckeWeil.Money.payScale 1 2 (qq205 + (HeckeWeil.Money.scale 1 qq202 + HeckeWeil.Money.scale 0 qq19))
                                                                      (HeckeWeil.Money.scale 4 qq25 + (HeckeWeil.Money.scale 1 qq202 + HeckeWeil.Money.scale 0 qq19)) qq25 (@HeckeWeil.Money.payLeft 2 qq205 _ _ qq25
                                                                      (@HeckeWeil.Money.payLeaf 2 2 qq25))
                                                                    have qq216 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq202) _ (HeckeWeil.Money.payLeaf 0 1 qq19)
                                                                    have qq220 := fun (qq201 : qq202 = qq202) (qq203 : qq19 < qq202) => have qq209 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq205 _ qq206)
                                                                      (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq207 qq208) (HeckeWeil.Money.weakenEq _ _ qq201) :); have qq214 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq211 qq213 qq203 :);
                                                                      have qq219 := (fun (qq204 : qq205 ≤ qq19) => have qq217 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq215 (HeckeWeil.Money.payRight _ _ _ qq205 _ qq216) qq204 :);
                                                                      have qq218 := (HeckeWeil.Money.stepLT _ _ _ qq209 (HeckeWeil.Money.stepTL _ _ _ qq214 qq217) :); (HeckeWeil.Money.crash _ qq218 :) :);
                                                                      (HeckeWeil.Money.refuteLe _ _ qq219 :)
                                                                    have qq221 := HeckeWeil.Money.Translate.rdiv 1 (Param.P u ^ (8 * A) :)
                                                                    have qq222 := HeckeWeil.Money.Translate.rpowN (Param.P u) (8 * A)
                                                                    have qq223 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq8) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                                                    have qq224 := HeckeWeil.Money.NormLemma.tr _ _ _ qq223 (HeckeWeil.Money.NormLemma.rpnat qq8 99)
                                                                    have qq225 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq8 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) qq224
                                                                    have qq226 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 7) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                                                                    have qq227 := HeckeWeil.Money.NormLemma.qp_mul 7 0 1999 0 15999 0 rfl
                                                                    have qq228 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 8 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 8 A) (HeckeWeil.Money.NormLemma.tr _ _ _ qq226 qq227)
                                                                    have qq229 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ qq225 qq228
                                                                    have qq230 := HeckeWeil.Money.NormLemma.tr _ _ _ qq229 (HeckeWeil.Money.NormLemma.rpnat qq9 15999)
                                                                    have qq231 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 8) * A)) :) _ qq222 qq230
                                                                    have qq232 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq231)
                                                                    have qq233 := HeckeWeil.Money.NormLemma.tr _ _ _ qq232 (HeckeWeil.Money.NormLemma.ti1' qq25)
                                                                    have qq234 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq221 qq233) (HeckeWeil.Money.NormLemma.tr _ _ _ qq221 qq233)
                                                                    have qq235 := HeckeWeil.Money.Translate.rdiv 1 (Param.P u ^ (7 * A) :)
                                                                    have qq236 := HeckeWeil.Money.Translate.rpowN (Param.P u) (7 * A)
                                                                    have qq237 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 6) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                                                                    have qq238 := HeckeWeil.Money.NormLemma.qp_mul 6 0 1999 0 13999 0 rfl
                                                                    have qq239 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 7 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 7 A) (HeckeWeil.Money.NormLemma.tr _ _ _ qq237 qq238)
                                                                    have qq240 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ qq225 qq239
                                                                    have qq241 := HeckeWeil.Money.NormLemma.tr _ _ _ qq240 (HeckeWeil.Money.NormLemma.rpnat qq9 13999)
                                                                    have qq242 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 7) * A)) :) _ qq236 qq241
                                                                    have qq243 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq242)
                                                                    have qq244 := HeckeWeil.Money.NormLemma.tr _ _ _ qq243 (HeckeWeil.Money.NormLemma.ti1' qq19)
                                                                    have qq245 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq234 (HeckeWeil.Money.NormLemma.tr _ _ _ qq235 qq244)
                                                                    let qq250 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504
                                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq188
                                                                    have qq251 := HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 1
                                                                    have qq252 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq251
                                                                    have qq253 := HeckeWeil.Money.payLeft _ _ _ qq180 _ (HeckeWeil.Money.payLeft _ _ _ qq250 _ qq252)
                                                                    let qq254 := qq30 + qq171
                                                                    have qq255 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ _ qq31
                                                                      (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ qq171 qq30 qq31
                                                                      (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ qq152 qq35 qq31 qq127))) (HeckeWeil.Money.payLeft _ _ _ qq254 _ qq253)
                                                                    have qq256 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 75482795759870253719299608918944551738015744
                                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                    have qq257 := HeckeWeil.Money.payRight _ _ _
                                                                      (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
                                                                      (HeckeWeil.Money.payLeft _ _ _ qq188 _ qq256)
                                                                    have qq258 := HeckeWeil.Money.payLeft _ _ _ qq254 _ (HeckeWeil.Money.payLeft _ _ _ qq180 _ qq257)
                                                                    let qq259 := qq195 + qq254
                                                                    have qq260 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 qq259
                                                                      (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq250 + qq180 + qq254) (Real.log
                                                                      (HeckeWeil.Money.NormLemma.qp 1 0)) qq258
                                                                    have qq261 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq255 (HeckeWeil.Money.payNeg _ _ _ _ qq260)
                                                                    let qq262 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq250 + qq180
                                                                    let qq263 := qq30 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq32 + qq35)
                                                                    have qq264 := HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (qq262 + qq263) qq259 (qq31 + 1 + -HeckeWeil.Money.scale 128 (Real.log
                                                                      (HeckeWeil.Money.NormLemma.qp 1 0))) qq261
                                                                    have qq265 := HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943551998267 1733 qq4
                                                                    have qq266 := HeckeWeil.Money.payRight _ _ _
                                                                      (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504
                                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq265
                                                                    have qq267 := HeckeWeil.Money.payRight _ _ _
                                                                      (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq266
                                                                    have qq268 := HeckeWeil.Money.payLeft _ _ _ qq263 _ (HeckeWeil.Money.payLeft _ _ _ qq180 _ qq267)
                                                                    have qq269 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq264 qq268 (@HeckeWeil.Money.Bridge.tangent _ qq4 qq31 (@HeckeWeil.Money.Bridge.right qq4) 128
                                                                      (HeckeWeil.Money.DB.mulPP _ _ qq139 qq147))
                                                                    have qq270 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (Real.log 1)
                                                                    have qq271 := HeckeWeil.Money.payLeft _ _ _ qq43 _ (HeckeWeil.Money.payLeft _ _ _ qq11 _ qq270)
                                                                    let qq272 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504
                                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq5)
                                                                    have qq273 := HeckeWeil.Money.payLeft _ _ _ qq263 _ (HeckeWeil.Money.payRight _ _ _ qq272 _ qq271)
                                                                    have qq274 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 1179418683747972714364056389358508620906496
                                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                    have qq275 := HeckeWeil.Money.payRight _ _ _
                                                                      (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
                                                                      (HeckeWeil.Money.payLeft _ _ _ qq5 _ qq274)
                                                                    have qq276 := HeckeWeil.Money.payLeft _ _ _ qq263 _ (HeckeWeil.Money.payLeft _ _ _ qq44 _ qq275)
                                                                    have qq277 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2 (qq272 + qq44 + qq263) (qq45 + qq263) (Real.log
                                                                      (HeckeWeil.Money.NormLemma.qp 1 0)) qq276
                                                                    have qq278 := HeckeWeil.Money.payRight _ _ _ qq45 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ qq36 qq30 _
                                                                      (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ qq33 qq35 _ (HeckeWeil.Money.payLeft _ _ _ qq32 _ qq119)))
                                                                    have qq279 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                    let qq291 := HeckeWeil.Money.scale 3544800000 qq4
                                                                    have qq292 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 283584000 qq10) _ (HeckeWeil.Money.payLeaf 0 3544800000 qq13)
                                                                    have qq293 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                                      (HeckeWeil.Money.payRight _ _ _ qq291 _ qq292)
                                                                    let qq294 := HeckeWeil.Money.scale 17724 qq16
                                                                    let qq295 := HeckeWeil.Money.scale 17724 qq20
                                                                    let qq296 := qq294 + qq295
                                                                    let qq297 := HeckeWeil.Money.scale 17724 qq22
                                                                    let qq298 := HeckeWeil.Money.scale 3544800000 qq27
                                                                    let qq299 := qq297 + (HeckeWeil.Money.scale 17724 qq26 + qq298)
                                                                    let qq300 := qq296 + qq299
                                                                    let qq301 := HeckeWeil.Money.scale 283584000 qq10 + qq39
                                                                    let qq302 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (qq291 + qq301)
                                                                    let qq303 := qq291 + (HeckeWeil.Money.scale 283584000 qq10 + HeckeWeil.Money.scale 3544800000 qq13)
                                                                    have qq304 := HeckeWeil.Money.payScale 35448000 100 (qq302 + qq300) (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (Real.log
                                                                      (HeckeWeil.Money.NormLemma.qp 1 0)) + qq303 + qq300) qq13 (HeckeWeil.Money.payLeft _ _ _ qq300 _ qq293)
                                                                    have qq305 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                                      (@HeckeWeil.Money.payRight 35448000 qq301 _ qq291 qq10 (@HeckeWeil.Money.payLeft 35448000 _ _ qq39 qq10 (@HeckeWeil.Money.payLeaf 283584000 35448000 qq10)))
                                                                    let qq307 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (Real.log
                                                                      (HeckeWeil.Money.NormLemma.qp 1 0)) + (qq291 + (HeckeWeil.Money.scale 319032000 qq10 + qq39))
                                                                    have qq308 := HeckeWeil.Money.payRight _ _ _ qq307 _ (@HeckeWeil.Money.payLeft 17724 _ qq296 qq299 qq16 (@HeckeWeil.Money.payLeft 17724 qq52 qq294 qq295 qq16
                                                                      (@HeckeWeil.Money.payLeaf 0 17724 qq16)))
                                                                    have qq309 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                                      (@HeckeWeil.Money.payRight 248136000 _ _ qq291 qq10 (@HeckeWeil.Money.payLeft 248136000 _ _ qq39 qq10 (@HeckeWeil.Money.payLeaf 319032000 248136000 qq10)))
                                                                    let qq310 := qq52 + qq295 + qq299
                                                                    let qq311 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (Real.log
                                                                      (HeckeWeil.Money.NormLemma.qp 1 0)) + (qq291 + (HeckeWeil.Money.scale 567168000 qq10 + qq39))
                                                                    have qq312 := HeckeWeil.Money.payScale 17724 14000 (qq307 + qq310) (qq311 + qq310) qq10 (HeckeWeil.Money.payLeft _ _ _ qq310 _ qq309)
                                                                    have qq314 := HeckeWeil.Money.payRight _ _ _ qq311 _ (@HeckeWeil.Money.payLeft 17724 _ qq296 qq299 qq16 (@HeckeWeil.Money.payLeft 17724 qq52 qq294 qq295 qq16
                                                                      (@HeckeWeil.Money.payLeaf 0 17724 qq16)))
                                                                    have qq315 := HeckeWeil.Money.payRight _ _ _ qq311 _ (@HeckeWeil.Money.payLeft 17724 qq296 _ qq299 qq20 (@HeckeWeil.Money.payRight 17724 qq295 _ qq294 qq20
                                                                      (@HeckeWeil.Money.payLeaf 17724 17724 qq20)))
                                                                    have qq317 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                                      (@HeckeWeil.Money.payRight 283584000 qq301 _ qq291 qq10 (@HeckeWeil.Money.payLeft 283584000 _ _ qq39 qq10 (@HeckeWeil.Money.payLeaf 283584000 283584000 qq10)))
                                                                    let qq318 := qq294 + HeckeWeil.Money.scale 35448 qq20
                                                                    let qq319 := qq318 + qq299
                                                                    have qq320 := HeckeWeil.Money.payScale 17724 16000 (qq302 + qq319) (qq311 + qq319) qq10 (HeckeWeil.Money.payLeft _ _ _ qq319 _ qq317)
                                                                    have qq321 := HeckeWeil.Money.payRight _ _ _ qq302 _ (@HeckeWeil.Money.payRight 17724 qq299 _ qq318 qq22 (@HeckeWeil.Money.payLeft 17724 qq297 _ _ qq22
                                                                      (@HeckeWeil.Money.payLeaf 17724 17724 qq22)))
                                                                    have qq323 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 35448 qq22) _ (@HeckeWeil.Money.payLeft 17724 qq77 _ qq298 qq26 (@HeckeWeil.Money.payLeaf 0 17724 qq26))
                                                                    have qq324 := HeckeWeil.Money.payRight _ _ _ qq302 _ (HeckeWeil.Money.payRight _ _ _ qq318 _ qq323)
                                                                    have qq325 := HeckeWeil.Money.payLeft _ _ _ (qq77 + qq298) _ (HeckeWeil.Money.payLeaf 17724 17724 qq22)
                                                                    have qq326 := HeckeWeil.Money.payRight _ _ _ qq302 _ (HeckeWeil.Money.payRight _ _ _ qq318 _ qq325)
                                                                    let qq330 := qq297 + (qq77 + qq298)
                                                                    let qq331 := qq318 + qq330
                                                                    have qq332 := HeckeWeil.Money.payLeft _ _ _ qq301 _ (HeckeWeil.Money.payLeaf 0 3544800000 qq4)
                                                                    have qq333 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq332
                                                                    have qq334 := HeckeWeil.Money.payRight _ _ _ qq318 _ (@HeckeWeil.Money.payRight 3544800000 _ _ qq297 qq27 (@HeckeWeil.Money.payRight 3544800000 qq298 _ qq77 qq27
                                                                      (@HeckeWeil.Money.payLeaf 3544800000 3544800000 qq27)))
                                                                    let qq335 := qq112 + qq301
                                                                    let qq336 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq335
                                                                    let qq338 := qq318 + (qq297 + (qq77 + HeckeWeil.Money.scale 7089600000 qq27))
                                                                    have qq339 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 6931 1)
                                                                    have qq340 := HeckeWeil.Money.payLeft _ _ _ qq338 _ (HeckeWeil.Money.payLeft _ _ _ qq335 _ qq339)
                                                                    let qq341 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq335 + qq338
                                                                    have qq342 := HeckeWeil.Money.payScale 1 6931 qq341 (qq336 + qq338) 1 qq340
                                                                    have qq343 := HeckeWeil.Money.payLeaf 27724 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                    have qq344 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq343
                                                                    have qq345 := HeckeWeil.Money.payLeft _ _ _ qq338 _ (HeckeWeil.Money.payLeft _ _ _ qq335 _ qq344)
                                                                    have qq346 := HeckeWeil.Money.payScale 1 10000 qq341 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq335 + qq338)
                                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq345
                                                                    have qq348 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq335) _ qq334
                                                                    have qq349 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                                      (@HeckeWeil.Money.payRight 3544800000 qq301 _ qq112 qq13 qq292)
                                                                    have qq352 := HeckeWeil.Money.payZero 3544800000 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 37724 (Real.log
                                                                      (HeckeWeil.Money.NormLemma.qp 1 0)) + (qq112 + (HeckeWeil.Money.scale 283584000 qq10 + HeckeWeil.Money.scale 3544800000 qq13)) + qq331)
                                                                    have qq353 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 283584000 qq10 + HeckeWeil.Money.scale 3544800000 qq13) _ (HeckeWeil.Money.payLeaf 0 3544800000 qq4)
                                                                    have qq354 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq353
                                                                    have qq356 := HeckeWeil.Money.payLeft _ _ _ qq330 _ (@HeckeWeil.Money.payRight 17724 qq295 _ qq294 qq20 (@HeckeWeil.Money.payLeaf 17724 17724 qq20))
                                                                    let qq357 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq303
                                                                    let qq358 := qq296 + qq330
                                                                    have qq359 := HeckeWeil.Money.payLeaf 37724 17724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                    have qq360 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq359
                                                                    have qq361 := HeckeWeil.Money.payLeft _ _ _ qq358 _ (HeckeWeil.Money.payLeft _ _ _ qq303 _ qq360)
                                                                    let qq362 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 55448 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq303
                                                                    have qq363 := HeckeWeil.Money.payScale 17724 1 (qq357 + qq358) (qq362 + qq358) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq361
                                                                    have qq364 := HeckeWeil.Money.payRight _ _ _ qq296 _ (@HeckeWeil.Money.payRight 17724 _ _ qq297 qq26 (@HeckeWeil.Money.payLeft 17724 qq77 _ qq298 qq26
                                                                      (@HeckeWeil.Money.payLeaf 0 17724 qq26)))
                                                                    have qq365 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq363 (HeckeWeil.Money.payRight _ _ _ qq362 _ qq364)
                                                                    have qq367 := HeckeWeil.Money.payLeaf 27724 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                    have qq368 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq367
                                                                    have qq369 := HeckeWeil.Money.payLeft _ _ _ qq300 _ (HeckeWeil.Money.payLeft _ _ _ qq303 _ qq368)
                                                                    have qq370 := HeckeWeil.Money.payScale 6931 4 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq303 + qq300)
                                                                      (qq362 + qq300) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq369
                                                                    have qq375 := fun (qq280 : qq10 = HeckeWeil.Money.scale 100 qq13) (qq281 : qq16 = HeckeWeil.Money.scale 14000 qq10) (qq282 : qq20 = -qq16)
                                                                      (qq283 : qq22 = HeckeWeil.Money.scale 16000 qq10) (qq284 : qq26 = -qq22) (qq285 : qq27 = qq4) (qq286 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000
                                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq287 : qq27 ≤ qq13) (qq288 : 0 < qq4) (qq289 : qq20 < HeckeWeil.Money.scale 1 (Real.log
                                                                      (HeckeWeil.Money.NormLemma.qp 1 0)) + qq26) => have qq306 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq304 (HeckeWeil.Money.payLeft _ _ _ qq300 _ qq305)
                                                                      (HeckeWeil.Money.flipEq _ _ qq280) :); have qq313 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq308 qq312 (@HeckeWeil.Money.weakenEq qq16 _ qq281) :);
                                                                      have qq316 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ qq314) qq315 (@HeckeWeil.Money.flipEq qq20 _ qq282) :);
                                                                      have qq322 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq320 qq321 (@HeckeWeil.Money.flipEq qq22 _ qq283) :); have qq327 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq324
                                                                      (HeckeWeil.Money.payNeg _ _ _ _ qq326) (@HeckeWeil.Money.weakenEq qq26 _ qq284) :); have qq328 := (HeckeWeil.Money.stepLL _ _ _ qq316
                                                                      (HeckeWeil.Money.stepLL _ _ _ qq322 qq327) :); have qq329 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq306 qq313) qq328 :);
                                                                      have qq337 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq331 _ qq333) (HeckeWeil.Money.payRight _ _ _ qq336 _ qq334)
                                                                      (HeckeWeil.Money.flipEq _ _ qq285) :); have qq347 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq342 qq346 qq286 :); have qq350 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq348
                                                                      (HeckeWeil.Money.payLeft _ _ _ qq331 _ qq349) qq287 :); have qq351 := (HeckeWeil.Money.stepLT _ _ _ qq337 (HeckeWeil.Money.stepTL _ _ _ qq347 qq350) :);
                                                                      have qq355 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq352 (HeckeWeil.Money.payLeft _ _ _ qq331 _ qq354) qq288 :); have qq366 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                      (HeckeWeil.Money.payRight _ _ _ qq357 _ qq356) qq365 qq289 :); have qq374 := (fun (qq290 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
                                                                      have qq371 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq370 (@HeckeWeil.Money.payLeft 6931 _ _ qq300 _ (@HeckeWeil.Money.payLeft 6931 _ _ qq303 _ qq339)) qq290 :);
                                                                      have qq372 := (HeckeWeil.Money.stepTT _ _ _ qq355 (HeckeWeil.Money.stepTT _ _ _ qq366 qq371) :); have qq373 := (HeckeWeil.Money.stepLT _ _ _ qq329
                                                                      (HeckeWeil.Money.stepTT _ _ _ qq351 qq372) :); (HeckeWeil.Money.crash _ qq373 :) :); (HeckeWeil.Money.refuteLt _ _ qq374 :)
                                                                    have qq382 := fun (qq1 : (¬qq2 + qq2 ≤ 1 / Param.P u ^ (7 * A) :)) => have qq246 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq245 qq1) :);
                                                                      have qq247 := (HeckeWeil.Money.protectCut _ qq220 (HeckeWeil.Money.NormLemma.rr qq202) qq246 :); have qq248 := (HeckeWeil.Money.Bridge.cmpLt _ _ _
                                                                      (HeckeWeil.Money.Bridge.right qq19) _ qq205 _ (@HeckeWeil.Money.Bridge.dyadic _ qq25 qq26 (@HeckeWeil.Money.Bridge.right qq25) 1) qq200 qq247 :);
                                                                      have qq249 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq190 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq196 qq198) qq248 :); have qq376 := (HeckeWeil.Money.protectCut _ qq375
                                                                      (HeckeWeil.Money.DB.powLog qq8 100) (HeckeWeil.Money.DB.powLog qq9 14000) (Real.log_inv qq15) (HeckeWeil.Money.DB.powLog qq9 16000) (Real.log_inv qq21)
                                                                      (HeckeWeil.Money.DB.rpLog _ _ _ qq114 qq115) HeckeWeil.Money.LogConst.lower (HeckeWeil.Money.DB.logPosLe _ _ qq173 qq178)
                                                                      (HeckeWeil.Money.DB.mulPP _ _ qq139 qq147) qq248 :); have qq377 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4
                                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ qq279 2) HeckeWeil.Money.DB.onePos qq376 :);
                                                                      have qq378 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq273 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq277 qq278) qq377 :); have qq379 := (HeckeWeil.Money.stepTL _ _ _ qq249
                                                                      (HeckeWeil.Money.stepLL _ _ _ qq269 qq378) :); have qq380 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq179 qq186) qq379 :);
                                                                      have qq381 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq74 qq104) (HeckeWeil.Money.stepTT _ _ _ qq170 qq380) :); (HeckeWeil.Money.crash _ qq381 :)
                                                                    exact Classical.byContradiction qq382)))
  · exact (p.step_overflow h h' tx a b c d e f).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                           have q2 := HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _)))
                                                             (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) HeckeWeil.Money.LogConst.lower
                                                           have q3 := HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                                                             (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) HeckeWeil.Money.LogConst.upper
                                                           have q4 := HeckeWeil.Money.payLeaf 69320000 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           have q5 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1) _ q4
                                                           let q7 : ℝ := Nat.cast u.t
                                                           let q8 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q7
                                                           have q13 := fun (q6 : q8 ≤ 0) (q9 : 0 < q7) => have q12 := (fun (q10 : 0 < Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) => HeckeWeil.Money.absurdLt _ _
                                                             (HeckeWeil.Money.DB.mulPP _ _ q10 q9) q6 :); (HeckeWeil.Money.refuteLt _ _ q12 :)
                                                           let q15 : ℝ := Nat.cast (r u)
                                                           let q16 := q15 ^ 100
                                                           let q17 := Real.log q16
                                                           let q18 := Real.log q15
                                                           let q19 := q16 ^ 14000
                                                           let q20 := Real.log q19
                                                           let q21 := Real.log q19⁻¹
                                                           let q22 := Real.log (Nat.cast N)⁻¹
                                                           let q23 := Real.log (Nat.cast N)
                                                           let q24 := Real.log (q16 ^ 200000)
                                                           let q25 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q7)
                                                           let q26 := Real.log (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0 * (Nat.cast N)⁻¹)
                                                           let q27 := Real.log (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0) + q22
                                                           let q28 := HeckeWeil.Money.scale 131072 q8
                                                           let q35 := Real.log q7
                                                           let q49 := HeckeWeil.Money.scale 404085000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000476189927400000 q8
                                                           let q50 := q49 + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 (Real.log 1)
                                                           let q51 := HeckeWeil.Money.scale 1595475000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001880171559 (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + q50
                                                           let q52 := HeckeWeil.Money.scale 1105983270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 110598327
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q51
                                                           let q53 := HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 q20
                                                           let q54 := HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 q22
                                                           let q55 := HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 q21 + q54
                                                           let q56 := q53 + q55
                                                           have q57 := HeckeWeil.Money.payLeaf 0 404085000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000476189927400000 q18
                                                           let q58 := HeckeWeil.Money.scale 4345000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005120321800000 q17
                                                           have q59 := HeckeWeil.Money.payLeft _ _ _ q56 _ (HeckeWeil.Money.payRight _ _ _ q58 _ q57)
                                                           let q60 := HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 q23
                                                           let q61 := HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 q26
                                                           let q62 := HeckeWeil.Money.scale 404085000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000476189927400000 q25
                                                           let q63 := HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0)) + (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 q24 + q62)
                                                           let q64 := q60 + q61 + q63
                                                           let q65 := HeckeWeil.Money.scale 110598327 (Real.log q8) + HeckeWeil.Money.scale 110598327 q35
                                                           let q66 := HeckeWeil.Money.scale 110598327 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q65
                                                           let q67 := q66 + (HeckeWeil.Money.scale 110598327 (Real.log (Real.exp
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 134217727 0))))
                                                           let q68 := q64 + q67
                                                           have q69 := HeckeWeil.Money.payLeft _ _ _ q68 _ (HeckeWeil.Money.payRight _ _ _ q52 _ q59)
                                                           let q70 := HeckeWeil.Money.scale 0 q18
                                                           let q71 := q58 + q70
                                                           let q72 := q58 + HeckeWeil.Money.scale 404085000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000476189927400000 q18
                                                           let q73 := q72 + q56
                                                           let q74 := q52 + q73 + q68
                                                           have q75 := HeckeWeil.Money.payScale 4040850000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004761899274000 100
                                                             (q52 + (q71 + q56) + q68) q74 q18 q69
                                                           have q76 := HeckeWeil.Money.payRight _ _ _ q52 _
                                                             (@HeckeWeil.Money.payLeft 4040850000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004761899274000 q71 _ q56 q17
                                                             (@HeckeWeil.Money.payLeft 4040850000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004761899274000 q58 _ q70 q17
                                                             (@HeckeWeil.Money.payLeaf 4345000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005120321800000 4040850000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004761899274000 q17)))
                                                           have q78 := HeckeWeil.Money.payRight _ _ _
                                                             (HeckeWeil.Money.scale 8385850000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009882221074000 q17 + q70) _
                                                             (@HeckeWeil.Money.payLeft 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 _ q53 q55 q20
                                                             (@HeckeWeil.Money.payLeaf 0 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 q20))
                                                           have q79 := HeckeWeil.Money.payLeft _ _ _ q68 _ (HeckeWeil.Money.payRight _ _ _ q52 _ q78)
                                                           let q80 := HeckeWeil.Money.scale 0 q20
                                                           let q81 := q80 + q55
                                                           have q82 := HeckeWeil.Money.payLeft _ _ _ q81 _
                                                             (@HeckeWeil.Money.payLeft 304150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000358422526000 _ _ q70 q17
                                                             (@HeckeWeil.Money.payLeaf 8385850000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009882221074000 304150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000358422526000 q17))
                                                           have q83 := HeckeWeil.Money.payLeft _ _ _ q68 _ (HeckeWeil.Money.payRight _ _ _ q52 _ q82)
                                                           let q84 := HeckeWeil.Money.scale 8690000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010240643600000 q17 + q70
                                                           have q85 := HeckeWeil.Money.payScale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 14000
                                                             (q52 + (HeckeWeil.Money.scale 8385850000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009882221074000 q17 + q70 + q81) + q68)
                                                             (q52 + (q84 + q81) + q68) q17 q83
                                                           have q87 := HeckeWeil.Money.payLeaf 0 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 q20
                                                           have q88 := HeckeWeil.Money.payRight _ _ _ q84 _ (HeckeWeil.Money.payLeft _ _ _ q55 _ q87)
                                                           have q89 := HeckeWeil.Money.payLeft _ _ _ q68 _ (HeckeWeil.Money.payRight _ _ _ q52 _ q88)
                                                           have q90 := HeckeWeil.Money.payRight _ _ _ q84 _
                                                             (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 q55 _ q53 q21
                                                             (@HeckeWeil.Money.payLeft 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 _ _ q54 q21
                                                             (@HeckeWeil.Money.payLeaf 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 q21)))
                                                           have q91 := HeckeWeil.Money.payLeft _ _ _ q68 _ (HeckeWeil.Money.payRight _ _ _ q52 _ q90)
                                                           have q93 := HeckeWeil.Money.payLeaf 0 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 q22
                                                           let q94 := HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051203218 q21
                                                           have q95 := HeckeWeil.Money.payRight _ _ _ q53 _ (HeckeWeil.Money.payRight _ _ _ q94 _ q93)
                                                           have q96 := HeckeWeil.Money.payRight _ _ _ q52 _ (HeckeWeil.Money.payRight _ _ _ q84 _ q95)
                                                           have q97 := HeckeWeil.Money.payLeft _ _ _ q67 _
                                                             (@HeckeWeil.Money.payLeft 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 _ _ q63 q23
                                                             (@HeckeWeil.Money.payLeft 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 _ q60 q61 q23
                                                             (@HeckeWeil.Money.payLeaf 0 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 q23)))
                                                           let q98 := q53 + (q94 + HeckeWeil.Money.scale 0 q22)
                                                           let q99 := q52 + (q84 + q98)
                                                           have q100 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q99 _ q97)
                                                           have q102 := HeckeWeil.Money.payLeft _ _ _ q98 _
                                                             (@HeckeWeil.Money.payLeft 4345000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005120321800000 q58 _ q70 q17
                                                             (@HeckeWeil.Money.payLeaf 4345000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005120321800000 4345000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005120321800000 q17))
                                                           let q103 := HeckeWeil.Money.scale 0 q23
                                                           let q104 := q103 + q61
                                                           let q105 := q104 + q63 + q67
                                                           have q106 := HeckeWeil.Money.payLeft _ _ _ q105 _ (HeckeWeil.Money.payRight _ _ _ q52 _ q102)
                                                           let q107 := q71 + q98
                                                           let q108 := q52 + q107
                                                           have q109 := HeckeWeil.Money.payScale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 200000 (q108 + q105)
                                                             (q99 + q105) q17 q106
                                                           have q110 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0))) _
                                                             (@HeckeWeil.Money.payLeft 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 _ _ q62 q24
                                                             (@HeckeWeil.Money.payLeaf 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 q24))
                                                           have q111 := HeckeWeil.Money.payLeft _ _ _ q67 _ (HeckeWeil.Money.payRight _ _ _ q104 _ q110)
                                                           have q115 := HeckeWeil.Money.payLeaf 0 1105983270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                           have q116 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 110598327
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q115
                                                           have q117 := HeckeWeil.Money.payLeft _ _ _ q107 _ (HeckeWeil.Money.payLeft _ _ _ q51 _ q116)
                                                           let q118 := HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051203218 q24
                                                           let q119 := q118 + q62
                                                           let q120 := HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0)) + q119
                                                           let q121 := q104 + q120
                                                           let q122 := q121 + q67
                                                           let q123 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 110598327
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q51
                                                           let q124 := q123 + q107
                                                           let q125 := q124 + q122
                                                           have q126 := HeckeWeil.Money.payScale 110598327 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q125 (q108 + q122) 1
                                                             (HeckeWeil.Money.payLeft _ _ _ q122 _ q117)
                                                           have q127 := HeckeWeil.Money.payLeaf 110598327 110598327
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                           have q128 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q127
                                                           have q129 := HeckeWeil.Money.payLeft _ _ _ q107 _ (HeckeWeil.Money.payLeft _ _ _ q51 _ q128)
                                                           have q130 := HeckeWeil.Money.payScale 110598327 1 q125 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 221196654
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q51 + q107 + q122)
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q122 _ q129)
                                                           have q132 := HeckeWeil.Money.payLeaf 110598327 110598327 (Real.log (Real.exp
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                           have q133 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 134217727 0))) _ q132
                                                           have q134 := HeckeWeil.Money.payRight _ _ _ q121 _ (HeckeWeil.Money.payRight _ _ _ q66 _ q133)
                                                           have q136 := HeckeWeil.Money.payLeaf 0 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 (Real.log 1)
                                                           have q137 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1595475000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001880171559
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ q49 _ q136)
                                                           have q138 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 110598327
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q137
                                                           let q139 := q66 + (HeckeWeil.Money.scale 221196654 (Real.log (Real.exp
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 134217727 0))))
                                                           have q140 := HeckeWeil.Money.payLeft _ _ _ (q121 + q139) _ (HeckeWeil.Money.payLeft _ _ _ q107 _ q138)
                                                           have q142 := HeckeWeil.Money.payLeft _ _ _ q139 _
                                                             (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 _ q120 q104 _
                                                             (@HeckeWeil.Money.payLeft 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 _ _ q119 _
                                                             (@HeckeWeil.Money.payLeaf 0 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 _)))
                                                           let q143 := q49 + HeckeWeil.Money.scale 0 (Real.log 1)
                                                           let q144 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 110598327
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1595475000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001880171559
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q143) + q107
                                                           have q145 := HeckeWeil.Money.payLeaf 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))
                                                           have q146 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 134217727 0))) _ q145
                                                           have q147 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 221196654 (Real.log (Real.exp
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q146
                                                           let q148 := q104 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0)) + q119)
                                                           have q149 := HeckeWeil.Money.payRight _ _ _ q148 _ (HeckeWeil.Money.payRight _ _ _ q66 _ q147)
                                                           let q150 := q66 + (HeckeWeil.Money.scale 221196654 (Real.log (Real.exp
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051203218
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 134217727 0))))
                                                           let q151 := q148 + q150
                                                           let q152 := q144 + q151
                                                           have q153 := HeckeWeil.Money.payScale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 1 (q144 + (q148 + q139)) q152
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) (HeckeWeil.Money.payRight _ _ _ q144 _ q149)
                                                           have q154 := HeckeWeil.Money.payLeaf 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 134217727 0))
                                                           have q155 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051203218
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q154
                                                           have q156 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 221196654 (Real.log (Real.exp
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q155
                                                           have q157 := HeckeWeil.Money.payRight _ _ _ q148 _ (HeckeWeil.Money.payRight _ _ _ q66 _ q156)
                                                           have q158 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q153 (HeckeWeil.Money.payRight _ _ _ q144 _ q157)
                                                           have q160 := HeckeWeil.Money.payLeaf 1595475000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001880171559 586575000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000691243443
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           have q161 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 110598327
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
                                                             (HeckeWeil.Money.payLeft _ _ _ q143 _ q160)
                                                           have q162 := HeckeWeil.Money.payLeft _ _ _ q151 _ (HeckeWeil.Money.payLeft _ _ _ q107 _ q161)
                                                           have q163 := HeckeWeil.Money.payScale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 27 q152
                                                             (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 110598327
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2182050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002571415002
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q143) + q107 + q151) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q162
                                                           have q164 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2182050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002571415002
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ q49 _ q136)
                                                           have q165 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 110598327
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q164
                                                           have q166 := HeckeWeil.Money.payLeft _ _ _ q151 _ (HeckeWeil.Money.payLeft _ _ _ q107 _ q165)
                                                           have q170 := HeckeWeil.Money.payLeaf 0 404085000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000476189927400000 q8
                                                           have q171 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609
                                                             (Real.log 1)) _ q170
                                                           have q172 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2182050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002571415002
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q171
                                                           have q173 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 110598327
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q172
                                                           have q174 := HeckeWeil.Money.payLeft _ _ _ q151 _ (HeckeWeil.Money.payLeft _ _ _ q107 _ q173)
                                                           have q175 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0))) _
                                                             (@HeckeWeil.Money.payRight 404085000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000476189927400000 q62 _ q118 q25
                                                             (@HeckeWeil.Money.payLeaf 404085000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000476189927400000 404085000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000476189927400000 q25))
                                                           have q176 := HeckeWeil.Money.payLeft _ _ _ q150 _ (HeckeWeil.Money.payRight _ _ _ q104 _ q175)
                                                           let q177 := HeckeWeil.Money.scale 0 q8
                                                           let q178 := q177 + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 (Real.log 1)
                                                           let q179 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 110598327
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2182050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002571415002
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q178)
                                                           let q180 := q179 + q107
                                                           have q182 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0)) + (q118 + HeckeWeil.Money.scale 808170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000952379854800000 q25)) _
                                                             (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 _ q61 q103 q26
                                                             (@HeckeWeil.Money.payLeaf 0 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 q26))
                                                           have q183 := HeckeWeil.Money.payRight _ _ _ q180 _ (HeckeWeil.Money.payLeft _ _ _ q150 _ q182)
                                                           let q184 := HeckeWeil.Money.scale 0 q26
                                                           let q185 := q103 + q184
                                                           have q186 := HeckeWeil.Money.payLeaf 0 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0))
                                                           have q187 := HeckeWeil.Money.payLeft _ _ _
                                                             (q118 + HeckeWeil.Money.scale 808170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000952379854800000 q25) _ q186
                                                           have q188 := HeckeWeil.Money.payLeft _ _ _ q150 _ (HeckeWeil.Money.payRight _ _ _ q185 _ q187)
                                                           have q189 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q180 _ q188)
                                                             (@HeckeWeil.Money.payLeft 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 q180 _ _ q22
                                                             (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 q107 _ q179 q22
                                                             (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 q98 _ q71 q22 q95)))
                                                           let q191 := q185 + (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0)) + (q118 + HeckeWeil.Money.scale 808170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000952379854800000 q25))
                                                           have q192 := HeckeWeil.Money.payLeaf 0 110598327 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                           have q193 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 110598327 (Real.log q8) + HeckeWeil.Money.scale 0 q35) _ q192
                                                           have q194 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 221196654 (Real.log (Real.exp
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051203218
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 134217727 0)))) _ q193
                                                           let q195 := q53 + (q94 + q54)
                                                           let q196 := q71 + q195
                                                           let q197 := q179 + q196
                                                           have q198 := HeckeWeil.Money.payRight _ _ _ q197 _ (HeckeWeil.Money.payRight _ _ _ q191 _ q194)
                                                           have q199 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 110598327 (Real.log q8)) _ (HeckeWeil.Money.payLeaf 0 110598327 q35)
                                                           have q200 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 110598327 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q199
                                                           have q201 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 221196654 (Real.log (Real.exp
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051203218
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 134217727 0)))) _ q200
                                                           have q202 := HeckeWeil.Money.payRight _ _ _ q197 _ (HeckeWeil.Money.payRight _ _ _ q191 _ q201)
                                                           have q203 := HeckeWeil.Money.payLeaf 110598327 110598327 (Real.log q8)
                                                           have q204 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q35) _ q203
                                                           have q205 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q204
                                                           have q206 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 221196654 (Real.log (Real.exp
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051203218
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 134217727 0)))) _ q205
                                                           have q207 := HeckeWeil.Money.payRight _ _ _ q197 _ (HeckeWeil.Money.payRight _ _ _ q191 _ q206)
                                                           let q209 := HeckeWeil.Money.scale 221196654 (Real.log q8)
                                                           let q210 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q209 + HeckeWeil.Money.scale 0 q35)
                                                           let q211 := q191 + (q210 + (HeckeWeil.Money.scale 221196654 (Real.log (Real.exp
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 134217727 0)))))
                                                           let q212 := q197 + q211
                                                           have q213 := HeckeWeil.Money.payScale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029461 869 q212
                                                             (q197 + (q191 + (q210 + (HeckeWeil.Money.scale 221196654 (Real.log (Real.exp
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051203218
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 134217727 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))
                                                             (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 _ _ q197 _
                                                             (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 _ _ q191 _
                                                             (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 _ _ _ _ q147)))
                                                           have q214 := HeckeWeil.Money.payLeaf 2182050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002571415002 1008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001188928116
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           have q215 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 110598327
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
                                                             (HeckeWeil.Money.payLeft _ _ _ q178 _ q214)
                                                           have q216 := HeckeWeil.Money.payLeft _ _ _ q211 _ (HeckeWeil.Money.payLeft _ _ _ q196 _ q215)
                                                           let q217 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 110598327
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 3190950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003760343118
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q178)
                                                           let q218 := q217 + q196
                                                           have q219 := HeckeWeil.Money.payScale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029461 40356 q212 (q218 + q211) (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) q216
                                                           have q220 := HeckeWeil.Money.payRight _ _ _ q209 _ (HeckeWeil.Money.payLeaf 0 110598327 q35)
                                                           have q221 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q220
                                                           have q222 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 110598327 (Real.log (Real.exp
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 134217727 0)))) _ q221
                                                           have q223 := HeckeWeil.Money.payRight _ _ _ q218 _ (HeckeWeil.Money.payRight _ _ _ q191 _ q222)
                                                           have q227 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0))) _
                                                             (@HeckeWeil.Money.payRight 404085000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000476189927400000 q62 _ q118 q25
                                                             (@HeckeWeil.Money.payLeaf 404085000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000476189927400000 404085000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000476189927400000 q25))
                                                           let q228 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q209 + HeckeWeil.Money.scale 110598327 q35) + (HeckeWeil.Money.scale 110598327
                                                             (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 134217727 0))))
                                                           have q229 := HeckeWeil.Money.payLeft _ _ _ q228 _ (HeckeWeil.Money.payRight _ _ _ q185 _ q227)
                                                           have q231 := HeckeWeil.Money.payLeft _ _ _ q228 _
                                                             (@HeckeWeil.Money.payLeft 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 q185 _ q63 q23
                                                             (@HeckeWeil.Money.payLeft 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 q103 q60 q184 q23
                                                             (@HeckeWeil.Money.payLeaf 0 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 q23)))
                                                           let q232 := q217 + (q72 + q195)
                                                           have q234 := HeckeWeil.Money.payRight _ _ _ q72 _
                                                             (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 q55 _ q53 q21
                                                             (@HeckeWeil.Money.payLeft 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 _ q94 q54 q21
                                                             (@HeckeWeil.Money.payLeaf 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 q21)))
                                                           have q235 := HeckeWeil.Money.payLeft _ _ _ (q60 + q184 + q63 + q228) _ (HeckeWeil.Money.payRight _ _ _ q217 _ q234)
                                                           have q236 := HeckeWeil.Money.payLeft _ _ _ q228 _
                                                             (@HeckeWeil.Money.payLeft 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 _ _ q63 q26
                                                             (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 q184 q61 q60 q26
                                                             (@HeckeWeil.Money.payLeaf 0 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 q26)))
                                                           have q237 := HeckeWeil.Money.payRight _ _ _ (q217 + q73) _ q236
                                                           have q239 := HeckeWeil.Money.payLeft _ _ _ (q64 + q228) _
                                                             (@HeckeWeil.Money.payLeft 404085000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000476189927400000 q217 _ q73 q8
                                                             (@HeckeWeil.Money.payRight 404085000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000476189927400000 _ _ _ q8
                                                             (@HeckeWeil.Money.payRight 404085000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000476189927400000 q178 q50 _ q8 q171)))
                                                           have q241 := HeckeWeil.Money.payLeaf 3190950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001880171559 1880171559 (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           have q242 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 110598327
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q50 _ q241)
                                                           let q243 := q64 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q65 + (HeckeWeil.Money.scale 110598327 (Real.log (Real.exp
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 134217727 0)))))
                                                           have q244 := HeckeWeil.Money.payLeft _ _ _ q243 _ (HeckeWeil.Money.payLeft _ _ _ q73 _ q242)
                                                           let q245 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 110598327
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 3190950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001880171559
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q50) + q73
                                                           let q246 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 110598327
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 3190950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003760343118
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q50) + q73
                                                           have q247 := HeckeWeil.Money.payScale 110598327 17 (q245 + q243) (q246 + q243) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q244
                                                           have q248 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 110598327 q35) _ q203
                                                           have q249 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q248
                                                           have q250 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 110598327 (Real.log (Real.exp
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 134217727 0)))) _ q249
                                                           have q251 := HeckeWeil.Money.payRight _ _ _ q246 _ (HeckeWeil.Money.payRight _ _ _ q64 _ q250)
                                                           have q252 := HeckeWeil.Money.payRight _ _ _ q245 _ (@HeckeWeil.Money.payRight 110598327 _ q67 q64 _ (@HeckeWeil.Money.payLeft 110598327 _ q66 _ _
                                                             (@HeckeWeil.Money.payLeft 110598327 _ _ q65 _ q192)))
                                                           have q253 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           have q257 := HeckeWeil.Money.payLeaf 1595475000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001880171559 1595475000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           have q258 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 110598327
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q50 _ q257)
                                                           have q259 := HeckeWeil.Money.payLeft _ _ _ q68 _ (HeckeWeil.Money.payLeft _ _ _ q73 _ q258)
                                                           let q260 := q123 + q73 + q68
                                                           have q261 := HeckeWeil.Money.payScale 159547500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000 q260 (q245 + q68) (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) q259
                                                           have q262 := HeckeWeil.Money.payScale 159547500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6932 q260 q74 1
                                                             (@HeckeWeil.Money.payLeft 1105983270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q68 _
                                                             (@HeckeWeil.Money.payLeft 1105983270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q123 q52 q73 _
                                                             (HeckeWeil.Money.payLeft _ _ _ q51 _ q116)))
                                                           have q267 := fun (q14 : q17 = HeckeWeil.Money.scale 100 q18 → q20 = HeckeWeil.Money.scale 14000 q17 → q21 = -q20 → q22 = -q23 → q24 = HeckeWeil.Money.scale 200000 q17 → Real.log 1 = 0 → Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 134217727 0) → Real.log (HeckeWeil.Money.NormLemma.qp 134217727 0) = HeckeWeil.Money.scale 27 (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → q25 = q8 → q26 = q27 → HeckeWeil.Money.scale 869 (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) ≤ HeckeWeil.Money.scale 40356 (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) → q25 ≤ q18 → q24 ≤ q23 → q21 < q26 → 0 < q8 → q28 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (q29 : q21 < q26) (q30 : q24 ≤ q23)
                                                             (q31 : q26 = q27) (q32 : q25 ≤ q18) (q33 : q25 = q8) (q34 : Real.log (Real.exp
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q35) (q36 : HeckeWeil.Money.scale 869
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) ≤ HeckeWeil.Money.scale 40356 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q37 : Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 134217727 0) = HeckeWeil.Money.scale 27 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q38 : Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 134217727 0)) (q39 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q40 : Real.log 1 = 0)
                                                             (q41 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                             (q42 : HeckeWeil.Money.scale 1
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                                                             (q43 : q24 = HeckeWeil.Money.scale 200000 q17) (q44 : q22 = -q23) (q45 : q21 = -q20) (q46 : q20 = HeckeWeil.Money.scale 14000 q17) (q47 : q17 = HeckeWeil.Money.scale 100 q18) =>
                                                             have q77 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q75 (HeckeWeil.Money.payLeft _ _ _ q68 _ q76) (HeckeWeil.Money.flipEq _ _ q47) :);
                                                             have q86 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q79 q85 (@HeckeWeil.Money.weakenEq q20 _ q46) :); have q92 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                             (HeckeWeil.Money.payNeg _ _ _ _ q89) q91 (@HeckeWeil.Money.flipEq q21 _ q45) :); have q101 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q68 _ q96) q100
                                                             (HeckeWeil.Money.weakenEq _ _ q44) :); have q112 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q109 (HeckeWeil.Money.payRight _ _ _ q108 _ q111) (@HeckeWeil.Money.flipEq q24 _ q43) :);
                                                             have q113 := (HeckeWeil.Money.stepLL _ _ _ q92 (HeckeWeil.Money.stepLL _ _ _ q101 q112) :); have q114 := (HeckeWeil.Money.stepLL _ _ _
                                                             (HeckeWeil.Money.stepLL _ _ _ q77 q86) q113 :); have q131 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q126 q130 (@HeckeWeil.Money.flipEq _ _ q42) :);
                                                             have q135 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q122 _ q129) (HeckeWeil.Money.payRight _ _ _ q124 _ q134) (@HeckeWeil.Money.flipEq _ _ q41) :);
                                                             have q141 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q140
                                                             (@HeckeWeil.Money.payZero 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 _) (HeckeWeil.Money.weakenEq _ _ q40) :);
                                                             have q159 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q144 _ q142) q158 (@HeckeWeil.Money.weakenEq _ _ q38) :);
                                                             have q167 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q144 _ q157) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q163 q166)
                                                             (@HeckeWeil.Money.weakenEq _ _ q37) :); have q168 := (HeckeWeil.Money.stepLL _ _ _ q141 (HeckeWeil.Money.stepLL _ _ _ q159 q167) :); have q169 := (HeckeWeil.Money.stepLL _ _ _
                                                             (HeckeWeil.Money.stepLL _ _ _ q131 q135) q168 :); have q181 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q174 (HeckeWeil.Money.payRight _ _ _ q180 _ q176)
                                                             (HeckeWeil.Money.flipEq _ _ q33) :); have q190 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q183 q189 (HeckeWeil.Money.weakenEq _ _ q31) :);
                                                             have q224 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 110598327 _ q211 q218 _ (@HeckeWeil.Money.payRight 110598327 _ _ q191 _
                                                             (@HeckeWeil.Money.payRight 110598327 _ _ q210 _ q133))) q223 q34 :); have q225 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q213 q219 q36) q224 :);
                                                             have q230 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q218 _ q229)
                                                             (@HeckeWeil.Money.payLeft 404085000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000476189927400000 q218 _ _ q18
                                                             (@HeckeWeil.Money.payRight 404085000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000476189927400000 q196 _ q217 q18
                                                             (@HeckeWeil.Money.payLeft 404085000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000476189927400000 q71 q72 q195 q18
                                                             (HeckeWeil.Money.payRight _ _ _ q58 _ q57)))) q32 :); have q233 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                             (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 _ _ _ q24
                                                             (@HeckeWeil.Money.payLeft 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 _ _ q228 q24
                                                             (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025601609 q63 q120 q185 q24 q110)))
                                                             (HeckeWeil.Money.payRight _ _ _ q232 _ q231) q30 :); have q238 := (HeckeWeil.Money.stepLT _ _ _ q233 (HeckeWeil.Money.payLt _ _ _ _ _ _ q235 q237 q29) :); have q266 := (fun
                                                             (q48 : 0 < q8) => have q208 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q198 q202) q207 (@HeckeWeil.Money.flipEq _ _
                                                             (@HeckeWeil.Money.DB.mulLogP _ q7 q48)) :); have q226 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q181 q190) (HeckeWeil.Money.stepLL _ _ _ q208 q225) :);
                                                             have q240 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                             (@HeckeWeil.Money.payZero 404085000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000476189927400000 _) q239 q48 :);
                                                             have q254 := (q14 q47 q46 q45 q44 q43 q40 q38 q37 q33 q31 q36 q32 q30 q29 q48 :); have q255 := (HeckeWeil.Money.Bridge.cmpLe _ q28 _ (@HeckeWeil.Money.Bridge.dyadic _ q8 _
                                                             (@HeckeWeil.Money.Bridge.right q8) 17) _ _ _ q253 q48 q254 :); have q256 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q247 q251) q252 q255 :);
                                                             have q263 := (HeckeWeil.Money.stepLT _ _ _ q256 (HeckeWeil.Money.payLt _ _ _ _ _ _ q261 q262 q39) :); have q264 := (HeckeWeil.Money.stepTT _ _ _
                                                             (HeckeWeil.Money.stepLT _ _ _ q230 q238) (HeckeWeil.Money.stepTT _ _ _ q240 q263) :); have q265 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q114 q169)
                                                             (HeckeWeil.Money.stepLT _ _ _ q226 q264) :); (HeckeWeil.Money.crash _ q265 :) :); (HeckeWeil.Money.refuteLt _ _ q266 :)
                                                           let q284 := HeckeWeil.Money.scale 16163400000 q8
                                                           let q285 := HeckeWeil.Money.scale 63819 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (q284 + HeckeWeil.Money.scale 869 (Real.log 1))
                                                           let q286 := HeckeWeil.Money.scale 869 q20
                                                           let q287 := HeckeWeil.Money.scale 869 q21
                                                           let q288 := q286 + q287
                                                           have q289 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 173800000 q17) _ (HeckeWeil.Money.payLeaf 0 16163400000 q18)
                                                           have q290 := HeckeWeil.Money.payRight _ _ _ q285 _ (HeckeWeil.Money.payLeft _ _ _ q288 _ q289)
                                                           let q291 := HeckeWeil.Money.scale 869 q22 + HeckeWeil.Money.scale 869 q23
                                                           let q292 := HeckeWeil.Money.scale 869 q26
                                                           let q293 := q292 + HeckeWeil.Money.scale 869 (Real.log (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0))
                                                           let q294 := HeckeWeil.Money.scale 16163400000 q25
                                                           let q295 := HeckeWeil.Money.scale 869 q24 + q294 + (HeckeWeil.Money.scale 869 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 869 (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 134217727 0)))
                                                           let q296 := q291 + q293 + q295
                                                           let q297 := HeckeWeil.Money.scale 173800000 q17 + q70
                                                           let q298 := HeckeWeil.Money.scale 173800000 q17 + HeckeWeil.Money.scale 16163400000 q18
                                                           let q299 := q298 + q288
                                                           let q300 := q285 + q299 + q296
                                                           have q301 := HeckeWeil.Money.payScale 161634000 100 (q285 + (q297 + q288) + q296) q300 q18 (HeckeWeil.Money.payLeft _ _ _ q296 _ q290)
                                                           have q302 := HeckeWeil.Money.payRight _ _ _ q285 _ (@HeckeWeil.Money.payLeft 161634000 q297 _ q288 q17 (@HeckeWeil.Money.payLeft 161634000 _ _ q70 q17
                                                             (@HeckeWeil.Money.payLeaf 173800000 161634000 q17)))
                                                           have q304 := HeckeWeil.Money.payLeft _ _ _ q287 _ (HeckeWeil.Money.payLeaf 0 869 q20)
                                                           have q305 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 335434000 q17 + q70) _ q304
                                                           have q306 := HeckeWeil.Money.payLeft _ _ _ q296 _ (HeckeWeil.Money.payRight _ _ _ q285 _ q305)
                                                           let q307 := q80 + q287
                                                           have q308 := HeckeWeil.Money.payLeft _ _ _ q307 _ (@HeckeWeil.Money.payLeft 12166000 _ _ q70 q17 (@HeckeWeil.Money.payLeaf 335434000 12166000 q17))
                                                           have q309 := HeckeWeil.Money.payLeft _ _ _ q296 _ (HeckeWeil.Money.payRight _ _ _ q285 _ q308)
                                                           let q310 := HeckeWeil.Money.scale 347600000 q17 + q70
                                                           have q311 := HeckeWeil.Money.payScale 869 14000 (q285 + (HeckeWeil.Money.scale 335434000 q17 + q70 + q307) + q296) (q285 + (q310 + q307) + q296) q17 q309
                                                           have q313 := HeckeWeil.Money.payNeg _ _ _ _ (@HeckeWeil.Money.payLeft 869 _ _ q296 q20 (@HeckeWeil.Money.payRight 869 _ _ q285 q20
                                                             (@HeckeWeil.Money.payRight 869 q307 q288 q310 q20 q304)))
                                                           have q314 := HeckeWeil.Money.payRight _ _ _ q285 _ (@HeckeWeil.Money.payRight 869 q288 _ q310 q21 (@HeckeWeil.Money.payRight 869 q287 _ q286 q21
                                                             (@HeckeWeil.Money.payLeaf 869 869 q21)))
                                                           have q316 := HeckeWeil.Money.payLeft _ _ _ q295 _ (@HeckeWeil.Money.payLeft 869 _ q291 q293 q22 (@HeckeWeil.Money.payLeft 869 _ _ _ q22 (@HeckeWeil.Money.payLeaf 0 869 q22)))
                                                           let q317 := q286 + HeckeWeil.Money.scale 1738 q21
                                                           let q318 := q285 + (q310 + q317)
                                                           have q319 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q22) _ (HeckeWeil.Money.payLeaf 0 869 q23)
                                                           have q320 := HeckeWeil.Money.payLeft _ _ _ q295 _ (HeckeWeil.Money.payLeft _ _ _ q293 _ q319)
                                                           have q321 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q318 _ q320)
                                                           have q324 := HeckeWeil.Money.payLeft _ _ _ q317 _ (@HeckeWeil.Money.payLeft 173800000 _ _ q70 q17 (@HeckeWeil.Money.payLeaf 173800000 173800000 q17))
                                                           let q325 := HeckeWeil.Money.scale 0 q22 + q103
                                                           let q326 := q325 + q293
                                                           let q327 := q326 + q295
                                                           have q328 := HeckeWeil.Money.payLeft _ _ _ q327 _ (HeckeWeil.Money.payRight _ _ _ q285 _ q324)
                                                           let q329 := q297 + q317
                                                           let q330 := q285 + q329
                                                           have q331 := HeckeWeil.Money.payScale 869 200000 (q330 + q327) (q318 + q327) q17 q328
                                                           have q332 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 869 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 869 (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 134217727 0))) _ (@HeckeWeil.Money.payLeft 869 _ _ q294 q24 (@HeckeWeil.Money.payLeaf 869 869 q24))
                                                           have q333 := HeckeWeil.Money.payRight _ _ _ q330 _ (HeckeWeil.Money.payRight _ _ _ q326 _ q332)
                                                           have q335 := HeckeWeil.Money.payRight _ _ _ q284 _ (HeckeWeil.Money.payLeaf 0 869 (Real.log 1))
                                                           have q336 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 63819 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q335
                                                           let q337 := HeckeWeil.Money.scale 1738 q24
                                                           let q338 := q337 + q294
                                                           let q339 := q338 + (HeckeWeil.Money.scale 869 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 869 (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 134217727 0)))
                                                           have q340 := HeckeWeil.Money.payLeft _ _ _ (q326 + q339) _ (HeckeWeil.Money.payLeft _ _ _ q329 _ q336)
                                                           have q342 := HeckeWeil.Money.payLeft _ _ _ q339 _ (@HeckeWeil.Money.payRight 869 _ q293 q325 _ (@HeckeWeil.Money.payRight 869 _ _ q292 _ (@HeckeWeil.Money.payLeaf 0 869 _)))
                                                           let q343 := q284 + HeckeWeil.Money.scale 0 (Real.log 1)
                                                           let q344 := HeckeWeil.Money.scale 63819 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q343 + q329
                                                           let q345 := q325 + (q292 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0)))
                                                           have q346 := HeckeWeil.Money.payLeaf 869 869 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))
                                                           have q347 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 869 (Real.log (HeckeWeil.Money.NormLemma.qp 134217727 0))) _ q346
                                                           have q348 := HeckeWeil.Money.payRight _ _ _ q345 _ (HeckeWeil.Money.payRight _ _ _ q338 _ q347)
                                                           let q349 := q345 + (q338 + (HeckeWeil.Money.scale 1738 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 869 (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 134217727 0))))
                                                           let q350 := q344 + q349
                                                           have q351 := HeckeWeil.Money.payScale 869 1 (q344 + (q345 + q339)) q350 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) (HeckeWeil.Money.payRight _ _ _ q344 _ q348)
                                                           have q352 := HeckeWeil.Money.payLeaf 869 869 (Real.log (HeckeWeil.Money.NormLemma.qp 134217727 0))
                                                           have q353 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1738 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q352
                                                           have q354 := HeckeWeil.Money.payRight _ _ _ q345 _ (HeckeWeil.Money.payRight _ _ _ q338 _ q353)
                                                           have q355 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q351 (HeckeWeil.Money.payRight _ _ _ q344 _ q354)
                                                           have q357 := HeckeWeil.Money.payLeaf 63819 23463 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           have q358 := HeckeWeil.Money.payLeft _ _ _ q329 _ (HeckeWeil.Money.payLeft _ _ _ q343 _ q357)
                                                           have q359 := HeckeWeil.Money.payScale 869 27 q350 (HeckeWeil.Money.scale 87282 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q343 + q329 + q349) (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q349 _ q358)
                                                           have q360 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q359 (@HeckeWeil.Money.payLeft 869 _ _ q349 _ (@HeckeWeil.Money.payLeft 869 _ _ q329 _
                                                             (@HeckeWeil.Money.payRight 869 q343 _ _ _ q335)))
                                                           have q363 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 869 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 16163400000 q8)
                                                           have q364 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 87282 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q363
                                                           have q365 := HeckeWeil.Money.payLeft _ _ _ q349 _ (HeckeWeil.Money.payLeft _ _ _ q329 _ q364)
                                                           have q366 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1738 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 869 (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 134217727 0))) _ (@HeckeWeil.Money.payRight 16163400000 q294 _ q337 q25 (@HeckeWeil.Money.payLeaf 16163400000 16163400000 q25))
                                                           let q367 := q177 + HeckeWeil.Money.scale 869 (Real.log 1)
                                                           let q368 := HeckeWeil.Money.scale 87282 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q367 + q329
                                                           have q369 := HeckeWeil.Money.payRight _ _ _ q368 _ (HeckeWeil.Money.payRight _ _ _ q345 _ q366)
                                                           let q371 := q337 + HeckeWeil.Money.scale 32326800000 q25
                                                           let q372 := q371 + (HeckeWeil.Money.scale 1738 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 869 (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 134217727 0)))
                                                           have q373 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0))) _ (HeckeWeil.Money.payLeaf 0 869 q26)
                                                           have q374 := HeckeWeil.Money.payLeft _ _ _ q372 _ (HeckeWeil.Money.payRight _ _ _ q325 _ q373)
                                                           have q375 := HeckeWeil.Money.payLeaf 0 869 (Real.log (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0))
                                                           have q376 := HeckeWeil.Money.payRight _ _ _ q325 _ (HeckeWeil.Money.payRight _ _ _ q184 _ q375)
                                                           have q377 := HeckeWeil.Money.payRight _ _ _ q368 _ (HeckeWeil.Money.payLeft _ _ _ q372 _ q376)
                                                           have q378 := HeckeWeil.Money.payLeft _ _ _ q103 _ (HeckeWeil.Money.payLeaf 0 869 q22)
                                                           let q379 := q184 + HeckeWeil.Money.scale 869 (Real.log (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0))
                                                           have q380 := HeckeWeil.Money.payLeft _ _ _ q372 _ (HeckeWeil.Money.payLeft _ _ _ q379 _ q378)
                                                           have q381 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q377 (HeckeWeil.Money.payRight _ _ _ q368 _ q380)
                                                           let q383 := HeckeWeil.Money.scale 869 q22 + q103 + q379
                                                           let q384 := q383 + (q371 + (HeckeWeil.Money.scale 869 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 869 (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 134217727 0))))
                                                           let q385 := q368 + q384
                                                           have q386 := HeckeWeil.Money.payScale 1 869 q385 (q368 + (q383 + q372)) (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) (@HeckeWeil.Money.payRight 869 _ _ q368 _
                                                             (@HeckeWeil.Money.payRight 869 _ q372 _ _ (@HeckeWeil.Money.payRight 869 _ _ q371 _ q347)))
                                                           have q387 := HeckeWeil.Money.payLeaf 87282 40356 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           have q388 := HeckeWeil.Money.payLeft _ _ _ q329 _ (HeckeWeil.Money.payLeft _ _ _ q367 _ q387)
                                                           let q389 := HeckeWeil.Money.scale 127638 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q367
                                                           let q390 := q389 + q329
                                                           have q391 := HeckeWeil.Money.payScale 1 40356 q385 (q390 + q384) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q384 _ q388)
                                                           have q392 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 869 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 869 (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 134217727 0))) _ (@HeckeWeil.Money.payRight 16163400000 q294 _ q337 q25 (@HeckeWeil.Money.payLeaf 16163400000 16163400000 q25))
                                                           have q393 := HeckeWeil.Money.payRight _ _ _ q390 _ (HeckeWeil.Money.payRight _ _ _ q383 _ q392)
                                                           let q397 := q389 + (q298 + q317)
                                                           have q398 := HeckeWeil.Money.payRight _ _ _ q397 _ (@HeckeWeil.Money.payLeft 869 q383 _ q295 q23 (@HeckeWeil.Money.payLeft 869 _ q291 q379 q23
                                                             (@HeckeWeil.Money.payRight 869 q103 _ _ q23 (HeckeWeil.Money.payLeaf 0 869 q23))))
                                                           have q400 := HeckeWeil.Money.payRight _ _ _ q298 _ (@HeckeWeil.Money.payRight 869 q287 _ q286 q21 (@HeckeWeil.Money.payLeaf 869 869 q21))
                                                           have q401 := HeckeWeil.Money.payLeft _ _ _ (q291 + q379 + q295) _ (HeckeWeil.Money.payRight _ _ _ q389 _ q400)
                                                           have q402 := HeckeWeil.Money.payRight _ _ _ (q389 + q299) _ (@HeckeWeil.Money.payLeft 869 _ _ q295 q26 (@HeckeWeil.Money.payRight 869 q379 q293 q291 q26
                                                             (@HeckeWeil.Money.payLeft 869 q184 q292 _ q26 (HeckeWeil.Money.payLeaf 0 869 q26))))
                                                           have q404 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 869 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 7798516032 q8)
                                                           have q405 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 127638 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q404
                                                           have q406 := HeckeWeil.Money.payLeft _ _ _ q296 _ (HeckeWeil.Money.payLeft _ _ _ q299 _ q405)
                                                           have q408 := HeckeWeil.Money.payLeaf 63819 63819 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           have q409 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7798516032 q8 + HeckeWeil.Money.scale 869 (Real.log 1)) _ q408
                                                           have q410 := HeckeWeil.Money.payLeft _ _ _ q296 _ (HeckeWeil.Money.payLeft _ _ _ q299 _ q409)
                                                           have q411 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 869 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 7798516032 8364883968 q8)
                                                           have q412 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 63819 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q411
                                                           have q413 := HeckeWeil.Money.payLeft _ _ _ q296 _ (HeckeWeil.Money.payLeft _ _ _ q299 _ q412)
                                                           have q414 := HeckeWeil.Money.payScale 63819 131072 (HeckeWeil.Money.scale 63819 (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 7798516032 q8 + HeckeWeil.Money.scale 869 (Real.log 1)) + q299 + q296) q300 q8 q413
                                                           have q419 := fun (q268 : q17 = HeckeWeil.Money.scale 100 q18) (q269 : q20 = HeckeWeil.Money.scale 14000 q17) (q270 : q21 = -q20) (q271 : q22 = -q23)
                                                             (q272 : q24 = HeckeWeil.Money.scale 200000 q17) (q273 : Real.log 1 = 0) (q274 : Real.log (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0) = HeckeWeil.Money.scale 1
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 134217727 0)) (q275 : Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 134217727 0) = HeckeWeil.Money.scale 27 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q276 : q25 = q8) (q277 : q26 = q27)
                                                             (q278 : HeckeWeil.Money.scale 869 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) ≤ HeckeWeil.Money.scale 40356 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                             (q279 : q25 ≤ q18) (q280 : q24 ≤ q23) (q281 : q21 < q26) (q282 : 0 < q8) => have q303 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q301 (HeckeWeil.Money.payLeft _ _ _ q296 _ q302)
                                                             (HeckeWeil.Money.flipEq _ _ q268) :); have q312 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q306 q311 (@HeckeWeil.Money.weakenEq q20 _ q269) :);
                                                             have q315 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q313 (HeckeWeil.Money.payLeft _ _ _ q296 _ q314) (@HeckeWeil.Money.flipEq q21 _ q270) :);
                                                             have q322 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q318 _ q316) q321 (HeckeWeil.Money.weakenEq _ _ q271) :);
                                                             have q323 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q303 q312) (HeckeWeil.Money.stepLL _ _ _ q315 q322) :);
                                                             have q334 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q331 q333 (@HeckeWeil.Money.flipEq q24 _ q272) :); have q341 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q340
                                                             (@HeckeWeil.Money.payZero 869 _) (HeckeWeil.Money.weakenEq _ _ q273) :); have q356 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q344 _ q342) q355
                                                             (@HeckeWeil.Money.weakenEq _ _ q274) :); have q361 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q344 _ q354) q360 (@HeckeWeil.Money.weakenEq _ _ q275) :);
                                                             have q362 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q334 q341) (HeckeWeil.Money.stepLL _ _ _ q356 q361) :);
                                                             have q370 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q365 q369 (HeckeWeil.Money.flipEq _ _ q276) :); have q382 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                             (HeckeWeil.Money.payRight _ _ _ q368 _ q374) q381 (HeckeWeil.Money.weakenEq _ _ q277) :); have q394 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q393
                                                             (@HeckeWeil.Money.payLeft 16163400000 q390 _ _ q18 (@HeckeWeil.Money.payRight 16163400000 q329 _ q389 q18 (@HeckeWeil.Money.payLeft 16163400000 q297 q298 q317 q18 q289))) q279 :);
                                                             have q395 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q386 q391 q278) q394 :); have q396 := (HeckeWeil.Money.stepLL _ _ _
                                                             (HeckeWeil.Money.stepLL _ _ _ q370 q382) q395 :); have q399 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 869 _ _ _ q24
                                                             (@HeckeWeil.Money.payRight 869 q295 q339 q383 q24 q332)) q398 q280 :); have q403 := (HeckeWeil.Money.stepLT _ _ _ q399 (HeckeWeil.Money.payLt _ _ _ _ _ _ q401 q402 q281) :);
                                                             have q407 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 7798516032 _) q406 q282 :); have q418 := (fun (q283 : Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 1 0) < q28) => have q415 := (HeckeWeil.Money.stepTT _ _ _ q407 (HeckeWeil.Money.payLt _ _ _ _ _ _ q410 q414 q283) :);
                                                             have q416 := (HeckeWeil.Money.stepLT _ _ _ q396 (HeckeWeil.Money.stepTT _ _ _ q403 q415) :); have q417 := (HeckeWeil.Money.stepLT _ _ _
                                                             (HeckeWeil.Money.stepLL _ _ _ q323 q362) q416 :); (HeckeWeil.Money.crash _ q417 :) :); (HeckeWeil.Money.refuteLt _ _ q418 :)
                                                           have q420 := HeckeWeil.Money.DB.rpPos _ q7 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                           have q421 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q7)
                                                           have q422 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q421
                                                           have q423 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q422
                                                           have q424 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q15) q423
                                                           have q425 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.Translate.yes _ _ q424 (r_eq u))
                                                           have q426 := HeckeWeil.Money.DB.evenPos _ 100 (HeckeWeil.Money.stepTL _ _ _ q420 q425)
                                                           have q427 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q19) (HeckeWeil.Money.DB.evenPos _ 14000 q426)
                                                           have q428 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                           have q429 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
                                                           have q430 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
                                                           have q431 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
                                                           have q432 := HeckeWeil.Money.NormLemma.tr _ _ _ q429 (HeckeWeil.Money.NormLemma.tr _ _ _ q430 q431)
                                                           have q433 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q432
                                                           have q434 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q433
                                                           have q435 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                                                           have q436 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q434 q435)
                                                           have q437 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 63) q436
                                                           have q438 := HeckeWeil.Money.NormLemma.qp_mul 63 0 99999999999999999999 0 6399999999999999999999 0 rfl
                                                           have q439 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q437 q438) (HeckeWeil.Money.NormLemma.rr ((Nat.cast N)⁻¹))
                                                           have q440 := HeckeWeil.Money.NormLemma.tr _ (64 * OfScientific.ofScientific 1 false 20 * (Nat.cast N)⁻¹) _ (HeckeWeil.Money.Translate.rdiv r0 (Nat.cast N)) q439
                                                           have q441 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q440
                                                           have q442 := HeckeWeil.Money.NormLemma.tr _ _ _ q441 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass' _ _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                             (@HeckeWeil.Money.NormLemma.qp_mul 1 0 6399999999999999999999 0 12799999999999999999999 0 rfl) (HeckeWeil.Money.NormLemma.rr ((Nat.cast N)⁻¹))))
                                                           have q443 := HeckeWeil.Money.Translate.rdiv 1 (P u ^ (7 * A) :)
                                                           have q444 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q15) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                                           have q445 := HeckeWeil.Money.NormLemma.tr _ _ _ q444 (HeckeWeil.Money.NormLemma.rpnat q15 99)
                                                           have q446 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q15 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) q445
                                                           have q447 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 6) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                                                           have q448 := HeckeWeil.Money.NormLemma.qp_mul 6 0 1999 0 13999 0 rfl
                                                           have q449 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 7 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 7 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q447 q448)
                                                           have q450 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q446 q449
                                                           have q451 := HeckeWeil.Money.NormLemma.tr _ _ _ q450 (HeckeWeil.Money.NormLemma.rpnat q16 13999)
                                                           have q452 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 7) * A)) :) _ (HeckeWeil.Money.Translate.rpowN
                                                             (P u) (7 * A)) q451
                                                           have q453 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q452)
                                                           have q454 := HeckeWeil.Money.NormLemma.tr _ _ _ q453 (HeckeWeil.Money.NormLemma.ti1' (q19⁻¹))
                                                           have q455 := HeckeWeil.Money.Translate.r_le (skid N) _ _ _ q442 (HeckeWeil.Money.NormLemma.tr _ _ _ q443 q454)
                                                           have q457 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 99) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                                                           have q458 := HeckeWeil.Money.NormLemma.qp_mul 99 0 1999 0 199999 0 rfl
                                                           have q459 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 100 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 100 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q457 q458)
                                                           have q460 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q446 q459
                                                           have q461 := HeckeWeil.Money.NormLemma.tr _ _ _ q460 (HeckeWeil.Money.NormLemma.rpnat q16 199999)
                                                           have q462 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 100) * A)) :) _ (HeckeWeil.Money.Translate.rpowN
                                                             (P u) (100 * A)) q461
                                                           have q463 := HeckeWeil.Money.Translate.r_le _ _ _ _ q462 (HeckeWeil.Money.NormLemma.rr (Nat.cast N))
                                                           have q464 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 200000 q426) (HeckeWeil.Money.Translate.yes _ _ q463 fine)
                                                           have q466 := HeckeWeil.Money.NormLemma.ticomm q7 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           have q467 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                           have q468 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                             (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                             (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                           have q469 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q468
                                                           have q470 := HeckeWeil.Money.NormLemma.tr _ _ _ q469 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                           have q471 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q470
                                                           have q472 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q471) (HeckeWeil.Money.NormLemma.rr q7)
                                                           have q473 := HeckeWeil.Money.DB.logPosLe _ _ (@Real.exp_pos _) (HeckeWeil.Money.Translate.yes _ _ q472 (t_big u))
                                                           have q474 := HeckeWeil.Money.LogConst.powBound 95367431640624 1 869 40356 rfl
                                                           have q475 := HeckeWeil.Money.LogConst.splitLog 134217727 1 27 0 rfl
                                                           have q476 := HeckeWeil.Money.LogConst.splitLog 12799999999999999999999 95367431640624 1 134217727 rfl
                                                           have q477 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                                                           have q482 := fun (q1 : (¬skid N ≤ 1 / P u ^ (7 * A) :)) => have q456 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q455 q1) :);
                                                             have q465 := (HeckeWeil.Money.DB.mulLogP _ _ (@HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.DB.Same.nn q19 _ (HeckeWeil.Money.DB.invSame q19)
                                                             (@HeckeWeil.Money.DB.evenNN q16 7000)) q456) :); have q478 := (HeckeWeil.Money.protectCut _ q267 (HeckeWeil.Money.protectCut _ q419)
                                                             (HeckeWeil.Money.DB.logPosLt _ _ q427 q456) q464 q465 (HeckeWeil.Money.DB.logPosLe _ _ q420 q425)
                                                             (HeckeWeil.Money.DB.rpLog _ _ _ q466 q467) q473 q474 q475 q476 HeckeWeil.Money.LogConst.upper Real.log_one (@Real.log_exp _) q477 (HeckeWeil.Money.DB.powLog q16 200000)
                                                             (Real.log_inv (Nat.cast N)) (Real.log_inv q19) (HeckeWeil.Money.DB.powLog q16 14000) (HeckeWeil.Money.DB.powLog q15 100) :); have q479 := (HeckeWeil.Money.protectCut _ q13 q478
                                                             (@HeckeWeil.Money.stepTL _ _ q7 (@Real.exp_pos _) (HeckeWeil.Money.Translate.yes _ _ q472 (t_big u))) :); have q480 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q5
                                                             (@HeckeWeil.Money.payZero 10000 _) q479 :); have q481 := (HeckeWeil.Money.stepTT _ _ _ q2 (HeckeWeil.Money.stepTL _ _ _ q3 q480) :); (HeckeWeil.Money.crash _ q481 :)
                                                           exact Classical.byContradiction q482))


lemma path (h : Close W J l swt R R') :
    gap (unwarp (t.act R) p.padOffset) (unwarp (t.act R') p.padOffset) ≤
      1 / u.P ^ (2*A) := by
  obtain ⟨X,rfl,rfl,a,b⟩ := h.via
  let g (i) := unwarp (t.act (X i)) p.padOffset
  have k i (hi : i ≤ u.cap + 1) : gap (g 0) (g i) ≤ i * (1 / u.P ^ (7*A)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (gap_triangle ..).trans (add_le_add (ih (by omega))
        (p.step fine (a _).1 (a _).1 (a _).2 (b _ (by omega))))
  exact (k _ le_rfl).trans (by (set_option backward.isDefEq.respectTransparency false in
                                let q2 : ℝ := Nat.cast u.t
                                let q3 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q2
                                let q4 := HeckeWeil.Money.scale 8000000000 q3
                                let q5 := HeckeWeil.Money.scale 272225893536750770770699685945414569164799999999999999999999999999999999999999999999999999999999997574385620819489607201834588320572564370882559930690000 (Real.log
                                  (HeckeWeil.Money.NormLemma.qp 1 0)) + q4
                                let q6 := HeckeWeil.Money.scale 188706989399675634298249022297361379345039359999999999999999999999999999999999999999999999999999998318564112352070195712311736623820901621895790543954308 1 + HeckeWeil.Money.scale 2722258935367507707706996859454145691648000000000
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q5
                                let q7 : ℝ := Nat.cast (r u)
                                let q8 := q7 ^ 100
                                let q9 := Real.log q8
                                let q10 := HeckeWeil.Money.scale 2722258935367507707706996859454145691648000000000 (Real.log 1) + HeckeWeil.Money.scale 140000000 q9
                                let q11 := Real.log q7
                                let q12 := q8 ^ 4000
                                let q13 := Real.log q12
                                let q14 := HeckeWeil.Money.scale 10000 q13
                                let q15 := Real.log q12⁻¹
                                let q16 := HeckeWeil.Money.scale 10000 q15
                                let q17 := q14 + q16
                                have q18 := HeckeWeil.Money.payLeft _ _ _ q17 _ (HeckeWeil.Money.payLeaf 0 10000000000 q11)
                                have q19 := HeckeWeil.Money.payRight _ _ _ q6 _ (HeckeWeil.Money.payRight _ _ _ q10 _ q18)
                                let q20 := q8 ^ 14000
                                let q21 := Real.log q20
                                let q22 := HeckeWeil.Money.scale 10000 q21
                                let q23 := q20⁻¹
                                let q24 := Real.log q23
                                let q25 := q22 + HeckeWeil.Money.scale 10000 q24
                                let q26 : ℝ := Nat.cast (Param.cap u)
                                let q27 := q26 + 1
                                let q28 := Real.log (q23 * q27)
                                let q29 := HeckeWeil.Money.scale 10000 q28
                                let q30 := Real.log q27
                                let q31 := HeckeWeil.Money.scale 10000 q30
                                let q32 := q7 ^ 200000
                                let q33 := Real.log q32
                                let q34 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q2)
                                let q35 := HeckeWeil.Money.scale 8000000000 q34
                                let q36 := q35 + HeckeWeil.Money.scale 2722258935367507707706996859454145691648000000000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                let q37 := Real.log q3
                                let q38 := HeckeWeil.Money.scale 2722258935367507707706996859454145691648000000000 q37
                                let q39 := HeckeWeil.Money.scale 2722258935367507707706996859454145691648000000000 (Real.log q2)
                                let q40 := q39 + HeckeWeil.Money.scale 2722258935367507707706996859454145691648000000000 (Real.log (Real.exp
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                let q41 := q38 + q40
                                let q42 := q36 + q41
                                let q43 := q25 + (q29 + (q31 + HeckeWeil.Money.scale 10000 q33)) + q42
                                let q44 := HeckeWeil.Money.scale 0 q11
                                let q45 := HeckeWeil.Money.scale 10000000000 q11 + q17
                                let q46 := q10 + q45
                                let q47 := q6 + q46
                                have q48 := HeckeWeil.Money.payScale 100000000 100 (q6 + (q10 + (q44 + q17)) + q43) (q47 + q43) q11 (HeckeWeil.Money.payLeft _ _ _ q43 _ q19)
                                have q49 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2722258935367507707706996859454145691648000000000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 140000000 100000000 q9)
                                have q50 := HeckeWeil.Money.payRight _ _ _ q6 _ (HeckeWeil.Money.payLeft _ _ _ (q44 + q17) _ q49)
                                have q51 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q7 100)
                                have q52 := HeckeWeil.Money.payLe _ _ _ _ _ _ q48 (HeckeWeil.Money.payLeft _ _ _ q43 _ q50) q51
                                let q53 := HeckeWeil.Money.scale 2722258935367507707706996859454145691648000000000 (Real.log 1) + HeckeWeil.Money.scale 240000000 q9
                                have q54 := HeckeWeil.Money.payRight _ _ _ q53 _ (@HeckeWeil.Money.payRight 10000 _ q17 q44 q13 (@HeckeWeil.Money.payLeft 10000 _ q14 q16 q13 (@HeckeWeil.Money.payLeaf 0 10000 q13)))
                                have q55 := HeckeWeil.Money.payLeft _ _ _ q43 _ (HeckeWeil.Money.payRight _ _ _ q6 _ q54)
                                let q56 := HeckeWeil.Money.scale 0 q13
                                let q57 := q44 + (q56 + q16)
                                have q58 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2722258935367507707706996859454145691648000000000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 240000000 40000000 q9)
                                have q59 := HeckeWeil.Money.payRight _ _ _ q6 _ (HeckeWeil.Money.payLeft _ _ _ q57 _ q58)
                                let q60 := HeckeWeil.Money.scale 2722258935367507707706996859454145691648000000000 (Real.log 1) + HeckeWeil.Money.scale 280000000 q9
                                have q61 := HeckeWeil.Money.payScale 10000 4000 (q6 + (q53 + q57) + q43) (q6 + (q60 + q57) + q43) q9 (HeckeWeil.Money.payLeft _ _ _ q43 _ q59)
                                have q62 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q8 4000)
                                have q63 := HeckeWeil.Money.stepLL _ _ _ q52 (HeckeWeil.Money.payLe _ _ _ _ _ _ q55 q61 q62)
                                have q64 := HeckeWeil.Money.payRight _ _ _ q60 _ (@HeckeWeil.Money.payRight 10000 _ q17 q44 q13 (@HeckeWeil.Money.payLeft 10000 q56 q14 q16 q13 (@HeckeWeil.Money.payLeaf 0 10000 q13)))
                                have q65 := HeckeWeil.Money.payLeft _ _ _ q43 _ (HeckeWeil.Money.payRight _ _ _ q6 _ q64)
                                have q66 := HeckeWeil.Money.payRight _ _ _ q60 _ (@HeckeWeil.Money.payRight 10000 q17 _ q44 q15 (@HeckeWeil.Money.payRight 10000 q16 _ q14 q15 (@HeckeWeil.Money.payLeaf 10000 10000 q15)))
                                have q67 := HeckeWeil.Money.payLeft _ _ _ q43 _ (HeckeWeil.Money.payRight _ _ _ q6 _ q66)
                                have q68 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q65) q67 (@HeckeWeil.Money.flipEq q15 _ (@Real.log_inv q12))
                                let q69 := q14 + HeckeWeil.Money.scale 20000 q15
                                let q70 := q44 + q69
                                have q71 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2722258935367507707706996859454145691648000000000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 140000000 140000000 q9)
                                have q72 := HeckeWeil.Money.payRight _ _ _ q6 _ (HeckeWeil.Money.payLeft _ _ _ q70 _ q71)
                                let q73 := q6 + (q10 + q70)
                                have q74 := HeckeWeil.Money.payScale 10000 14000 (q73 + q43) (q6 + (q60 + q70) + q43) q9 (HeckeWeil.Money.payLeft _ _ _ q43 _ q72)
                                have q75 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 q24) _ (HeckeWeil.Money.payLeaf 10000 10000 q21)
                                have q76 := HeckeWeil.Money.payLeft _ _ _ (q29 + (q31 + HeckeWeil.Money.scale 10000 q33)) _ q75
                                have q77 := HeckeWeil.Money.payRight _ _ _ q73 _ (HeckeWeil.Money.payLeft _ _ _ q42 _ q76)
                                have q78 := HeckeWeil.Money.payLe _ _ _ _ _ _ q74 q77 (@HeckeWeil.Money.flipEq q21 _ (@HeckeWeil.Money.DB.powLog q8 14000))
                                have q79 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20000 q21) _ (HeckeWeil.Money.payLeaf 0 10000 q24)
                                have q80 := HeckeWeil.Money.payLeft _ _ _ (q29 + (q31 + HeckeWeil.Money.scale 10000 q33)) _ q79
                                have q81 := HeckeWeil.Money.payRight _ _ _ q73 _ (HeckeWeil.Money.payLeft _ _ _ q42 _ q80)
                                let q82 := HeckeWeil.Money.scale 0 q24
                                have q83 := HeckeWeil.Money.payLeft _ _ _ q82 _ (HeckeWeil.Money.payLeaf 10000 10000 q21)
                                have q84 := HeckeWeil.Money.payLeft _ _ _ (q29 + (q31 + HeckeWeil.Money.scale 10000 q33)) _ q83
                                have q85 := HeckeWeil.Money.payRight _ _ _ q73 _ (HeckeWeil.Money.payLeft _ _ _ q42 _ q84)
                                have q86 := HeckeWeil.Money.payLe _ _ _ _ _ _ q81 (HeckeWeil.Money.payNeg _ _ _ _ q85) (@HeckeWeil.Money.weakenEq q24 _ (@Real.log_inv q20))
                                have q87 := HeckeWeil.Money.stepLL _ _ _ q68 (HeckeWeil.Money.stepLL _ _ _ q78 q86)
                                let q88 := q22 + q82
                                have q89 := HeckeWeil.Money.payRight _ _ _ q88 _ (@HeckeWeil.Money.payRight 10000 _ _ q29 q33 (@HeckeWeil.Money.payRight 10000 _ _ q31 q33 (@HeckeWeil.Money.payLeaf 0 10000 q33)))
                                have q90 := HeckeWeil.Money.payRight _ _ _ q73 _ (HeckeWeil.Money.payLeft _ _ _ q42 _ q89)
                                have q91 := HeckeWeil.Money.payRight _ _ _ q6 _ (@HeckeWeil.Money.payRight 2000000000 q70 _ q10 q11 (@HeckeWeil.Money.payLeft 2000000000 q44 _ q69 q11 (@HeckeWeil.Money.payLeaf 0 2000000000 q11)))
                                let q92 := HeckeWeil.Money.scale 0 q33
                                let q93 := q29 + (q31 + q92)
                                let q94 := q88 + q93
                                let q95 := q94 + q42
                                let q96 := HeckeWeil.Money.scale 2000000000 q11 + q69
                                let q97 := q10 + q96
                                let q98 := q6 + q97 + q95
                                have q99 := HeckeWeil.Money.payScale 10000 200000 (q73 + q95) q98 q11 (HeckeWeil.Money.payLeft _ _ _ q95 _ q91)
                                have q100 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q7 200000)
                                have q101 := HeckeWeil.Money.payLeaf 188679766810321959221171952328766837888122879999999999999999999999999999999999999999999999999999998318564112352070195712311736623820901621895790543954308 27222589353675077077069968594541456916480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                have q102 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2722258935367507707706996859454145691648000000000
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q101
                                have q103 := HeckeWeil.Money.payLeft _ _ _ q97 _ (HeckeWeil.Money.payLeft _ _ _ q5 _ q102)
                                let q104 := HeckeWeil.Money.scale 188679766810321959221171952328766837888122879999999999999999999999999999999999999999999999999999998318564112352070195712311736623820901621895790543954308 1 + HeckeWeil.Money.scale 2722258935367507707706996859454145691648000000000
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q5
                                let q105 := q104 + q97
                                let q106 := q105 + q95
                                have q107 := HeckeWeil.Money.payScale 2722258935367507707706996859454145691648000000000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q106 q98 1
                                  (HeckeWeil.Money.payLeft _ _ _ q95 _ q103)
                                have q108 := HeckeWeil.Money.payLeaf 2722258935367507707706996859454145691648000000000 2722258935367507707706996859454145691648000000000
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                have q109 := HeckeWeil.Money.payRight _ _ _
                                  (HeckeWeil.Money.scale 188679766810321959221171952328766837888122879999999999999999999999999999999999999999999999999999998318564112352070195712311736623820901621895790543954308 1) _ q108
                                have q110 := HeckeWeil.Money.payLeft _ _ _ q97 _ (HeckeWeil.Money.payLeft _ _ _ q5 _ q109)
                                have q111 := HeckeWeil.Money.payScale 2722258935367507707706996859454145691648000000000 1 q106
                                  (HeckeWeil.Money.scale 188679766810321959221171952328766837888122879999999999999999999999999999999999999999999999999999998318564112352070195712311736623820901621895790543954308 1 + HeckeWeil.Money.scale 5444517870735015415413993718908291383296000000000
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q5 + q97 + q95)
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q95 _ q110)
                                have q112 := HeckeWeil.Money.payLe _ _ _ _ _ _ q107 q111 (@HeckeWeil.Money.flipEq _ _
                                  (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                have q113 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q90 q99 q100) q112
                                have q114 := HeckeWeil.Money.payRight _ _ _ q36 _ (@HeckeWeil.Money.payRight 2722258935367507707706996859454145691648000000000 q40 _ q38 _
                                  (@HeckeWeil.Money.payRight 2722258935367507707706996859454145691648000000000 _ _ q39 _
                                  (@HeckeWeil.Money.payLeaf 2722258935367507707706996859454145691648000000000 2722258935367507707706996859454145691648000000000 _)))
                                have q115 := HeckeWeil.Money.payRight _ _ _ q105 _ (HeckeWeil.Money.payRight _ _ _ q94 _ q114)
                                have q116 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q95 _ q110) q115 (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                                have q117 := HeckeWeil.Money.payRight _ _ _ q104 _ (@HeckeWeil.Money.payLeft 2722258935367507707706996859454145691648000000000 q10 _ q96 _
                                  (@HeckeWeil.Money.payLeft 2722258935367507707706996859454145691648000000000 _ _ _ _
                                  (@HeckeWeil.Money.payLeaf 2722258935367507707706996859454145691648000000000 2722258935367507707706996859454145691648000000000 _)))
                                let q118 := q38 + (q39 + HeckeWeil.Money.scale 5444517870735015415413993718908291383296000000000 (Real.log (Real.exp
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
                                let q119 := q94 + (q36 + q118)
                                have q120 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 2722258935367507707706996859454145691648000000000 _) (HeckeWeil.Money.payLeft _ _ _ q119 _ q117)
                                  (HeckeWeil.Money.flipEq _ _ Real.log_one)
                                let q121 := HeckeWeil.Money.scale 5444517870735015415413993718908291383296000000000 (Real.log 1) + HeckeWeil.Money.scale 140000000 q9
                                let q122 := q121 + q96
                                have q123 := HeckeWeil.Money.payRight _ _ _
                                  (HeckeWeil.Money.scale 272225893536750770770699685945414569164799999999999999999999999999999999999999999999999999999999997574385620819489607201834588320572564370882559930690000 (Real.log
                                  (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 8000000000 q3)
                                have q124 := HeckeWeil.Money.payRight _ _ _
                                  (HeckeWeil.Money.scale 188679766810321959221171952328766837888122879999999999999999999999999999999999999999999999999999998318564112352070195712311736623820901621895790543954308 1 + HeckeWeil.Money.scale 2722258935367507707706996859454145691648000000000
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q123
                                have q125 := HeckeWeil.Money.payLeft _ _ _ q119 _ (HeckeWeil.Money.payLeft _ _ _ q122 _ q124)
                                have q126 := HeckeWeil.Money.payRight _ _ _ q94 _ (@HeckeWeil.Money.payLeft 8000000000 q36 _ q118 q34 (@HeckeWeil.Money.payLeft 8000000000 q35 _ _ q34 (@HeckeWeil.Money.payLeaf 8000000000 8000000000 q34)))
                                let q127 := HeckeWeil.Money.scale 0 q3
                                let q128 := HeckeWeil.Money.scale 272225893536750770770699685945414569164799999999999999999999999999999999999999999999999999999999997574385620819489607201834588320572564370882559930690000 (Real.log
                                  (HeckeWeil.Money.NormLemma.qp 1 0)) + q127
                                let q129 := HeckeWeil.Money.scale 188679766810321959221171952328766837888122879999999999999999999999999999999999999999999999999999998318564112352070195712311736623820901621895790543954308 1 + HeckeWeil.Money.scale 2722258935367507707706996859454145691648000000000
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q128 + q122
                                have q130 := HeckeWeil.Money.NormLemma.ticomm q2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                have q131 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                have q132 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q130 q131)
                                have q133 := HeckeWeil.Money.payLe _ _ _ _ _ _ q125 (HeckeWeil.Money.payRight _ _ _ q129 _ q126) q132
                                have q134 := HeckeWeil.Money.stepLL _ _ _ q116 (HeckeWeil.Money.stepLL _ _ _ q120 q133)
                                have q135 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q63 q87) (HeckeWeil.Money.stepLL _ _ _ q113 q134)
                                let q136 := HeckeWeil.Money.scale 16000000000 q34
                                let q137 := q136 + HeckeWeil.Money.scale 2722258935367507707706996859454145691648000000000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                let q138 := q137 + q118
                                have q139 := HeckeWeil.Money.payLeft _ _ _ q138 _ (@HeckeWeil.Money.payRight 10000 _ q93 q88 q28 (@HeckeWeil.Money.payLeft 10000 _ q29 _ q28 (@HeckeWeil.Money.payLeaf 0 10000 q28)))
                                let q140 := HeckeWeil.Money.scale 0 q28
                                have q141 := HeckeWeil.Money.payLeft _ _ _ (q140 + (q31 + q92)) _ (@HeckeWeil.Money.payRight 10000 q82 _ q22 q24 (HeckeWeil.Money.payLeaf 0 10000 q24))
                                have q142 := HeckeWeil.Money.payRight _ _ _ q129 _ (HeckeWeil.Money.payLeft _ _ _ q138 _ q141)
                                have q143 := HeckeWeil.Money.payRight _ _ _ q25 _ (@HeckeWeil.Money.payRight 10000 _ _ q140 q30 (@HeckeWeil.Money.payLeft 10000 q31 _ q92 q30 (@HeckeWeil.Money.payLeaf 10000 10000 q30)))
                                have q144 := HeckeWeil.Money.payRight _ _ _ q129 _ (HeckeWeil.Money.payLeft _ _ _ q138 _ q143)
                                have q145 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q12) (HeckeWeil.Money.DB.evenNN q8 2000)
                                have q146 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ 1 (HeckeWeil.Money.NormLemma.rr q26) (HeckeWeil.Money.NormLemma.qp_nat 0)
                                have q147 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.nadd (Param.cap u) 1) q146
                                have q148 := HeckeWeil.Money.Translate.rdiv 1 (P u ^ (7 * A) :)
                                have q149 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q7) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                have q150 := HeckeWeil.Money.NormLemma.tr _ _ _ q149 (HeckeWeil.Money.NormLemma.rpnat q7 99)
                                have q151 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q7 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 100) q150
                                have q152 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 6) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                                have q153 := HeckeWeil.Money.NormLemma.qp_mul 6 0 1999 0 13999 0 rfl
                                have q154 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 7 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 7 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q152 q153)
                                have q155 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q151 q154
                                have q156 := HeckeWeil.Money.NormLemma.tr _ _ _ q155 (HeckeWeil.Money.NormLemma.rpnat q8 13999)
                                have q157 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Param.X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 7) * A)) :) _ (HeckeWeil.Money.Translate.rpowN (P u) (7 * A)) q156
                                have q158 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q157)
                                have q159 := HeckeWeil.Money.NormLemma.tr _ _ _ q158 (HeckeWeil.Money.NormLemma.ti1' q23)
                                have q160 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q147 (HeckeWeil.Money.NormLemma.tr _ _ _ q148 q159)
                                have q161 := HeckeWeil.Money.NormLemma.tr _ _ _ q160 (HeckeWeil.Money.NormLemma.ticomm q27 q23)
                                have q162 := HeckeWeil.Money.Translate.rdiv 1 (P u ^ (2 * A) :)
                                have q163 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                                have q164 := HeckeWeil.Money.NormLemma.qp_mul 1 0 1999 0 3999 0 rfl
                                have q165 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 2 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 2 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q163 q164)
                                have q166 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q151 q165
                                have q167 := HeckeWeil.Money.NormLemma.tr _ _ _ q166 (HeckeWeil.Money.NormLemma.rpnat q8 3999)
                                have q168 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Param.X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 2) * A)) :) _ (HeckeWeil.Money.Translate.rpowN (P u) (2 * A)) q167
                                have q169 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q168)
                                have q170 := HeckeWeil.Money.NormLemma.tr _ _ _ q169 (HeckeWeil.Money.NormLemma.ti1' (q12⁻¹))
                                have q171 := HeckeWeil.Money.Translate.r_le _ _ _ _ q161 (HeckeWeil.Money.NormLemma.tr _ _ _ q162 q170)
                                let q175 := HeckeWeil.Money.scale 20000 q30 + q92
                                let q176 := q25 + (q140 + q175)
                                have q177 := HeckeWeil.Money.payLeaf 0 2722258935367507707706996859454145691648000000000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                have q178 := HeckeWeil.Money.payLeft _ _ _ (q38 + (HeckeWeil.Money.scale 0 (Real.log q2) + HeckeWeil.Money.scale 5444517870735015415413993718908291383296000000000 (Real.log (Real.exp
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))) _ (HeckeWeil.Money.payRight _ _ _ q136 _ q177)
                                have q179 := HeckeWeil.Money.payRight _ _ _ q129 _ (HeckeWeil.Money.payRight _ _ _ q176 _ q178)
                                have q180 := HeckeWeil.Money.payLeaf 0 2722258935367507707706996859454145691648000000000 (Real.log q2)
                                have q181 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5444517870735015415413993718908291383296000000000 (Real.log (Real.exp
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q180
                                have q182 := HeckeWeil.Money.payRight _ _ _ q137 _ (HeckeWeil.Money.payRight _ _ _ q38 _ q181)
                                have q183 := HeckeWeil.Money.payRight _ _ _ q129 _ (HeckeWeil.Money.payRight _ _ _ q176 _ q182)
                                let q184 := q136 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                have q185 := HeckeWeil.Money.payLeaf 2722258935367507707706996859454145691648000000000 2722258935367507707706996859454145691648000000000 q37
                                have q186 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log q2) + HeckeWeil.Money.scale 5444517870735015415413993718908291383296000000000 (Real.log (Real.exp
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q185
                                have q187 := HeckeWeil.Money.payRight _ _ _ q176 _ (HeckeWeil.Money.payRight _ _ _ q184 _ q186)
                                have q196 := fun (q188 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q189 : HeckeWeil.Money.scale 10000 (Real.log
                                  (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q191 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                  (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q188 :);
                                  have q192 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                                  (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q189 :); have q195 := (fun (q190 : Real.log
                                  (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q193 := (HeckeWeil.Money.stepTL _ _ _ q192 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                  (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q190) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q191 q193) :) :); (HeckeWeil.Money.refuteLe _ _ q195 :)
                                have q197 := HeckeWeil.Money.protectCut _ q196 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                have q198 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                have q199 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                                  (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                  (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                have q200 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q199
                                have q201 := HeckeWeil.Money.NormLemma.tr _ _ _ q200 (@HeckeWeil.Money.NormLemma.ti1' _)
                                have q202 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q201
                                have q203 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q202) (HeckeWeil.Money.NormLemma.rr q2)
                                have q204 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) (HeckeWeil.Money.Translate.yes _ _ q203 (t_big u))
                                have q205 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q197 q204)
                                have q206 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q179 q183) (HeckeWeil.Money.payRight _ _ _ q129 _ q187) (HeckeWeil.Money.flipEq _ _ q205)
                                have q207 := HeckeWeil.Money.payLeaf 2722258935367507707706996859454145691648000000000 188679766810321959221171952328766837888122879999999999999999999999999999999999999999999999999999998318561390093134828204604029626961447476204142543954308 1
                                have q208 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2722258935367507707706996859454145691648000000000
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q207
                                have q209 := HeckeWeil.Money.payLeft _ _ _ q122 _ (HeckeWeil.Money.payLeft _ _ _ q128 _ q208)
                                let q210 := HeckeWeil.Money.scale 5444517870735015415413993718908291383296000000000 q37
                                let q211 := q176 + (q184 + (q210 + (HeckeWeil.Money.scale 0 (Real.log q2) + HeckeWeil.Money.scale 5444517870735015415413993718908291383296000000000 (Real.log (Real.exp
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))))
                                let q212 := HeckeWeil.Money.scale 2722258935367507707706996859454145691648000000000 1 + HeckeWeil.Money.scale 2722258935367507707706996859454145691648000000000
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q128 + q122 + q211
                                have q213 := HeckeWeil.Money.payScale 27222589353675077077069968594541456916479999999999999999999999999999999999999999999999999999999999757403172715789183119983267872884352543096831993068 6931 q212
                                  (q129 + q211) 1 (HeckeWeil.Money.payLeft _ _ _ q211 _ q209)
                                have q214 := HeckeWeil.Money.payLeaf 272225893536750770770699685945414569164799999999999999999999999999999999999999999999999999999999997574385620819489607201834588320572564370882559930690000 272225893536750770770699685945414569164799999999999999999999999999999999999999999999999999999999997574031727157891831199832678728843525430968319930680000
                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                have q215 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2722258935367507707706996859454145691648000000000 1 + HeckeWeil.Money.scale 2722258935367507707706996859454145691648000000000
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q127 _ q214)
                                have q216 := HeckeWeil.Money.payLeft _ _ _ q211 _ (HeckeWeil.Money.payLeft _ _ _ q122 _ q215)
                                let q217 := HeckeWeil.Money.scale 2722258935367507707706996859454145691648000000000 1 + HeckeWeil.Money.scale 2722258935367507707706996859454145691648000000000
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 544451787073501541541399371890829138329599999999999999999999999999999999999999999999999999999999995148417347977381438401667267049416089801850879861370000
                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q127) + q122 + q211
                                have q218 := HeckeWeil.Money.payScale 27222589353675077077069968594541456916479999999999999999999999999999999999999999999999999999999999757403172715789183119983267872884352543096831993068 10000 q212 q217
                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q216
                                have q219 := HeckeWeil.Money.payLt _ _ _ _ _ _ q213 q218 HeckeWeil.Money.LogConst.lower
                                have q220 := HeckeWeil.Money.payLeaf 272225893536750770770699685945414569164799999999999999999999999999999999999999999999999999999999997574031727157891831199832678728843525430968319930680000 272225893536750770770699685945414569164799999999999999999999999999999999999999999999999999999999997574385620819489607201834588320572564370882559930690000
                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                have q221 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2722258935367507707706996859454145691648000000000 1 + HeckeWeil.Money.scale 2722258935367507707706996859454145691648000000000
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q127 _ q220)
                                have q222 := HeckeWeil.Money.payLeft _ _ _ q211 _ (HeckeWeil.Money.payLeft _ _ _ q122 _ q221)
                                let q223 := HeckeWeil.Money.scale 272225893536750770770699685945414569164799999999999999999999999999999999999999999999999999999999997574031727157891831199832678728843525430968319930680000 (Real.log
                                  (HeckeWeil.Money.NormLemma.qp 1 0)) + q127
                                let q224 := HeckeWeil.Money.scale 2722258935367507707706996859454145691648000000000 1 + HeckeWeil.Money.scale 2722258935367507707706996859454145691648000000000
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q223 + q122 + q211
                                have q225 := HeckeWeil.Money.payScale 27222589353675077077069968594541456916479999999999999999999999999999999999999999999999999999999999757438562081948960720183458832057256437088255993069 10000 q224 q217
                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q222
                                have q226 := HeckeWeil.Money.payLeaf 2722258935367507707706996859454145691648000000000 188706989399675634298249022297361379345039359999999999999999999999999999999999999999999999999999998318564112352070195712311736623820901621895790543954308 1
                                have q227 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2722258935367507707706996859454145691648000000000
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q226
                                have q228 := HeckeWeil.Money.payLeft _ _ _ q122 _ (HeckeWeil.Money.payLeft _ _ _ q223 _ q227)
                                let q229 := HeckeWeil.Money.scale 188706989399675634298249022297361379345039359999999999999999999999999999999999999999999999999999998318566834611005563220019443620680355767587438543954308 1 + HeckeWeil.Money.scale 2722258935367507707706996859454145691648000000000
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q223
                                let q230 := q229 + q122
                                have q231 := HeckeWeil.Money.payScale 27222589353675077077069968594541456916479999999999999999999999999999999999999999999999999999999999757438562081948960720183458832057256437088255993069 6932 q224
                                  (q230 + q211) 1 (HeckeWeil.Money.payLeft _ _ _ q211 _ q228)
                                have q232 := HeckeWeil.Money.payLt _ _ _ _ _ _ q225 q231 HeckeWeil.Money.LogConst.upper
                                have q233 := HeckeWeil.Money.payLeaf 2722258935367507707706996859454145691648000000000 2722258935367507707706996859454145691648000000000 (Real.log (Real.exp
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                have q234 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log q2)) _ q233
                                have q235 := HeckeWeil.Money.payRight _ _ _ q184 _ (HeckeWeil.Money.payRight _ _ _ q210 _ q234)
                                have q236 := HeckeWeil.Money.payRight _ _ _ q230 _ (HeckeWeil.Money.payRight _ _ _ q176 _ q235)
                                have q237 := HeckeWeil.Money.payRight _ _ _ q176 _ (@HeckeWeil.Money.payRight 2722258935367507707706996859454145691648000000000 _ _ q184 _
                                  (@HeckeWeil.Money.payRight 2722258935367507707706996859454145691648000000000 _ q40 q210 _ (@HeckeWeil.Money.payLeft 2722258935367507707706996859454145691648000000000 _ q39 _ _ q180)))
                                have q238 := HeckeWeil.Money.payLe _ _ _ _ _ _ q236 (HeckeWeil.Money.payRight _ _ _ q230 _ q237) (@HeckeWeil.Money.DB.logPosLe _ q2 (@Real.exp_pos _) (HeckeWeil.Money.Translate.yes _ _ q203 (t_big u)))
                                have q239 := HeckeWeil.Money.stepTT _ _ _ q219 (HeckeWeil.Money.stepTL _ _ _ q232 q238)
                                have q241 := HeckeWeil.Money.payLeaf 8000000000 8000000000 q34
                                have q242 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q241
                                have q243 := HeckeWeil.Money.payLeft _ _ _ (q210 + q40) _ q242
                                have q244 := HeckeWeil.Money.payRight _ _ _ q230 _ (HeckeWeil.Money.payRight _ _ _ q176 _ q243)
                                have q245 := HeckeWeil.Money.payRight _ _ _ q229 _ (@HeckeWeil.Money.payRight 8000000000 q96 _ q121 q11 (@HeckeWeil.Money.payLeft 8000000000 _ _ q69 q11 (@HeckeWeil.Money.payLeaf 2000000000 8000000000 q11)))
                                let q246 := q35 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                let q247 := q246 + (q210 + q40)
                                let q248 := q176 + q247
                                have q249 := HeckeWeil.Money.DB.rpPos _ q2 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                have q250 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q2)
                                have q251 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q250
                                have q252 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q251
                                have q253 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q7) q252
                                have q254 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.Translate.yes _ _ q253 (r_eq u))
                                have q255 := HeckeWeil.Money.payLe _ _ _ _ _ _ q244 (HeckeWeil.Money.payLeft _ _ _ q248 _ q245) (HeckeWeil.Money.DB.logPosLe _ _ q249 q254)
                                have q256 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10000000000 q11) _ (@HeckeWeil.Money.payRight 10000 q16 _ q14 q15 (@HeckeWeil.Money.payLeaf 10000 10000 q15))
                                have q257 := HeckeWeil.Money.payRight _ _ _ q229 _ (HeckeWeil.Money.payRight _ _ _ q121 _ q256)
                                have q258 := HeckeWeil.Money.payLeft _ _ _ q247 _ (@HeckeWeil.Money.payRight 10000 _ _ q25 q28 (@HeckeWeil.Money.payLeft 10000 q140 q29 q175 q28 (@HeckeWeil.Money.payLeaf 0 10000 q28)))
                                let q259 := q121 + q45
                                let q260 := q229 + q259
                                have q261 := HeckeWeil.Money.DB.evenPos _ 100 (HeckeWeil.Money.stepTL _ _ _ q249 q254)
                                have q262 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q12) (HeckeWeil.Money.DB.evenPos _ 4000 q261)
                                let q264 := HeckeWeil.Money.scale 272225893536750770770699685945414569164799999999999999999999999999999999999999999999999999999999997574380176301618872186419174326853656079499263930680000 (Real.log
                                  (HeckeWeil.Money.NormLemma.qp 1 0)) + q127
                                let q265 := HeckeWeil.Money.scale 188706989399675634298249022297361379345039359999999999999999999999999999999999999999999999999999998318564112352070195712311736623820901621895790543954308 1 + HeckeWeil.Money.scale 2722258935367507707706996859454145691648000000000
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q264 + q259
                                let q266 := q25 + (q29 + q175)
                                have q267 := HeckeWeil.Money.payRight _ _ _ q266 _ (@HeckeWeil.Money.payRight 2722258935367507707706996859454145691648000000000 q41 _ q246 q37
                                  (@HeckeWeil.Money.payLeft 2722258935367507707706996859454145691648000000000 q38 q210 q40 q37 q185))
                                have q268 := HeckeWeil.Money.payLeaf 188706989399675634298249022297361379345039359999999999999999999999999999999999999999999999999999998318564112352070195712311736623820901621895790543954308 2722258935367507707706996859454145691648000000000 1
                                have q269 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2722258935367507707706996859454145691648000000000
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q268
                                have q270 := HeckeWeil.Money.payLeft _ _ _ q259 _ (HeckeWeil.Money.payLeft _ _ _ q264 _ q269)
                                let q271 := q266 + q247
                                have q272 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q265 _ q267) (HeckeWeil.Money.payLeft _ _ _ q271 _ q270)
                                have q273 := HeckeWeil.Money.payLeaf 272225893536750770770699685945414569164799999999999999999999999999999999999999999999999999999999997574031727157891831199832678728843525430968319930680000 348449143727040986586495598010130648530944000000000
                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                have q274 := HeckeWeil.Money.payRight _ _ _
                                  (HeckeWeil.Money.scale 188706989399675634298249022297361379345039359999999999999999999999999999999999999999999999999999998318566834611005563220019443620680355767587438543954308 1 + HeckeWeil.Money.scale 2722258935367507707706996859454145691648000000000
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q127 _ q273)
                                have q275 := HeckeWeil.Money.payLeft _ _ _ q271 _ (HeckeWeil.Money.payLeft _ _ _ q259 _ q274)
                                let q276 := q260 + q271
                                have q277 := HeckeWeil.Money.payScale 2722258935367507707706996859454145691648000000000 128 q276
                                  (HeckeWeil.Money.scale 188706989399675634298249022297361379345039359999999999999999999999999999999999999999999999999999998318566834611005563220019443620680355767587438543954308 1 + HeckeWeil.Money.scale 2722258935367507707706996859454145691648000000000
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q264 + q259 + q271) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q275
                                have q278 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q272 (HeckeWeil.Money.payNeg _ _ _ _ q277)
                                let q279 := q266 + (q246 + q41)
                                have q280 := HeckeWeil.Money.payScale 8000000000 340282366920938463463374607431768211456 (q265 + q279) q276 (q37 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) q278
                                have q281 := HeckeWeil.Money.payRight _ _ _
                                  (HeckeWeil.Money.scale 272225893536750770770699685945414569164799999999999999999999999999999999999999999999999999999999997574380176301618872186419174326853656079499263930680000 (Real.log
                                  (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 8000000000 q3)
                                have q282 := HeckeWeil.Money.payRight _ _ _
                                  (HeckeWeil.Money.scale 188706989399675634298249022297361379345039359999999999999999999999999999999999999999999999999999998318564112352070195712311736623820901621895790543954308 1 + HeckeWeil.Money.scale 2722258935367507707706996859454145691648000000000
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q281
                                have q283 := HeckeWeil.Money.payLeft _ _ _ q279 _ (HeckeWeil.Money.payLeft _ _ _ q259 _ q282)
                                have q284 := HeckeWeil.Money.payLe _ _ _ _ _ _ q280 q283 (@HeckeWeil.Money.Bridge.tangent _ q3 q37 (@HeckeWeil.Money.Bridge.right q3) 128 (HeckeWeil.Money.DB.mulPP _ _ q197 q204))
                                have q285 := HeckeWeil.Money.payLeaf 2722258935367507707706996859454145691648000000000 2722258935367507707706996859454145691648000000000 (Real.log 1)
                                have q286 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 140000000 q9) _ q285
                                let q287 := HeckeWeil.Money.scale 188706989399675634298249022297361379345039359999999999999999999999999999999999999999999999999999998318564112352070195712311736623820901621895790543954308 1 + HeckeWeil.Money.scale 2722258935367507707706996859454145691648000000000
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 272225893536750770770699685945414569164799999999999999999999999999999999999999999999999999999999997574380176301618872186419174326853656079499263930680000
                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q4)
                                have q288 := HeckeWeil.Money.payRight _ _ _ q287 _ (HeckeWeil.Money.payLeft _ _ _ q45 _ q286)
                                have q289 := HeckeWeil.Money.payLeaf 272225893536750770770699685945414569164799999999999999999999999999999999999999999999999999999999997574380176301618872186419174326853656079499263930680000 5444517870735015415413993718908291383296000000000
                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                have q290 := HeckeWeil.Money.payRight _ _ _
                                  (HeckeWeil.Money.scale 188706989399675634298249022297361379345039359999999999999999999999999999999999999999999999999999998318564112352070195712311736623820901621895790543954308 1 + HeckeWeil.Money.scale 2722258935367507707706996859454145691648000000000
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q4 _ q289)
                                have q291 := HeckeWeil.Money.payLeft _ _ _ q279 _ (HeckeWeil.Money.payLeft _ _ _ q46 _ q290)
                                let q292 := HeckeWeil.Money.scale 188706989399675634298249022297361379345039359999999999999999999999999999999999999999999999999999998318564112352070195712311736623820901621895790543954308 1 + HeckeWeil.Money.scale 2722258935367507707706996859454145691648000000000
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 272225893536750770770699685945414569164799999999999999999999999999999999999999999999999999999999997574385620819489607201834588320572564370882559930680000
                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q4) + q46
                                have q293 := HeckeWeil.Money.payScale 2722258935367507707706996859454145691648000000000 2 (q287 + q46 + q279) (q292 + q279) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q291
                                have q294 := HeckeWeil.Money.payRight _ _ _ q292 _ (@HeckeWeil.Money.payRight 2722258935367507707706996859454145691648000000000 _ q42 q266 _
                                  (@HeckeWeil.Money.payLeft 2722258935367507707706996859454145691648000000000 q246 q36 q41 _ (@HeckeWeil.Money.payRight 2722258935367507707706996859454145691648000000000 _ _ q35 _ q177)))
                                have q295 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                let q310 := HeckeWeil.Money.scale 14179200000 q3
                                let q311 := HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q310
                                let q312 := HeckeWeil.Money.scale 6931 1 + q311
                                let q313 := HeckeWeil.Money.scale 248136000 q9
                                let q314 := HeckeWeil.Money.scale 17724 q13
                                have q315 := HeckeWeil.Money.payLeft _ _ _ q314 _ (HeckeWeil.Money.payLeaf 0 17724000000 q11)
                                have q316 := HeckeWeil.Money.payRight _ _ _ q312 _ (HeckeWeil.Money.payRight _ _ _ q313 _ q315)
                                let q317 := HeckeWeil.Money.scale 17724 q21
                                let q318 := q317 + HeckeWeil.Money.scale 17724 q24
                                let q319 := HeckeWeil.Money.scale 17724 q15 + q318
                                let q320 := HeckeWeil.Money.scale 17724 q28
                                let q321 := HeckeWeil.Money.scale 17724 q30
                                let q322 := q320 + q321
                                let q323 := HeckeWeil.Money.scale 14179200000 q34
                                let q324 := q322 + (HeckeWeil.Money.scale 17724 q33 + q323)
                                let q325 := q319 + q324
                                let q326 := q44 + q314
                                let q327 := q312 + (q313 + q326)
                                let q328 := q313 + (HeckeWeil.Money.scale 17724000000 q11 + q314)
                                have q329 := HeckeWeil.Money.payScale 177240000 100 (q327 + q325) (q312 + q328 + q325) q11 (HeckeWeil.Money.payLeft _ _ _ q325 _ q316)
                                have q330 := HeckeWeil.Money.payLeft _ _ _ q325 _ (@HeckeWeil.Money.payRight 177240000 _ _ q312 q9 (@HeckeWeil.Money.payLeft 177240000 q313 _ q326 q9 (@HeckeWeil.Money.payLeaf 248136000 177240000 q9)))
                                have q332 := HeckeWeil.Money.payRight _ _ _ q44 _ (HeckeWeil.Money.payLeaf 0 17724 q13)
                                have q333 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 425376000 q9) _ q332
                                have q334 := HeckeWeil.Money.payLeft _ _ _ q325 _ (HeckeWeil.Money.payRight _ _ _ q312 _ q333)
                                let q335 := q44 + q56
                                have q336 := HeckeWeil.Money.payLeft _ _ _ q335 _ (HeckeWeil.Money.payLeaf 425376000 70896000 q9)
                                have q337 := HeckeWeil.Money.payLeft _ _ _ q325 _ (HeckeWeil.Money.payRight _ _ _ q312 _ q336)
                                have q338 := HeckeWeil.Money.payScale 17724 4000 (q312 + (HeckeWeil.Money.scale 425376000 q9 + q335) + q325) (q312 + (HeckeWeil.Money.scale 496272000 q9 + q335) + q325) q9 q337
                                have q340 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 496272000 q9) _ q332
                                have q341 := HeckeWeil.Money.payLeft _ _ _ q325 _ (HeckeWeil.Money.payRight _ _ _ q312 _ q340)
                                let q342 := q312 + (HeckeWeil.Money.scale 496272000 q9 + q326)
                                have q343 := HeckeWeil.Money.payRight _ _ _ q342 _ (@HeckeWeil.Money.payLeft 17724 q319 _ q324 q15 (@HeckeWeil.Money.payLeft 17724 _ _ q318 q15 (@HeckeWeil.Money.payLeaf 17724 17724 q15)))
                                let q346 := HeckeWeil.Money.scale 35448 q15
                                let q347 := q346 + q318
                                let q348 := q347 + q324
                                have q349 := HeckeWeil.Money.payLeft _ _ _ q348 _ (@HeckeWeil.Money.payRight 248136000 _ _ q312 q9 (@HeckeWeil.Money.payLeft 248136000 q313 _ q326 q9 (@HeckeWeil.Money.payLeaf 248136000 248136000 q9)))
                                have q350 := HeckeWeil.Money.payScale 17724 14000 (q327 + q348) (q342 + q348) q9 q349
                                have q351 := HeckeWeil.Money.payLeft _ _ _ q324 _ (@HeckeWeil.Money.payRight 17724 q318 _ q346 q21 (@HeckeWeil.Money.payLeft 17724 q317 _ _ q21 (@HeckeWeil.Money.payLeaf 17724 17724 q21)))
                                have q353 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 35448 q21) _ (HeckeWeil.Money.payLeaf 0 17724 q24)
                                have q354 := HeckeWeil.Money.payLeft _ _ _ q324 _ (HeckeWeil.Money.payRight _ _ _ q346 _ q353)
                                have q355 := HeckeWeil.Money.payLeft _ _ _ q324 _ (@HeckeWeil.Money.payRight 17724 _ _ q346 q21 (@HeckeWeil.Money.payLeft 17724 q317 _ q82 q21 (@HeckeWeil.Money.payLeaf 17724 17724 q21)))
                                have q356 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q327 _ q355)
                                let q358 := q346 + (q317 + q82)
                                have q359 := HeckeWeil.Money.payRight _ _ _ q358 _ (@HeckeWeil.Money.payRight 17724 _ _ q322 q33 (@HeckeWeil.Money.payLeft 17724 q92 _ q323 q33 (@HeckeWeil.Money.payLeaf 0 17724 q33)))
                                have q360 := HeckeWeil.Money.payRight _ _ _ q312 _ (@HeckeWeil.Money.payRight 3544800000 q326 _ q313 q11 (@HeckeWeil.Money.payLeft 3544800000 q44 _ q314 q11 (@HeckeWeil.Money.payLeaf 0 3544800000 q11)))
                                let q361 := q92 + q323
                                let q362 := q322 + q361
                                let q363 := q358 + q362
                                let q364 := q313 + (HeckeWeil.Money.scale 3544800000 q11 + q314)
                                have q365 := HeckeWeil.Money.payScale 17724 200000 (q327 + q363) (q312 + q364 + q363) q11 (HeckeWeil.Money.payLeft _ _ _ q363 _ q360)
                                have q367 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 14179200000 q3)
                                have q368 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ q367
                                have q369 := HeckeWeil.Money.payLeft _ _ _ q363 _ (HeckeWeil.Money.payLeft _ _ _ q364 _ q368)
                                have q370 := HeckeWeil.Money.payRight _ _ _ q358 _ (@HeckeWeil.Money.payRight 14179200000 q361 _ q322 q34 (@HeckeWeil.Money.payRight 14179200000 q323 _ q92 q34
                                  (@HeckeWeil.Money.payLeaf 14179200000 14179200000 q34)))
                                let q371 := HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q127
                                let q372 := HeckeWeil.Money.scale 6931 1 + q371 + q364
                                have q375 := HeckeWeil.Money.payLeft _ _ _ q321 _ (HeckeWeil.Money.payLeaf 0 17724 q28)
                                let q376 := q92 + HeckeWeil.Money.scale 28358400000 q34
                                have q377 := HeckeWeil.Money.payRight _ _ _ q358 _ (HeckeWeil.Money.payLeft _ _ _ q376 _ q375)
                                have q378 := HeckeWeil.Money.payLeft _ _ _ (q140 + q321 + q376) _ (@HeckeWeil.Money.payRight 17724 _ q318 q346 q24 (@HeckeWeil.Money.payRight 17724 q82 _ q317 q24 (HeckeWeil.Money.payLeaf 0 17724 q24)))
                                have q379 := HeckeWeil.Money.payRight _ _ _ q347 _ (@HeckeWeil.Money.payLeft 17724 _ _ q376 q30 (@HeckeWeil.Money.payRight 17724 q321 _ q140 q30 (@HeckeWeil.Money.payLeaf 17724 17724 q30)))
                                have q380 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q372 _ q378) (HeckeWeil.Money.payRight _ _ _ q372 _ q379)
                                let q382 := HeckeWeil.Money.scale 35448 q30
                                let q383 := q140 + q382
                                let q384 := q347 + (q383 + q376)
                                have q385 := HeckeWeil.Money.payLeft _ _ _ q371 _ (HeckeWeil.Money.payLeaf 0 6931 1)
                                have q386 := HeckeWeil.Money.payLeft _ _ _ q384 _ (HeckeWeil.Money.payLeft _ _ _ q364 _ q385)
                                let q387 := HeckeWeil.Money.scale 0 1 + q371 + q364 + q384
                                have q388 := HeckeWeil.Money.payScale 1 6931 q387 (q372 + q384) 1 q386
                                have q389 := HeckeWeil.Money.payLeaf 27724 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                have q390 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q127 _ q389)
                                have q391 := HeckeWeil.Money.payLeft _ _ _ q384 _ (HeckeWeil.Money.payLeft _ _ _ q364 _ q390)
                                let q392 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q127)
                                let q393 := q392 + q364
                                have q394 := HeckeWeil.Money.payScale 1 10000 q387 (q393 + q384) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q391
                                have q395 := HeckeWeil.Money.payRight _ _ _ q383 _ (@HeckeWeil.Money.payRight 14179200000 q323 _ q92 q34 (@HeckeWeil.Money.payLeaf 14179200000 14179200000 q34))
                                have q396 := HeckeWeil.Money.payRight _ _ _ q393 _ (HeckeWeil.Money.payRight _ _ _ q347 _ q395)
                                have q397 := HeckeWeil.Money.payRight _ _ _ q392 _ (@HeckeWeil.Money.payRight 14179200000 _ _ q313 q11 (@HeckeWeil.Money.payLeft 14179200000 _ _ q314 q11
                                  (@HeckeWeil.Money.payLeaf 3544800000 14179200000 q11)))
                                have q398 := HeckeWeil.Money.payLeft _ _ _ (q347 + (q383 + q361)) _ q397
                                let q400 := q392 + q328
                                have q401 := HeckeWeil.Money.payLeft _ _ _ (q383 + q361) _ (@HeckeWeil.Money.payLeft 17724 _ q346 q318 q15 (@HeckeWeil.Money.payLeaf 17724 17724 q15))
                                have q402 := HeckeWeil.Money.payRight _ _ _ q400 _ (@HeckeWeil.Money.payRight 17724 _ _ q319 q28 (@HeckeWeil.Money.payLeft 17724 q383 _ q361 q28 (@HeckeWeil.Money.payLeft 17724 q140 q320 q382 q28
                                  (HeckeWeil.Money.payLeaf 0 17724 q28))))
                                have q404 := HeckeWeil.Money.payLeft _ _ _ (q319 + (q320 + q382 + q361)) _ (@HeckeWeil.Money.payLeft 14179200000 q392 _ q328 q3 (@HeckeWeil.Money.payRight 14179200000 _ _ _ q3
                                  (@HeckeWeil.Money.payRight 14179200000 q127 q310 _ q3 (HeckeWeil.Money.payLeaf 0 14179200000 q3))))
                                have q406 := HeckeWeil.Money.payRight _ _ _ q319 _ (@HeckeWeil.Money.payLeft 17724 q322 _ q361 q30 (@HeckeWeil.Money.payRight 17724 q321 q382 q320 q30 (@HeckeWeil.Money.payLeaf 17724 17724 q30)))
                                let q407 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q310) + q328
                                have q408 := HeckeWeil.Money.payLeaf 37724 17724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                have q409 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q310 _ q408)
                                let q410 := q319 + q362
                                have q411 := HeckeWeil.Money.payLeft _ _ _ q410 _ (HeckeWeil.Money.payLeft _ _ _ q328 _ q409)
                                let q412 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 55448 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q310) + q328
                                have q413 := HeckeWeil.Money.payScale 17724 1 (q407 + q410) (q412 + q410) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q411
                                have q414 := HeckeWeil.Money.payRight _ _ _ q319 _ (@HeckeWeil.Money.payRight 17724 q361 _ q322 q33 (@HeckeWeil.Money.payLeft 17724 q92 _ q323 q33 (@HeckeWeil.Money.payLeaf 0 17724 q33)))
                                have q415 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q413 (HeckeWeil.Money.payRight _ _ _ q412 _ q414)
                                have q417 := HeckeWeil.Money.payLeaf 27724 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                have q418 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q310 _ q417)
                                have q419 := HeckeWeil.Money.payLeft _ _ _ q325 _ (HeckeWeil.Money.payLeft _ _ _ q328 _ q418)
                                have q420 := HeckeWeil.Money.payScale 6931 4 (HeckeWeil.Money.scale 0 1 + q311 + q328 + q325) (q412 + q325) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q419
                                have q426 := fun (q296 : q9 = HeckeWeil.Money.scale 100 q11) (q297 : q13 = HeckeWeil.Money.scale 4000 q9) (q298 : q15 = -q13) (q299 : q21 = HeckeWeil.Money.scale 14000 q9) (q300 : q24 = -q21)
                                  (q301 : q33 = HeckeWeil.Money.scale 200000 q11) (q302 : q34 = q3) (q303 : q28 = q24 + q30) (q304 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                  (q305 : q34 ≤ q11) (q306 : q15 < q28) (q307 : 0 < q3) (q308 : q30 ≤ HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q33) => have q331 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q329 q330
                                  (HeckeWeil.Money.flipEq _ _ q296) :); have q339 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q334 q338 (HeckeWeil.Money.weakenEq _ _ q297) :); have q344 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                  (HeckeWeil.Money.payNeg _ _ _ _ q341) q343 (@HeckeWeil.Money.flipEq q15 _ q298) :); have q345 := (HeckeWeil.Money.stepLL _ _ _ q331 (HeckeWeil.Money.stepLL _ _ _ q339 q344) :);
                                  have q352 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q350 (HeckeWeil.Money.payRight _ _ _ q327 _ q351) (@HeckeWeil.Money.flipEq q21 _ q299) :); have q357 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                  (HeckeWeil.Money.payRight _ _ _ q327 _ q354) q356 (@HeckeWeil.Money.weakenEq q24 _ q300) :); have q366 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q327 _ q359) q365
                                  (HeckeWeil.Money.weakenEq _ _ q301) :); have q373 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q369 (HeckeWeil.Money.payRight _ _ _ q372 _ q370) (HeckeWeil.Money.flipEq _ _ q302) :);
                                  have q374 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q352 q357) (HeckeWeil.Money.stepLL _ _ _ q366 q373) :); have q381 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                  (HeckeWeil.Money.payRight _ _ _ q372 _ q377) q380 (@HeckeWeil.Money.weakenEq q28 _ q303) :); have q399 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q388 q394 q304)
                                  (HeckeWeil.Money.payLe _ _ _ _ _ _ q396 q398 q305) :); have q403 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q400 _ q401) q402 q306 :);
                                  have q405 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 14179200000 _) q404 q307 :); have q416 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                  (HeckeWeil.Money.payRight _ _ _ q407 _ q406) q415 q308 :); have q425 := (fun (q309 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
                                  have q421 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q420 (@HeckeWeil.Money.payLeft 6931 _ _ q325 _ (@HeckeWeil.Money.payLeft 6931 _ q312 q328 _ (@HeckeWeil.Money.payLeft 6931 _ _ q311 _
                                  (HeckeWeil.Money.payLeaf 0 6931 1)))) q309 :); have q422 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q403 q405) (HeckeWeil.Money.stepLT _ _ _ q416 q421) :);
                                  have q423 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q381 q399) q422 :); have q424 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q345 q374) q423 :);
                                  (HeckeWeil.Money.crash _ q424 :) :); (HeckeWeil.Money.refuteLt _ _ q425 :)
                                have q427 := HeckeWeil.Money.Bridge.dyadic _ _ _ (HeckeWeil.Money.Bridge.right q32) 1
                                have q428 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q26)
                                have q429 := HeckeWeil.Money.DB.addNP _ _ q428 HeckeWeil.Money.DB.onePos
                                let q434 := HeckeWeil.Money.scale 2 q32
                                have q435 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 1) _ (HeckeWeil.Money.payLeaf 2 1 q26)
                                have q436 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q27 + q434) _ q435
                                have q437 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3 q26) _ (HeckeWeil.Money.payLeaf 1 1 1)
                                have q438 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q27 + q434) _ q437
                                have q440 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 1) _ (HeckeWeil.Money.payLeaf 1 2 q26)
                                have q441 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q27 + q434) _ q440
                                have q442 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q27) _ (HeckeWeil.Money.payLeaf 2 2 q32)
                                have q443 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 1 + HeckeWeil.Money.scale 1 q26) _ q442
                                have q445 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q26) _ (HeckeWeil.Money.payLeaf 1 1 1)
                                have q446 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q27 + HeckeWeil.Money.scale 4 q32) _ q445
                                have q447 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 1) _ (HeckeWeil.Money.payLeaf 1 1 q26)
                                have q448 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q27 + HeckeWeil.Money.scale 4 q32) _ q447
                                let q449 := HeckeWeil.Money.scale 1 1 + HeckeWeil.Money.scale 2 q26
                                have q450 := HeckeWeil.Money.payScale 1 2 (q449 + (HeckeWeil.Money.scale 0 q27 + q434)) (q449 + (HeckeWeil.Money.scale 0 q27 + HeckeWeil.Money.scale 4 q32)) q32 (@HeckeWeil.Money.payRight 2 _ _ _ q32 q442)
                                have q451 := HeckeWeil.Money.payLeft _ _ _ q434 _ (HeckeWeil.Money.payLeaf 0 1 q27)
                                have q456 := fun (q430 : q27 = q27) (q431 : q26 = q32) (q432 : 1 ≤ q26) => have q439 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ q27 (@HeckeWeil.Money.payLeft 1 _ _ q434 q27
                                  (@HeckeWeil.Money.payLeaf 0 1 q27))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q436 q438) (HeckeWeil.Money.weakenEq _ _ q430) :); have q444 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q441 q443
                                  (HeckeWeil.Money.weakenEq _ _ q431) :); have q455 := (fun (q433 : q434 < q27) => have q452 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q450 (HeckeWeil.Money.payRight _ _ _ q449 _ q451) q433 :);
                                  have q453 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q446 q448 q432) q452 :); have q454 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q439 q444) q453 :);
                                  (HeckeWeil.Money.crash _ q454 :) :); (HeckeWeil.Money.refuteLt _ _ q455 :)
                                have q457 := HeckeWeil.Money.Translate.rpowN (Param.X u) (100 * A)
                                have q458 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 99) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                                have q459 := HeckeWeil.Money.NormLemma.qp_mul 99 0 1999 0 199999 0 rfl
                                have q460 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 100 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 100 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q458 q459)
                                have q461 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q7) q460
                                have q462 := HeckeWeil.Money.NormLemma.tr _ _ _ q461 (HeckeWeil.Money.NormLemma.rpnat q7 199999)
                                have q463 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q7 (Nat.cast (OfNat.ofNat (nat_lit 100) * A))) _ q457 q462
                                have q464 := HeckeWeil.Money.Translate.r_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q26) q463
                                have q465 := HeckeWeil.Money.Translate.yes _ _ q464 (cap_real u)
                                have q466 := HeckeWeil.Money.Translate.nWhole _ _ (HeckeWeil.Money.NormLemma.rr q26)
                                have q467 := HeckeWeil.Money.DB.evenPos _ 200000 (HeckeWeil.Money.stepTL _ _ _ q249 q254)
                                have q468 := HeckeWeil.Money.stepTL _ _ _ q467 (HeckeWeil.Money.flipEq _ _ q465)
                                have q469 := HeckeWeil.Money.protectCut _ q456 (HeckeWeil.Money.NormLemma.rr q27) q465 (HeckeWeil.Money.Translate.unitP _ q466 q468)
                                have q470 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q27) _ q434 _ q427 q429 q469
                                have q474 := HeckeWeil.Money.payRight _ _ _ q25 _ (@HeckeWeil.Money.payRight 10000 _ q175 q29 q30 (@HeckeWeil.Money.payLeft 10000 q31 _ q92 q30 (@HeckeWeil.Money.payLeaf 10000 10000 q30)))
                                have q475 := HeckeWeil.Money.payRight _ _ _ q292 _ (HeckeWeil.Money.payLeft _ _ _ q42 _ q474)
                                have q476 := HeckeWeil.Money.payLeaf 272225893536750770770699685945414569164799999999999999999999999999999999999999999999999999999999997574385620819489607201834588320572564370882559930680000 10000 (Real.log
                                  (HeckeWeil.Money.NormLemma.qp 1 0))
                                have q477 := HeckeWeil.Money.payRight _ _ _
                                  (HeckeWeil.Money.scale 188706989399675634298249022297361379345039359999999999999999999999999999999999999999999999999999998318564112352070195712311736623820901621895790543954308 1 + HeckeWeil.Money.scale 2722258935367507707706996859454145691648000000000
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q4 _ q476)
                                let q478 := q25 + q93 + q42
                                have q479 := HeckeWeil.Money.payLeft _ _ _ q478 _ (HeckeWeil.Money.payLeft _ _ _ q46 _ q477)
                                have q480 := HeckeWeil.Money.payScale 10000 1 (q292 + q478) (q47 + q478) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q479
                                have q481 := HeckeWeil.Money.payRight _ _ _ q25 _ (@HeckeWeil.Money.payRight 10000 _ _ q29 q33 (@HeckeWeil.Money.payRight 10000 q92 _ q31 q33 (@HeckeWeil.Money.payLeaf 0 10000 q33)))
                                have q482 := HeckeWeil.Money.payRight _ _ _ q47 _ (HeckeWeil.Money.payLeft _ _ _ q42 _ q481)
                                have q483 := HeckeWeil.Money.payLe _ _ _ _ _ _ q475 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q480 q482) q470
                                have q487 := fun (q1 : (¬Nat.cast (Param.cap u + 1) * (1 / P u ^ (7 * A)) ≤ 1 / P u ^ (2 * A) :)) => have q172 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q171 q1) :);
                                  have q173 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.stepLT _ _ _ q145 q172) :); have q174 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q129 _ q139)
                                  (HeckeWeil.Money.payPlus _ _ _ _ _ _ q142 q144) (HeckeWeil.Money.weakenEq _ _ q173) :); have q240 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q174 q206) q239 :);
                                  have q263 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q248 _ q257) (HeckeWeil.Money.payRight _ _ _ q260 _ q258) (HeckeWeil.Money.DB.logPosLt _ _ q262 q172) :);
                                  have q471 := (HeckeWeil.Money.protectCut _ q426 (HeckeWeil.Money.DB.powLog q7 100) (HeckeWeil.Money.DB.powLog q8 4000) (Real.log_inv q12) (HeckeWeil.Money.DB.powLog q8 14000) (Real.log_inv q20)
                                  (HeckeWeil.Money.DB.powLog q7 200000) (HeckeWeil.Money.DB.rpLog _ _ _ q130 q131) q173 HeckeWeil.Money.LogConst.lower (HeckeWeil.Money.DB.logPosLe _ _ q249 q254) (HeckeWeil.Money.DB.logPosLt _ _ q262 q172)
                                  (HeckeWeil.Money.DB.mulPP _ _ q197 q204) q470 :); have q472 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log
                                  (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q295 2) HeckeWeil.Money.DB.onePos q471 :); have q473 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                  (HeckeWeil.Money.payLeft _ _ _ q279 _ q288) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q293 q294) q472 :); have q484 := (HeckeWeil.Money.stepLL _ _ _ q284 (HeckeWeil.Money.stepLL _ _ _ q473 q483) :);
                                  have q485 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepLT _ _ _ q255 q263) q484 :); have q486 := (HeckeWeil.Money.stepLT _ _ _ q135 (HeckeWeil.Money.stepTT _ _ _ q240 q485) :);
                                  (HeckeWeil.Money.crash _ q486 :)
                                exact Classical.byContradiction q487))

end Arch.Prepared
end OAI.NumberTheory.ShaFiniteness
