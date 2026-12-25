-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Activation.Transit
public import OAI.NumberTheory.ShaAV.SF.Activation.Compile

/- Modified from ShaFiniteness.Activation.Splice; see also credits in ShaFiniteness. -/

/-!
# Comparison by re-expansion

The two operator paths apply to Ω via the primer. We work entirely
on the charged bar and in the forward direction to compare their
starts: use the end of the first path to push to Ω, and use the
translation identity to see that the end of the other path can
substitute. The probe translation moves Ω and its pullbacks little.
Finally strip off the offsets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation.SceneV

open OAI.NumberTheory.RankCircuits EC Jets ParamV Stage OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)
variable (w : WorkshopV d (scale c.q)) (N : ℕ) [NeZero N]

variable (J : ArchKitV d.arena) (s : SwitchV d.arena c.M)
variable (m : FinEmb d.K d.arena.p)

local notation "iris" => Board.Eye.iris (c.day m)
local notation "see" => Board.Eye.see (c.day m)
local notation "R" => c.offset w N

structure Leg (T U : d.script.Bop) : Prop where
  start : c.Operator w T
  path (σ) : CloseV w J c.l s (T σ) (U σ)
  here (σ) : At (d.script.emb m σ) (U σ)

/-- Ends of two paths approximately intertwined. -/
def Splice (T X : d.script.Bop) : Prop :=
  ∃ V U G, c.Translation w m V ∧ c.Leg w J s m T U ∧
    c.Leg w J s m X G ∧ c.Transit w m V U G

variable {c w J s m} {T U X : d.script.Bop}

lemma Leg.turn (p : c.Leg w J s m T U) : (c.day m).Turn U :=
  (c.day m).eligible_turn (fun σ => (p.path σ).finalEligible) p.here

namespace Primer

variable {N} [PriceTheory] {Y Z : c.Flag} (h : c.Primer w J N Y Z)
include h
local notation "Ω" => c.load w N Z

lemma leg (p : c.Leg w J s m T U) :
    dist (warp (see U) (iris (cadd (c.printFlag N T Z) R))) (iris Ω) ≤ c.mist := by
  have bu := c.full.eligible_bijective (fun σ => (p.path σ).finalEligible)
  rw [← p.start.unwarp_load N, ← dist_unwarp (see U), unwarp_warp,
    ← (c.day m).iris_unwarp p.turn.valid bu p.turn.bijective]
  refine le_of_sq_le_sq ((c.day m).dist_sq .. |>.trans ?_) (by (set_option backward.isDefEq.respectTransparency false in
                                                                rename_i qi1 qi2 _ _
                                                                let q2 := Real.log (Nat.cast (Param.r u.base))
                                                                let q3 := HeckeWeil.Money.NormLemma.qp 99 0 * q2
                                                                let q4 := HeckeWeil.Money.scale 1 q3
                                                                let q5 : ℝ := Nat.cast u.base.t
                                                                let q6 := HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5) + HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5))
                                                                let q7 := HeckeWeil.Money.scale 0 q2 + q4 + q6
                                                                have q8 := HeckeWeil.Money.payScale 1 100 q7 (HeckeWeil.Money.scale 100 q2 + q4 + q6) q2 (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ _
                                                                  (@HeckeWeil.Money.payLeaf 0 100 _)))
                                                                have q9 := HeckeWeil.Money.payScale 1 1 q7 (HeckeWeil.Money.scale 0 q2 + HeckeWeil.Money.scale 2 q3 + q6) q3 (@HeckeWeil.Money.payLeft 1 _ _ q6 q3
                                                                  (@HeckeWeil.Money.payRight 1 q4 _ _ q3 (@HeckeWeil.Money.payLeaf 1 1 q3)))
                                                                have q10 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulScale 99 0 q2)
                                                                have q11 := HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.rpLog _ q5 _ (@HeckeWeil.Money.NormLemma.ticomm q5 _) (@HeckeWeil.Money.relax _ _
                                                                  (@HeckeWeil.Money.NormLemma.qp_pos 1 0)))
                                                                have q12 := HeckeWeil.Money.payLeaf 0 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5)
                                                                have q13 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5)) :) _ q12
                                                                have q14 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q2 + HeckeWeil.Money.scale 2 q3) _ q13
                                                                have q15 := HeckeWeil.Money.payLeaf 100 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5) :)
                                                                have q16 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5)) _ q15
                                                                have q17 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q2 + HeckeWeil.Money.scale 2 q3) _ q16
                                                                have q18 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q8 q9 q10) (HeckeWeil.Money.payLe _ _ _ _ _ _ q14 q17 q11)
                                                                have q19 := HeckeWeil.Money.DB.rpPos _ q5 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                have q20 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                                                                have q21 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                                                  (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q5 q5 (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q5)))
                                                                have q22 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q20 q21) (Param.r_eq u.base)
                                                                have q23 := HeckeWeil.Money.DB.logPosLe _ _ q19 (HeckeWeil.Money.flipEq _ _ q22)
                                                                have q24 := HeckeWeil.Money.payLe _ _ _ _ _ _ q17 (@HeckeWeil.Money.payLeft 100 _ _ _ q2 (@HeckeWeil.Money.payLeft 100 _ _ _ q2 (@HeckeWeil.Money.payLeaf 0 100 q2))) q23
                                                                let q26 := q3 ^ HeckeWeil.Money.NormLemma.qp 2 99
                                                                have q30 := fun (q25 : q26 < 0) => have q29 := (fun (q27 : 0 ≤ q3) => have q28 := (HeckeWeil.Money.DB.rpNN _ (HeckeWeil.Money.NormLemma.qp 2 99) q27 :);
                                                                  (HeckeWeil.Money.absurdLe _ _ q28 q25 :) :); (HeckeWeil.Money.refuteLe _ _ q29 :)
                                                                let q32 := q26⁻¹
                                                                have q36 := fun (q31 : q32 < 0) => have q35 := (fun (q33 : 0 ≤ q26) => have q34 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q26) q33 :);
                                                                  (HeckeWeil.Money.absurdLe _ _ q34 q31 :) :); (HeckeWeil.Money.refuteLe _ _ q35 :)
                                                                let q38 := ParamV.P u * scale c.q
                                                                have q43 := fun (q37 : q32 * √q38 < 0) (q39 : 0 ≤ √q38) => have q42 := (fun (q40 : 0 ≤ q32) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.DB.mulNN q32 _ q40 q39) q37 :);
                                                                  (HeckeWeil.Money.refuteLe _ _ q42 :)
                                                                have q44 := HeckeWeil.Money.NormLemma.ticomm (scale c.q) (ParamV.P u)
                                                                have q45 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                have q46 := (by norm_num : (@Eq ℝ (Nat.cast 3 / 10 ^ 2) (Nat.cast 3 * (10 ^ 2)⁻¹) :))
                                                                have q47 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 1)
                                                                have q48 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 1
                                                                have q49 := HeckeWeil.Money.NormLemma.tr _ _ _ q48 (HeckeWeil.Money.NormLemma.qp_pow 9 0 2 99 0 rfl)
                                                                have q50 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 2) (HeckeWeil.Money.NormLemma.tr _ _ _ q47 q49)
                                                                have q51 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q50) (HeckeWeil.Money.NormLemma.qp_inv 99 0)
                                                                have q52 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 2) q51
                                                                have q53 := HeckeWeil.Money.NormLemma.qp_mul 2 0 0 99 2 99 rfl
                                                                have q54 := HeckeWeil.Money.NormLemma.tr _ _ _ q46 (HeckeWeil.Money.NormLemma.tr _ _ _ q52 q53)
                                                                have q55 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 3 2) q54
                                                                have q56 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q3 (@HeckeWeil.Money.NormLemma.co₂ _ q2 q2 _ _ (@HeckeWeil.Money.NormLemma.rr q2)
                                                                  (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q2 _)) q55
                                                                have q57 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.sqrt _ _ q44) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q56)
                                                                have q58 := HeckeWeil.Money.NormLemma.tr _ _ _ q57 (@HeckeWeil.Money.NormLemma.ticomm _ q32)
                                                                have q59 := HeckeWeil.Money.Translate.rdiv (√(scale c.q * ParamV.P u)) (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.03)
                                                                have q60 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ (√(scale c.q * ParamV.P u)) (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (q2 * 100) 0.03))) _ q59 q58
                                                                have q61 := HeckeWeil.Money.Translate.r_le _ (mist c) _ _ (HeckeWeil.Money.NormLemma.rr 0) q60
                                                                have q65 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q2) _ (HeckeWeil.Money.payLeaf 1 1 q3)
                                                                have q66 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5) + HeckeWeil.Money.scale 100 (Real.log
                                                                  (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5)) :) _ q65
                                                                have q67 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 100 q2 + q4 + (HeckeWeil.Money.scale 0 (Real.log
                                                                  (HeckeWeil.Money.NormLemma.qp 1 0) * q5) + HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5))) :)
                                                                have q76 := fun (q68 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q69 : HeckeWeil.Money.scale 10000 (Real.log
                                                                  (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q71 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _
                                                                  (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                                                  (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q68 :); have q72 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _
                                                                  (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _
                                                                  (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q69 :); have q75 := (fun (q70 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
                                                                  have q73 := (HeckeWeil.Money.stepTL _ _ _ q72 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _))
                                                                  (@HeckeWeil.Money.payZero 10000 _) q70) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q71 q73) :) :); (HeckeWeil.Money.refuteLe _ _ q75 :)
                                                                have q77 := HeckeWeil.Money.protectCut _ q76 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                                have q78 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                                  (HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                                  (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                                have q79 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q78
                                                                have q80 := HeckeWeil.Money.NormLemma.tr _ _ _ q79 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                                have q81 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q80
                                                                have q82 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q81) (HeckeWeil.Money.NormLemma.rr q5)
                                                                have q83 := HeckeWeil.Money.Translate.yes _ _ q82 (Param.t_big u.base)
                                                                have q84 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q83
                                                                have q85 := HeckeWeil.Money.payZero 100 (HeckeWeil.Money.scale 100 q2 + q4 + (HeckeWeil.Money.scale 0 (Real.log
                                                                  (HeckeWeil.Money.NormLemma.qp 1 0) * q5) + HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5))) :)
                                                                have q86 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q2 + q4) _ q13
                                                                have q87 := HeckeWeil.Money.payLt _ _ _ _ _ _ q85 q86 (HeckeWeil.Money.DB.mulPP _ _ q77 q84)
                                                                have q90 := fun (q1 : ¬0 ≤ mist c) => have q62 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q61 q1) :); have q63 := (HeckeWeil.Money.protectCut _ q43 q62
                                                                  (Real.sqrt_nonneg q38) :); have q64 := (HeckeWeil.Money.protectCut _ q30 (HeckeWeil.Money.protectCut _ q36 q63) :); have q88 := (HeckeWeil.Money.stepTT _ _ _
                                                                  (HeckeWeil.Money.payLt _ _ _ _ _ _ q66 q67 q64) q87 :); have q89 := (HeckeWeil.Money.stepLT _ _ _ q18 (HeckeWeil.Money.stepLT _ _ _ q24 q88) :);
                                                                  (HeckeWeil.Money.crash _ q89 :)
                                                                exact Classical.byContradiction q90))
  change u.P * _ ≤ _
  refine (mul_le_mul_of_nonneg_left
    (dist_sq_cap (h.cap_load.unwarp _) (h.cap_load.unwarp _)) u.P_pos.le).trans ?_
  rw [d1_eq_of_len_eq (by simp)]
  have k := h.path_load p.start.rat p.path
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left k (by norm_num)) (by (set_option backward.isDefEq.respectTransparency false in
                                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                     have q3 := HeckeWeil.Money.Translate.rsub (2 * C0) (-(2 * C0) - r0)
                                                     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                     have q5 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
                                                     have q6 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
                                                     have q7 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
                                                     have q8 := HeckeWeil.Money.NormLemma.tr _ _ _ q5 (HeckeWeil.Money.NormLemma.tr _ _ _ q6 q7)
                                                     have q9 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q8
                                                     have q10 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q9
                                                     have q11 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                                                     have q12 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q10 q11)
                                                     have q13 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q12
                                                     have q14 := HeckeWeil.Money.NormLemma.qp_mul 1 0 99999999999999999999 0 199999999999999999999 0 rfl
                                                     have q15 := HeckeWeil.Money.NormLemma.co Neg.neg _ _ (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 63) q12)
                                                       (@HeckeWeil.Money.NormLemma.qp_mul 63 0 99999999999999999999 0 6399999999999999999999 0 rfl))
                                                     have q16 := HeckeWeil.Money.NormLemma.co Neg.neg _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q13 q14)
                                                     have q17 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q16 q15
                                                     have q18 := HeckeWeil.Money.NormLemma.qp_add 199999999999999999999 0 6399999999999999999999 0 6599999999999999999999 0 rfl
                                                     have q19 := HeckeWeil.Money.NormLemma.tr _ _ _ q17 (HeckeWeil.Money.NormLemma.plboth _ _ _ q18)
                                                     have q20 := HeckeWeil.Money.NormLemma.tr _ (-(2 * OfScientific.ofScientific 1 false 20) + -(64 * OfScientific.ofScientific 1 false 20)) _ (HeckeWeil.Money.Translate.rsub
                                                       (-(2 * C0)) r0) q19
                                                     have q21 := HeckeWeil.Money.NormLemma.nene (HeckeWeil.Money.NormLemma.qp 6599999999999999999999 0)
                                                     have q22 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q20) q21
                                                     have q23 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q13 q14) q22
                                                     have q24 := HeckeWeil.Money.NormLemma.qp_add 199999999999999999999 0 6599999999999999999999 0 6799999999999999999999 0 rfl
                                                     have q25 := HeckeWeil.Money.NormLemma.tr _ (2 * OfScientific.ofScientific 1 false 20 + -(-(2 * C0) - r0)) _ q3 (HeckeWeil.Money.NormLemma.tr _ _ _ q23 q24)
                                                     have q26 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) q25
                                                     have q28 := HeckeWeil.Money.NormLemma.qp_pos 6799999999999999999999 0
                                                     have q30 := fun (q1 : ¬0 ≤ 2 * C0 - (-(2 * C0) - r0)) => have q27 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q26 q1) :);
                                                       (HeckeWeil.Money.badPair _ _ q27 (HeckeWeil.Money.relax _ _ q28) :)
                                                     exact Classical.byContradiction q30))) u.P_pos.le).trans ?_
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _ _
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := scale c.q
   let q4 := q3 * ParamV.P u
   let q5 := HeckeWeil.Money.scale 354918400 (Real.log q4)
   let q6 := √q4
   let q7 := Real.log q6
   let q8 := q5 + HeckeWeil.Money.scale 709836800 q7
   let q9 : ℝ := Nat.cast (Param.r u.base)
   let q10 := Real.log q9
   let q11 := HeckeWeil.Money.NormLemma.qp 99 0 * q10
   let q12 := q11 ^ HeckeWeil.Money.NormLemma.qp 2 99
   let q13 := q12⁻¹
   let q14 := q13 * q6
   let q15 := Real.log q14
   let q16 := HeckeWeil.Money.scale 709836800 q15
   let q17 := Real.log (q14 ^ 2)
   let q18 := HeckeWeil.Money.scale 354918400 q17
   let q19 := q8 + (q16 + q18)
   let q20 := Real.log q11
   let q21 := HeckeWeil.Money.scale 21295104 q20
   let q22 := q21 + HeckeWeil.Money.scale 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   let q23 := Real.log q13
   let q24 := Real.log q12
   have q25 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 709836800 q23) _ (HeckeWeil.Money.payLeaf 709836800 709836800 q24)
   have q26 := HeckeWeil.Money.payLeft _ _ _ q19 _ (HeckeWeil.Money.payRight _ _ _ q22 _ q25)
   let q27 := Real.log (ParamV.P u)
   let q28 := HeckeWeil.Money.scale 483089892863169623803517497081245131123300761387048960000000000000000000000000000000000000000000000048308989286316962380351749708124513112330076160000000 1 + (HeckeWeil.Money.scale 141967360000000 q10 + HeckeWeil.Money.scale 1419673600000 q27)
   let q29 := Real.log q10
   let q30 := HeckeWeil.Money.scale 48308989286316962380351749708124513112330076160000000 q29
   let q31 := HeckeWeil.Money.scale 696898287454081973172991196020261297061887999692799999999999999999999999999999999999999999999999993886139200096837012632275156962088451327939025282047264 (Real.log 1) + q30
   let q32 := HeckeWeil.Money.scale 48308989286316962380351749708124513112330076138704896
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 696898287454081973172991196020261297061887999692800000000000000000000000000000000000000000000000000069689828745408197317299119602026129706188800000000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q31
   let q33 := q28 + q32
   let q34 := ParamV.P u ^ 4000
   let q35 := q34⁻¹
   let q36 := q35 * q4
   let q37 := HeckeWeil.Money.scale 354918400 (Real.log q36)
   let q38 := HeckeWeil.Money.scale 354918400 (Real.log q34) + (HeckeWeil.Money.scale 354918400 (Real.log q35) + q37)
   let q39 := HeckeWeil.Money.NormLemma.qp 13599999999999999999999 0 * q36
   let q40 := Real.log q39
   let q41 := HeckeWeil.Money.scale 354918400 q40
   let q42 := q41 + HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 13599999999999999999999 0))
   let q43 := HeckeWeil.Money.scale 1419673600000 (Real.log (q9 ^ 100))
   let q44 := q42 + (q43 + HeckeWeil.Money.scale 696898287454081973172991196020261297061887999692799999999999999999999999999999999999999999999999993886139200096837012632275156962088451327939025282047264 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))
   let q45 := q38 + q44
   let q46 : ℝ := Nat.cast u.base.t
   let q47 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q46
   let q48 := Real.log q47
   let q49 := HeckeWeil.Money.scale 48308989286316962380351749708124513112330076138704896 q48
   let q50 := Real.log q46
   let q51 := HeckeWeil.Money.scale 48308989286316962380351749708124513112330076138704896 q50
   let q52 := q49 + q51
   let q53 := q52 + (HeckeWeil.Money.scale 48308989286316962380351749708124513112330076138704896 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)))
   let q54 := q53 + (HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 142606335 0)) + HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 16 0)) + (HeckeWeil.Money.scale 3570479104 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q55 := q45 + q54
   have q56 := HeckeWeil.Money.payLeft _ _ _ q55 _ (HeckeWeil.Money.payRight _ _ _ q33 _ q26)
   have q57 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419673600 q24) _ (HeckeWeil.Money.payLeaf 709836800 709836800 q23)
   have q58 := HeckeWeil.Money.payLeft _ _ _ q19 _ (HeckeWeil.Money.payRight _ _ _ q22 _ q57)
   have q59 := HeckeWeil.Money.payLeft _ _ _ q55 _ (HeckeWeil.Money.payRight _ _ _ q33 _ q58)
   have q60 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q56) q59 (@HeckeWeil.Money.flipEq q23 _ (@Real.log_inv q12))
   let q61 := HeckeWeil.Money.scale 1419673600 q23
   let q62 := HeckeWeil.Money.scale 1419673600 q24 + q61
   let q63 := q22 + q62
   have q64 := HeckeWeil.Money.payRight _ _ _ q63 _ (@HeckeWeil.Money.payRight 709836800 _ _ q8 q15 (@HeckeWeil.Money.payLeft 709836800 _ q16 q18 q15 (@HeckeWeil.Money.payLeaf 0 709836800 q15)))
   have q65 := HeckeWeil.Money.payLeft _ _ _ q55 _ (HeckeWeil.Money.payRight _ _ _ q33 _ q64)
   let q66 := HeckeWeil.Money.scale 0 q15
   have q67 := HeckeWeil.Money.payScale 354918400 2 (q33 + (q63 + (q8 + (q66 + q18))) + q55) (q33 + (q63 + q19) + q55) q15 q65
   have q68 := HeckeWeil.Money.payRight _ _ _ q63 _ (@HeckeWeil.Money.payRight 354918400 _ _ q8 q17 (@HeckeWeil.Money.payRight 354918400 q18 _ q66 q17 (@HeckeWeil.Money.payLeaf 354918400 354918400 q17)))
   have q69 := HeckeWeil.Money.payLeft _ _ _ q55 _ (HeckeWeil.Money.payRight _ _ _ q33 _ q68)
   have q70 := HeckeWeil.Money.payLe _ _ _ _ _ _ q67 q69 (@HeckeWeil.Money.flipEq q17 _ (@HeckeWeil.Money.DB.powLog q14 2))
   have q71 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141967360000000 q10) _ (HeckeWeil.Money.payLeaf 0 1419673600000 q27)
   have q72 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 483089892863169623803517497081245131123300761387048960000000000000000000000000000000000000000000000048308989286316962380351749708124513112330076160000000 1) _ q71
   let q73 := HeckeWeil.Money.scale 709836800 q17
   let q74 := q66 + q73
   let q75 := q8 + q74
   let q76 := q63 + q75
   have q77 := HeckeWeil.Money.payLeft _ _ _ q76 _ (HeckeWeil.Money.payLeft _ _ _ q32 _ q72)
   let q78 := HeckeWeil.Money.scale 483089892863169623803517497081245131123300761387048960000000000000000000000000000000000000000000000048308989286316962380351749708124513112330076160000000 1 + (HeckeWeil.Money.scale 141967360000000 q10 + HeckeWeil.Money.scale 0 q27) + q32 + q76
   have q79 := HeckeWeil.Money.payScale 354918400 4000 (q78 + q55) (q33 + q76 + q55) q27 (HeckeWeil.Money.payLeft _ _ _ q55 _ q77)
   have q80 := HeckeWeil.Money.payLeft _ _ _ q54 _ (@HeckeWeil.Money.payLeft 354918400 q38 _ q44 _ (@HeckeWeil.Money.payLeft 354918400 _ _ _ _ (@HeckeWeil.Money.payLeaf 354918400 354918400 _)))
   have q81 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog (ParamV.P u) 4000)
   have q82 := HeckeWeil.Money.payLe _ _ _ _ _ _ q79 (HeckeWeil.Money.payRight _ _ _ q78 _ q80) q81
   have q83 := HeckeWeil.Money.stepLL _ _ _ q60 (HeckeWeil.Money.stepLL _ _ _ q70 q82)
   have q84 := HeckeWeil.Money.payLeaf 0 354918400 (Real.log q35)
   have q85 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 709836800 (Real.log q34)) _ (HeckeWeil.Money.payLeft _ _ _ q37 _ q84)
   have q86 := HeckeWeil.Money.payLeft _ _ _ q54 _ (HeckeWeil.Money.payLeft _ _ _ q44 _ q85)
   have q87 := HeckeWeil.Money.payLeaf 354918400 354918400 (Real.log q34)
   have q88 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log q35) + q37) _ q87
   have q89 := HeckeWeil.Money.payLeft _ _ _ q54 _ (HeckeWeil.Money.payLeft _ _ _ q44 _ q88)
   have q90 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q78 _ q89)
   have q91 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q78 _ q86) q90 (HeckeWeil.Money.weakenEq _ _ (Real.log_inv q34))
   have q92 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q27) _ (HeckeWeil.Money.payLeaf 0 141967360000000 q10)
   have q93 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 483089892863169623803517497081245131123300761387048960000000000000000000000000000000000000000000000048308989286316962380351749708124513112330076160000000 1) _ q92
   have q94 := HeckeWeil.Money.payLeft _ _ _ q76 _ (HeckeWeil.Money.payLeft _ _ _ q32 _ q93)
   let q95 := HeckeWeil.Money.scale 354918400 (Real.log q34) + (HeckeWeil.Money.scale 0 (Real.log q35) + q37)
   let q96 := q95 + q44 + q54
   let q97 := HeckeWeil.Money.scale 0 q10
   let q98 := q97 + HeckeWeil.Money.scale 0 q27
   let q99 := HeckeWeil.Money.scale 483089892863169623803517497081245131123300761387048960000000000000000000000000000000000000000000000048308989286316962380351749708124513112330076160000000 1 + q98 + q32 + q76
   have q100 := HeckeWeil.Money.payScale 1419673600000 100 (q99 + q96) (q78 + q96) q10 (HeckeWeil.Money.payLeft _ _ _ q96 _ q94)
   have q101 := HeckeWeil.Money.payLeaf 1419673600000 1419673600000 (Real.log (q9 ^ 100) :)
   have q102 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 696898287454081973172991196020261297061887999692799999999999999999999999999999999999999999999999993886139200096837012632275156962088451327939025282047264 (Real.log
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q101
   have q103 := HeckeWeil.Money.payRight _ _ _ q95 _ (HeckeWeil.Money.payRight _ _ _ q42 _ q102)
   have q104 := HeckeWeil.Money.payRight _ _ _ q99 _ (HeckeWeil.Money.payLeft _ _ _ q54 _ q103)
   have q105 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q9 100)
   have q106 := HeckeWeil.Money.stepLL _ _ _ q91 (HeckeWeil.Money.payLe _ _ _ _ _ _ q100 q104 q105)
   have q107 := HeckeWeil.Money.payLeaf 48308989286316962380351749708124513112330076160000000 483089892863169623803517497081245131123300761387048960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q108 := HeckeWeil.Money.payLeft _ _ _ q32 _ (HeckeWeil.Money.payLeft _ _ _ q98 _ q107)
   let q109 := HeckeWeil.Money.scale 2839347200000 (Real.log (q9 ^ 100))
   let q110 := q109 + HeckeWeil.Money.scale 696898287454081973172991196020261297061887999692799999999999999999999999999999999999999999999999993886139200096837012632275156962088451327939025282047264 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q111 := q95 + (q42 + q110)
   let q112 := q111 + q54
   have q113 := HeckeWeil.Money.payLeft _ _ _ q112 _ (HeckeWeil.Money.payLeft _ _ _ q76 _ q108)
   let q114 := HeckeWeil.Money.scale 48308989286316962380351749708124513112330076160000000 1 + q98
   let q115 := q114 + q32 + q76
   let q116 := q115 + q112
   have q117 := HeckeWeil.Money.payScale 48308989286316962380351749708124513112330076138704896 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q116 (q99 + q112) 1 q113
   have q118 := HeckeWeil.Money.payLeaf 48308989286316962380351749708124513112330076138704896 48308989286316962380351749708124513112330076138704896
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q119 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 696898287454081973172991196020261297061887999692800000000000000000000000000000000000000000000000000069689828745408197317299119602026129706188800000000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q118
   have q120 := HeckeWeil.Money.payRight _ _ _ q114 _ (HeckeWeil.Money.payLeft _ _ _ q31 _ q119)
   have q121 := HeckeWeil.Money.payLeft _ _ _ q112 _ (HeckeWeil.Money.payLeft _ _ _ q76 _ q120)
   have q122 := HeckeWeil.Money.payScale 48308989286316962380351749708124513112330076138704896 1 q116 (q114 + (HeckeWeil.Money.scale 96617978572633924760703499416249026224660152277409792
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 696898287454081973172991196020261297061887999692800000000000000000000000000000000000000000000000000069689828745408197317299119602026129706188800000000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q31) + q76 + q112) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q121
   have q123 := HeckeWeil.Money.payLe _ _ _ _ _ _ q117 q122 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q124 := HeckeWeil.Money.payLeaf 48308989286316962380351749708124513112330076138704896 48308989286316962380351749708124513112330076138704896 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q125 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q124
   have q126 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 142606335 0)) + HeckeWeil.Money.scale 354918400 (Real.log
     (HeckeWeil.Money.NormLemma.qp 16 0)) + (HeckeWeil.Money.scale 3570479104 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _
     (HeckeWeil.Money.payRight _ _ _ q52 _ q125)
   have q127 := HeckeWeil.Money.payRight _ _ _ q115 _ (HeckeWeil.Money.payRight _ _ _ q111 _ q126)
   have q128 := HeckeWeil.Money.payLe _ _ _ _ _ _ q121 q127 (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
   have q129 := HeckeWeil.Money.stepLL _ _ _ q106 (HeckeWeil.Money.stepLL _ _ _ q123 q128)
   have q130 := HeckeWeil.Money.payLeaf 696898287454081973172991196020261297061887999692799999999999999999999999999999999999999999999999993886139200096837012632275156962088451327939025282047264 48308989286316962380351749708124513112330075762491392
     (Real.log 1)
   have q131 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48308989286316962380351749708124513112330076138704896
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 696898287454081973172991196020261297061887999692800000000000000000000000000000000000000000000000000069689828745408197317299119602026129706188800000000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q30 _ q130)
   have q132 := HeckeWeil.Money.payLeft _ _ _ q76 _ (HeckeWeil.Money.payRight _ _ _ q114 _ q131)
   let q133 := q52 + (HeckeWeil.Money.scale 96617978572633924760703499416249026224660152277409792 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)))
   let q134 := q133 + (HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 142606335 0)) + HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 16 0)) + (HeckeWeil.Money.scale 3570479104 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q135 := HeckeWeil.Money.payLeft _ _ _ (q111 + q134) _ q132
   have q136 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 48308989286316962380351749708124513112330075762491392 _) q135 (HeckeWeil.Money.flipEq _ _ Real.log_one)
   have q137 := HeckeWeil.Money.payRight _ _ _ q95 _ (@HeckeWeil.Money.payLeft 354918400 _ q42 q110 _ (@HeckeWeil.Money.payRight 354918400 _ _ q41 _ (@HeckeWeil.Money.payLeaf 0 354918400 _)))
   let q138 := HeckeWeil.Money.scale 696898287454081973172991196020261297061887999692799999999999999999999999999999999999999999999999993934448189383153975012626906670212964440269101044538656 (Real.log 1) + q30
   let q139 := q114 + (HeckeWeil.Money.scale 48308989286316962380351749708124513112330076138704896
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 696898287454081973172991196020261297061887999692800000000000000000000000000000000000000000000000000069689828745408197317299119602026129706188800000000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q138) + q76
   have q140 := HeckeWeil.Money.payRight _ _ _ q139 _ (HeckeWeil.Money.payLeft _ _ _ q134 _ q137)
   have q141 := HeckeWeil.Money.payLeaf 354918400 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))
   have q142 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 96617978572633924760703499416249026224660152277409792 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q141
   have q143 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 142606335 0)) + HeckeWeil.Money.scale 354918400 (Real.log
     (HeckeWeil.Money.NormLemma.qp 16 0)) + (HeckeWeil.Money.scale 3570479104 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _
     (HeckeWeil.Money.payRight _ _ _ q52 _ q142)
   let q144 := q95 + (q41 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 13599999999999999999999 0)) + q110)
   have q145 := HeckeWeil.Money.payRight _ _ _ q139 _ (HeckeWeil.Money.payRight _ _ _ q144 _ q143)
   let q146 := q52 + (HeckeWeil.Money.scale 96617978572633924760703499416249026224660152277409792 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 709836800 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)))
   let q147 := q144 + (q146 + (HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 142606335 0)) + HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 16 0)) + (HeckeWeil.Money.scale 3570479104
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   let q148 := q139 + q147
   have q149 := HeckeWeil.Money.payScale 354918400 1 (q139 + (q144 + q134)) q148 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) q145
   have q150 := HeckeWeil.Money.payLeaf 354918400 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 142606335 0))
   have q151 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 16 0))) _ q150
   have q152 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3570479104 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q151
   have q153 := HeckeWeil.Money.payRight _ _ _ q144 _ (HeckeWeil.Money.payRight _ _ _ q146 _ q152)
   have q154 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q149 (HeckeWeil.Money.payRight _ _ _ q139 _ q153)
   have q155 := HeckeWeil.Money.payLe _ _ _ _ _ _ q140 q154 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 13599999999999999999999 95367431640624 1 142606335 rfl))
   have q156 := HeckeWeil.Money.payLeaf 696898287454081973172991196020261297061887999692800000000000000000000000000000000000000000000000000069689828745408197317299119602026129706188800000000000 8163123200 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q157 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48308989286316962380351749708124513112330076138704896
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q156
   have q158 := HeckeWeil.Money.payRight _ _ _ q114 _ (HeckeWeil.Money.payLeft _ _ _ q138 _ q157)
   have q159 := HeckeWeil.Money.payLeft _ _ _ q147 _ (HeckeWeil.Money.payLeft _ _ _ q76 _ q158)
   let q160 := q114 + (HeckeWeil.Money.scale 48308989286316962380351749708124513112330076138704896
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 696898287454081973172991196020261297061887999692800000000000000000000000000000000000000000000000000069689828745408197317299119602026129706188808163123200
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q138) + q76
   have q161 := HeckeWeil.Money.payScale 354918400 23 q148 (q160 + q147) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q159
   have q162 := HeckeWeil.Money.payLeaf 354918400 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 16 0))
   have q163 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 142606335 0))) _ q162
   have q164 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3570479104 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q163
   have q165 := HeckeWeil.Money.payRight _ _ _ q144 _ (HeckeWeil.Money.payRight _ _ _ q146 _ q164)
   have q166 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q161 (HeckeWeil.Money.payRight _ _ _ q160 _ q165)
   have q167 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q139 _ q153) q166 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 142606335 1 23 16 rfl))
   have q168 := HeckeWeil.Money.payLeaf 3570479104 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q169 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q168
   have q170 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 142606335 0)) + HeckeWeil.Money.scale 709836800 (Real.log (HeckeWeil.Money.NormLemma.qp 16 0))) _ q169
   have q171 := HeckeWeil.Money.payRight _ _ _ q144 _ (HeckeWeil.Money.payRight _ _ _ q133 _ q170)
   let q172 := q144 + (q133 + (HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 142606335 0)) + HeckeWeil.Money.scale 709836800 (Real.log (HeckeWeil.Money.NormLemma.qp 16 0)) + (HeckeWeil.Money.scale 7119663104
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q173 := HeckeWeil.Money.payScale 354918400 10 (q160 + (q144 + (q133 + (HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 142606335 0)) + HeckeWeil.Money.scale 709836800 (Real.log
     (HeckeWeil.Money.NormLemma.qp 16 0)) + (HeckeWeil.Money.scale 3570479104 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (q160 + q172) (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q160 _ q171)
   have q174 := HeckeWeil.Money.payLeaf 696898287454081973172991196020261297061887999692799999999999999999999999999999999999999999999999993934448189383153975012626906670212964440269101044538656 354918400 (Real.log 1)
   have q175 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48308989286316962380351749708124513112330076138704896
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 696898287454081973172991196020261297061887999692800000000000000000000000000000000000000000000000000069689828745408197317299119602026129706188808163123200
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q30 _ q174)
   have q176 := HeckeWeil.Money.payLeft _ _ _ q76 _ (HeckeWeil.Money.payRight _ _ _ q114 _ q175)
   have q177 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q173 (HeckeWeil.Money.payLeft _ _ _ q172 _ q176)
   have q178 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 354918400 _ _ q160 _ (@HeckeWeil.Money.payRight 354918400 _ _ q144 _ (@HeckeWeil.Money.payLeft 354918400 q133 q146 _ _
     (HeckeWeil.Money.payRight _ _ _ q52 _ q142)))) q177 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 95367431640624 24 10 0 rfl))
   have q179 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q136 q155) (HeckeWeil.Money.stepLL _ _ _ q167 q178)
   have q180 := HeckeWeil.Money.payLeft _ _ _ q75 _ (@HeckeWeil.Money.payLeft 21295104 _ q22 q62 _ (@HeckeWeil.Money.payRight 21295104 _ _ q21 _ (@HeckeWeil.Money.payLeaf 0 21295104 _)))
   let q181 := HeckeWeil.Money.scale 696898287454081973172991196020261297061887999692799999999999999999999999999999999999999999999999993934448189383153975012626906670212964440269101399457056 (Real.log 1) + q30
   let q182 := q114 + (HeckeWeil.Money.scale 48308989286316962380351749708124513112330076138704896
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 696898287454081973172991196020261297061887999692800000000000000000000000000000000000000000000000000069689828745408197317299119602026129706188808163123200
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q181)
   have q183 := HeckeWeil.Money.payLeft _ _ _ q172 _ (HeckeWeil.Money.payRight _ _ _ q182 _ q180)
   have q184 := HeckeWeil.Money.payLeaf 7119663104 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q185 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q184
   have q186 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 142606335 0)) + HeckeWeil.Money.scale 709836800 (Real.log (HeckeWeil.Money.NormLemma.qp 16 0))) _ q185
   have q187 := HeckeWeil.Money.payRight _ _ _ q144 _ (HeckeWeil.Money.payRight _ _ _ q133 _ q186)
   let q188 := q21 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q62
   let q189 := q188 + q75
   let q190 := q182 + q189
   let q191 := q133 + (HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 142606335 0)) + HeckeWeil.Money.scale 709836800 (Real.log (HeckeWeil.Money.NormLemma.qp 16 0)) + (HeckeWeil.Money.scale 7140958208 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q192 := q144 + q191
   let q193 := q190 + q192
   have q194 := HeckeWeil.Money.payScale 21295104 1 (q190 + q172) q193 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q190 _ q187)
   have q195 := HeckeWeil.Money.payLeaf 21295104 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
   have q196 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7140958208 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q195
   have q197 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 142606335 0)) + HeckeWeil.Money.scale 709836800 (Real.log (HeckeWeil.Money.NormLemma.qp 16 0))) _ q196
   have q198 := HeckeWeil.Money.payRight _ _ _ q144 _ (HeckeWeil.Money.payRight _ _ _ q133 _ q197)
   have q199 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q194 (HeckeWeil.Money.payRight _ _ _ q190 _ q198)
   have q200 := HeckeWeil.Money.payLe _ _ _ _ _ _ q183 q199 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
   have q201 := HeckeWeil.Money.payLeaf 696898287454081973172991196020261297061887999692800000000000000000000000000000000000000000000000000069689828745408197317299119602026129706188808163123200 42590208 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q202 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48308989286316962380351749708124513112330076138704896
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q201
   have q203 := HeckeWeil.Money.payRight _ _ _ q114 _ (HeckeWeil.Money.payLeft _ _ _ q181 _ q202)
   have q204 := HeckeWeil.Money.payLeft _ _ _ q192 _ (HeckeWeil.Money.payLeft _ _ _ q189 _ q203)
   have q205 := HeckeWeil.Money.payScale 21295104 2 q193 (q114 + (HeckeWeil.Money.scale 48308989286316962380351749708124513112330076138704896
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 696898287454081973172991196020261297061887999692800000000000000000000000000000000000000000000000000069689828745408197317299119602026129706188808205713408
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q181) + q189 + q192) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q204
   have q206 := HeckeWeil.Money.payLeaf 696898287454081973172991196020261297061887999692799999999999999999999999999999999999999999999999993934448189383153975012626906670212964440269101399457056 21295104 (Real.log 1)
   have q207 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48308989286316962380351749708124513112330076138704896
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 696898287454081973172991196020261297061887999692800000000000000000000000000000000000000000000000000069689828745408197317299119602026129706188808205713408
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q30 _ q206)
   have q208 := HeckeWeil.Money.payLeft _ _ _ q189 _ (HeckeWeil.Money.payRight _ _ _ q114 _ q207)
   have q209 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q205 (HeckeWeil.Money.payLeft _ _ _ q192 _ q208)
   have q210 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q190 _ q198) q209 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
   have q211 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 13599999999999999999999 0))) _ (HeckeWeil.Money.payLeaf 0 354918400 q40)
   have q212 := HeckeWeil.Money.payRight _ _ _ q95 _ (HeckeWeil.Money.payLeft _ _ _ q110 _ q211)
   let q213 := q114 + (HeckeWeil.Money.scale 48308989286316962380351749708124513112330076138704896
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 696898287454081973172991196020261297061887999692800000000000000000000000000000000000000000000000000069689828745408197317299119602026129706188808205713408
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 696898287454081973172991196020261297061887999692799999999999999999999999999999999999999999999999993934448189383153975012626906670212964440269101420752160
     (Real.log 1) + q30))
   let q214 := q213 + q189
   have q215 := HeckeWeil.Money.payRight _ _ _ q214 _ (HeckeWeil.Money.payLeft _ _ _ q191 _ q212)
   have q216 := HeckeWeil.Money.payLeaf 0 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 13599999999999999999999 0))
   have q217 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q40) _ q216
   have q218 := HeckeWeil.Money.payRight _ _ _ q95 _ (HeckeWeil.Money.payLeft _ _ _ q110 _ q217)
   have q219 := HeckeWeil.Money.payRight _ _ _ q214 _ (HeckeWeil.Money.payLeft _ _ _ q191 _ q218)
   let q220 := HeckeWeil.Money.scale 0 q40 + HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 13599999999999999999999 0))
   let q221 := q220 + q110
   have q222 := HeckeWeil.Money.payLeaf 354918400 354918400 (Real.log q36)
   have q223 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log q35)) _ q222
   have q224 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 354918400 (Real.log q34)) _ q223
   have q225 := HeckeWeil.Money.payLeft _ _ _ q191 _ (HeckeWeil.Money.payLeft _ _ _ q221 _ q224)
   have q226 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q219 (HeckeWeil.Money.payRight _ _ _ q214 _ q225)
   have q227 := HeckeWeil.Money.Translate.rsub (2 * C0) (-(2 * C0) - r0)
   have q228 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q229 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
   have q230 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
   have q231 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
   have q232 := HeckeWeil.Money.NormLemma.tr _ _ _ q229 (HeckeWeil.Money.NormLemma.tr _ _ _ q230 q231)
   have q233 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q232
   have q234 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q233
   have q235 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
   have q236 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q234 q235)
   have q237 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q236
   have q238 := HeckeWeil.Money.NormLemma.qp_mul 1 0 99999999999999999999 0 199999999999999999999 0 rfl
   have q239 := HeckeWeil.Money.NormLemma.co Neg.neg _ _ (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 63) q236)
     (@HeckeWeil.Money.NormLemma.qp_mul 63 0 99999999999999999999 0 6399999999999999999999 0 rfl))
   have q240 := HeckeWeil.Money.NormLemma.co Neg.neg _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q237 q238)
   have q241 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q240 q239
   have q242 := HeckeWeil.Money.NormLemma.qp_add 199999999999999999999 0 6399999999999999999999 0 6599999999999999999999 0 rfl
   have q243 := HeckeWeil.Money.NormLemma.tr _ _ _ q241 (HeckeWeil.Money.NormLemma.plboth _ _ _ q242)
   have q244 := HeckeWeil.Money.NormLemma.tr _ (-(2 * OfScientific.ofScientific 1 false 20) + -(64 * OfScientific.ofScientific 1 false 20)) _ (HeckeWeil.Money.Translate.rsub (-(2 * C0)) r0) q243
   have q245 := HeckeWeil.Money.NormLemma.nene (HeckeWeil.Money.NormLemma.qp 6599999999999999999999 0)
   have q246 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q244) q245
   have q247 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q237 q238) q246
   have q248 := HeckeWeil.Money.NormLemma.qp_add 199999999999999999999 0 6599999999999999999999 0 6799999999999999999999 0 rfl
   have q249 := HeckeWeil.Money.NormLemma.tr _ (2 * OfScientific.ofScientific 1 false 20 + -(-(2 * C0) - r0)) _ q227 (HeckeWeil.Money.NormLemma.tr _ _ _ q247 q248)
   have q250 := HeckeWeil.Money.Translate.rdiv q3 (ParamV.P u ^ (2 * A) :)
   have q251 := HeckeWeil.Money.Translate.rpowN (ParamV.P u) (2 * A)
   have q252 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.qp_nat 1999)
   have q253 := HeckeWeil.Money.NormLemma.qp_mul 1 0 1999 0 3999 0 rfl
   have q254 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 2 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 2 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q252 q253)
   have q255 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) q254
   have q256 := HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 3999
   have q257 := HeckeWeil.Money.NormLemma.tr _ _ _ q251 (HeckeWeil.Money.NormLemma.tr _ _ _ q255 q256)
   have q258 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q257)
   have q259 := HeckeWeil.Money.NormLemma.tr _ _ _ q258 (HeckeWeil.Money.NormLemma.ticomm q3 q35)
   have q260 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q250 q259)
   have q261 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q249 q260
   have q262 := HeckeWeil.Money.NormLemma.tr _ _ _ q261 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass' _ _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
     (@HeckeWeil.Money.NormLemma.qp_mul 6799999999999999999999 0 1 0 13599999999999999999999 0 rfl) (@HeckeWeil.Money.NormLemma.rr _)))
   have q263 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) q262
   have q264 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm _ _) (@HeckeWeil.Money.NormLemma.tr _ _ q39 (@HeckeWeil.Money.NormLemma.tiass _ _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q36
     (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.tiass q35 q3 _)))
   have q265 := (by norm_num : (@Eq ℝ (Nat.cast 3 / 10 ^ 2) (Nat.cast 3 * (10 ^ 2)⁻¹) :))
   have q266 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 1)
   have q267 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 1
   have q268 := HeckeWeil.Money.NormLemma.tr _ _ _ q267 (HeckeWeil.Money.NormLemma.qp_pow 9 0 2 99 0 rfl)
   have q269 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 2) (HeckeWeil.Money.NormLemma.tr _ _ _ q266 q268)
   have q270 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q269) (HeckeWeil.Money.NormLemma.qp_inv 99 0)
   have q271 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 2) q270
   have q272 := HeckeWeil.Money.NormLemma.qp_mul 2 0 0 99 2 99 rfl
   have q273 := HeckeWeil.Money.NormLemma.tr _ _ _ q265 (HeckeWeil.Money.NormLemma.tr _ _ _ q271 q272)
   have q274 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 3 2) q273
   have q275 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q11 (@HeckeWeil.Money.NormLemma.co₂ _ q10 q10 _ _ (@HeckeWeil.Money.NormLemma.rr q10) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q10 _)) q274
   have q276 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q6) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q275)
   have q277 := HeckeWeil.Money.NormLemma.tr _ _ _ q276 (HeckeWeil.Money.NormLemma.ticomm q6 q13)
   have q278 := HeckeWeil.Money.Translate.rdiv q6 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.03)
   have q279 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ q6 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (q10 * 100) 0.03))) _ q278 q277
   have q280 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q279 (HeckeWeil.Money.NormLemma.qp_nat 1)
   have q281 := HeckeWeil.Money.NormLemma.tr _ _ _ q280 (HeckeWeil.Money.NormLemma.rpnat q14 1)
   have q282 := HeckeWeil.Money.NormLemma.tr _ (@HPow.hPow ℝ ℝ ℝ _ (@HDiv.hDiv ℝ ℝ ℝ _ q6 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.03)) (Nat.cast 2)) _ (HeckeWeil.Money.Translate.rpowN (mist c) 2) q281
   have q283 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q263 q264) q282
   have q287 := HeckeWeil.Money.payRight _ _ _ q214 _ (@HeckeWeil.Money.payLeft 354918400 _ _ q191 _ (@HeckeWeil.Money.payLeft 354918400 q95 q38 q221 _ (@HeckeWeil.Money.payRight 354918400 _ _ _ _
     (HeckeWeil.Money.payLeft _ _ _ q37 _ q84))))
   have q288 := HeckeWeil.Money.payRight _ _ _ q188 _ (@HeckeWeil.Money.payLeft 354918400 q8 _ q74 _ (@HeckeWeil.Money.payLeft 354918400 q5 _ _ _ (@HeckeWeil.Money.payLeaf 354918400 354918400 _)))
   let q289 := q38 + q221
   let q290 := q289 + q191
   have q291 := HeckeWeil.Money.payLeft _ _ _ q290 _ (HeckeWeil.Money.payRight _ _ _ q213 _ q288)
   have q294 := HeckeWeil.Money.DB.scaleSame 13599999999999999999999 0 q36
   have q297 := fun (q292 : 0 < q39) => have q296 := (fun (q293 : q36 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.Same.np q294 q293) q292 :); (HeckeWeil.Money.refuteLe _ _ q296 :)
   have q303 := HeckeWeil.Money.payRight _ _ _ q188 _ (@HeckeWeil.Money.payLeft 709836800 q8 _ q74 q7 (@HeckeWeil.Money.payRight 709836800 _ _ q5 q7 (@HeckeWeil.Money.payLeaf 709836800 709836800 q7)))
   have q304 := HeckeWeil.Money.payLeft _ _ _ q290 _ (HeckeWeil.Money.payRight _ _ _ q213 _ q303)
   let q305 := q5 + HeckeWeil.Money.scale 1419673600 q7 + q74
   let q306 := q213 + (q188 + q305)
   have q307 := HeckeWeil.Money.payScale 354918400 2 (q214 + q290) (q306 + q290) q7 q304
   have q308 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q9 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ q9 q9 _ _
     (@HeckeWeil.Money.NormLemma.rr q9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat q9 99))
   have q309 := HeckeWeil.Money.Translate.r_le _ _ _ _ q308 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
   have q310 := HeckeWeil.Money.Translate.yes _ _ q309 (@And.left _ _ (@P_bounds u))
   have q311 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.DB.evenNN q9 50) q310
   have q312 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.relax _ _ (scale_pos c.q)) q311
   have q313 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.sqrtLog _ q312)
   have q314 := HeckeWeil.Money.payRight _ _ _ q38 _ (@HeckeWeil.Money.payRight 48308989286316962380351749708124513112330076138704896 _ q110 q220 _ (@HeckeWeil.Money.payRight 48308989286316962380351749708124513112330076138704896 _ _ q109 _
     (@HeckeWeil.Money.payLeaf 696898287454081973172991196020261297061887999692799999999999999999999999999999999999999999999999993837830210810520050251923407253963938215608949143342368 48308989286316962380351749708124513112330076138704896 _)))
   have q315 := HeckeWeil.Money.payLeft _ _ _ (q49 + HeckeWeil.Money.scale 0 q50 + (HeckeWeil.Money.scale 96617978572633924760703499416249026224660152277409792 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 354918400 (Real.log
     (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 142606335 0)) + HeckeWeil.Money.scale 709836800 (Real.log
     (HeckeWeil.Money.NormLemma.qp 16 0)) + (HeckeWeil.Money.scale 7140958208 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q314
   have q316 := HeckeWeil.Money.payLeaf 0 48308989286316962380351749708124513112330076138704896 q50
   have q317 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 96617978572633924760703499416249026224660152277409792 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _
     (HeckeWeil.Money.payRight _ _ _ q49 _ q316)
   have q318 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 142606335 0)) + HeckeWeil.Money.scale 709836800 (Real.log
     (HeckeWeil.Money.NormLemma.qp 16 0)) + (HeckeWeil.Money.scale 7140958208 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q317
   have q319 := HeckeWeil.Money.payRight _ _ _ q306 _ (HeckeWeil.Money.payRight _ _ _ q289 _ q318)
   have q320 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q306 _ q315) q319
   have q321 := HeckeWeil.Money.payLeaf 48308989286316962380351749708124513112330076138704896 48308989286316962380351749708124513112330076138704896 q48
   have q322 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q50) _ q321
   have q323 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 96617978572633924760703499416249026224660152277409792 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 354918400 (Real.log
     (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q322
   have q324 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 142606335 0)) + HeckeWeil.Money.scale 709836800 (Real.log
     (HeckeWeil.Money.NormLemma.qp 16 0)) + (HeckeWeil.Money.scale 7140958208 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q323
   let q325 := q38 + (q220 + (q109 + HeckeWeil.Money.scale 696898287454081973172991196020261297061887999692799999999999999999999999999999999999999999999999993837830210810520050251923407253963938215608949143342368 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))))
   have q326 := HeckeWeil.Money.payRight _ _ _ q306 _ (HeckeWeil.Money.payRight _ _ _ q325 _ q324)
   have q335 := fun (q327 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q328 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q330 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q327 :); have q331 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 48045692 _))) q328 :); have q334 := (fun (q329 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q332 := (HeckeWeil.Money.stepTL _ _ _ q331 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
     (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q329) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q330 q332) :) :);
     (HeckeWeil.Money.refuteLe _ _ q334 :)
   have q336 := HeckeWeil.Money.protectCut _ q335 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q337 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q338 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q337
   have q339 := HeckeWeil.Money.NormLemma.tr _ _ _ q338 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q340 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q339
   have q341 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q340) (HeckeWeil.Money.NormLemma.rr q46)
   have q342 := HeckeWeil.Money.Translate.yes _ _ q341 (Param.t_big u.base)
   have q343 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q342
   have q344 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q336 q343)
   have q345 := HeckeWeil.Money.payLe _ _ _ _ _ _ q320 q326 (HeckeWeil.Money.flipEq _ _ q344)
   have q346 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 21295104 q20)
   have q347 := HeckeWeil.Money.payLeft _ _ _ q305 _ (HeckeWeil.Money.payLeft _ _ _ q62 _ q346)
   let q348 := HeckeWeil.Money.scale 96617978572633924760703499416249026224660152277409792 q48
   let q349 := q348 + HeckeWeil.Money.scale 0 q50 + (HeckeWeil.Money.scale 96617978572633924760703499416249026224660152277409792 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)))
   let q350 := q325 + (q349 + (HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 142606335 0)) + HeckeWeil.Money.scale 709836800 (Real.log (HeckeWeil.Money.NormLemma.qp 16 0)) + (HeckeWeil.Money.scale 7140958208
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q351 := HeckeWeil.Money.payLeft _ _ _ q350 _ (HeckeWeil.Money.payRight _ _ _ q213 _ q347)
   have q352 := HeckeWeil.Money.payLeaf 0 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   have q353 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q20) _ q352
   have q354 := HeckeWeil.Money.payLeft _ _ _ q305 _ (HeckeWeil.Money.payLeft _ _ _ q62 _ q353)
   have q355 := HeckeWeil.Money.payLeft _ _ _ q350 _ (HeckeWeil.Money.payRight _ _ _ q213 _ q354)
   have q356 := HeckeWeil.Money.payLeaf 48308989286316962380351749708124513112330076160000000 21295104 q29
   have q357 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 696898287454081973172991196020261297061887999692799999999999999999999999999999999999999999999999993934448189383153975012626906670212964440269101420752160
     (Real.log 1)) _ q356
   have q358 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48308989286316962380351749708124513112330076138704896
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 696898287454081973172991196020261297061887999692800000000000000000000000000000000000000000000000000069689828745408197317299119602026129706188808205713408
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q357
   let q359 := HeckeWeil.Money.scale 0 q20 + HeckeWeil.Money.scale 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   let q360 := q359 + q62 + q305
   have q361 := HeckeWeil.Money.payLeft _ _ _ q360 _ (HeckeWeil.Money.payRight _ _ _ q114 _ q358)
   have q362 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q355 (HeckeWeil.Money.payLeft _ _ _ q350 _ q361)
   let q364 := HeckeWeil.Money.scale 1 q11
   let q366 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q46)
   let q370 := HeckeWeil.Money.scale 100 q47 + HeckeWeil.Money.scale 100 q366
   let q371 := q97 + q364 + q370
   have q372 := HeckeWeil.Money.payScale 1 100 q371 (HeckeWeil.Money.scale 100 q10 + q364 + q370) q10 (@HeckeWeil.Money.payLeft 100 _ _ _ q10 (@HeckeWeil.Money.payLeft 100 q97 _ q364 q10 (@HeckeWeil.Money.payLeaf 0 100 q10)))
   have q373 := HeckeWeil.Money.payScale 1 1 q371 (q97 + HeckeWeil.Money.scale 2 q11 + q370) q11 (@HeckeWeil.Money.payLeft 1 _ _ q370 q11 (@HeckeWeil.Money.payRight 1 q364 _ q97 q11 (@HeckeWeil.Money.payLeaf 1 1 q11)))
   have q375 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 100 q366) _ (HeckeWeil.Money.payLeaf 0 100 q47)
   have q376 := HeckeWeil.Money.payRight _ _ _ (q97 + HeckeWeil.Money.scale 2 q11) _ q375
   have q377 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q47) _ (HeckeWeil.Money.payLeaf 100 100 q366)
   have q378 := HeckeWeil.Money.payRight _ _ _ (q97 + HeckeWeil.Money.scale 2 q11) _ q377
   have q381 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q10) _ (HeckeWeil.Money.payLeaf 1 1 q11)
   have q382 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 100 q10 + q364 + q370)
   have q387 := fun (q363 : q364 = HeckeWeil.Money.scale 100 q10) (q365 : q366 = q47) (q367 : q366 ≤ q10) (q368 : 0 < q47) => have q374 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q372 q373 (HeckeWeil.Money.flipEq _ _ q363) :);
     have q379 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q376 q378 (HeckeWeil.Money.flipEq _ _ q365) :); have q380 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q378 (@HeckeWeil.Money.payLeft 100 _ _ _ q10 (@HeckeWeil.Money.payLeft 100 q97 _ _ q10
     (@HeckeWeil.Money.payLeaf 0 100 q10))) q367 :); have q386 := (fun (q369 : q11 ≤ 0) => have q383 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q370 _ q381) q382 q369 :); have q384 := (HeckeWeil.Money.stepTL _ _ _
     (@HeckeWeil.Money.payLt 99 _ _ _ _ q47 (@HeckeWeil.Money.payZero 100 _) (@HeckeWeil.Money.payRight 100 _ q370 _ q47 q375) q368) q383 :); have q385 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q374 q379)
     (HeckeWeil.Money.stepLT _ _ _ q380 q384) :); (HeckeWeil.Money.crash _ q385 :) :); (HeckeWeil.Money.refuteLe _ _ q386 :)
   have q388 := HeckeWeil.Money.NormLemma.ticomm q46 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q389 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q390 := HeckeWeil.Money.DB.rpPos _ q46 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q391 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q46 q46
     (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q46)))
   have q392 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q9) q391
   have q393 := HeckeWeil.Money.Translate.yes _ _ q392 (Param.r_eq u.base)
   have q394 := HeckeWeil.Money.DB.logPosLe _ _ q390 (HeckeWeil.Money.flipEq _ _ q393)
   have q395 := HeckeWeil.Money.protectCut _ q387 (HeckeWeil.Money.DB.mulScale 99 0 q10) (HeckeWeil.Money.DB.rpLog _ _ _ q388 q389) q394 (HeckeWeil.Money.DB.mulPP _ _ q336 q343)
   have q396 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q395)
   have q397 := HeckeWeil.Money.stepLL _ _ _ q345 (HeckeWeil.Money.payLe _ _ _ _ _ _ q351 q362 q396)
   have q398 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q291 q307 q313) q397
   let q399 := HeckeWeil.Money.scale 48308989286316962380351749708124513112330076181295104 q29
   let q400 := HeckeWeil.Money.scale 696898287454081973172991196020261297061887999692799999999999999999999999999999999999999999999999993934448189383153975012626906670212964440269101420752160 (Real.log 1) + q399
   let q401 := q114 + (HeckeWeil.Money.scale 48308989286316962380351749708124513112330076138704896
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 696898287454081973172991196020261297061887999692800000000000000000000000000000000000000000000000000069689828745408197317299119602026129706188808205713408
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q400)
   have q402 := HeckeWeil.Money.payRight _ _ _ q401 _ (@HeckeWeil.Money.payLeft 709836800 _ _ q305 q24 (@HeckeWeil.Money.payRight 709836800 _ q62 q359 q24 (@HeckeWeil.Money.payLeft 709836800 _ _ q61 q24
     (HeckeWeil.Money.payLeaf 709836800 709836800 q24))))
   let q403 := HeckeWeil.Money.scale 709836800 q24
   let q404 := q403 + q61
   let q405 := q401 + (q359 + q404 + q305) + q350
   have q406 := HeckeWeil.Money.payScale 7098368 100 q405 (q401 + q360 + q350) q24 (HeckeWeil.Money.payLeft _ _ _ q350 _ q402)
   have q407 := HeckeWeil.Money.payRight _ _ _ q401 _ (@HeckeWeil.Money.payLeft 21295104 _ _ q305 q20 (@HeckeWeil.Money.payLeft 21295104 q359 q22 q404 q20 (@HeckeWeil.Money.payLeft 21295104 _ q21 _ q20
     (HeckeWeil.Money.payLeaf 0 21295104 q20))))
   let q408 := q22 + q404
   have q409 := HeckeWeil.Money.payScale 7098368 3 q405 (q401 + (q408 + q305) + q350) q20 (HeckeWeil.Money.payLeft _ _ _ q350 _ q407)
   have q410 := HeckeWeil.Money.payLe _ _ _ _ _ _ q406 q409 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.DB.rpQ q11 2 99 (@HeckeWeil.Money.relax _ q11 q395)))
   have q411 := HeckeWeil.Money.payRight _ _ _ q401 _ (@HeckeWeil.Money.payLeft 709836800 _ q408 q75 q23 (@HeckeWeil.Money.payRight 709836800 _ q404 q22 q23 (@HeckeWeil.Money.payRight 709836800 _ q61 q403 q23
     (HeckeWeil.Money.payLeaf 709836800 709836800 q23))))
   have q412 := HeckeWeil.Money.payRight _ _ _ q408 _ (@HeckeWeil.Money.payLeft 709836800 q8 _ q74 q7 (@HeckeWeil.Money.payRight 709836800 _ _ q5 q7 (@HeckeWeil.Money.payLeaf 709836800 709836800 q7)))
   have q413 := HeckeWeil.Money.payLeft _ _ _ q350 _ (HeckeWeil.Money.payRight _ _ _ q401 _ q412)
   have q414 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q350 _ q411) q413
   let q415 := q22 + (q403 + HeckeWeil.Money.scale 709836800 q23)
   have q416 := HeckeWeil.Money.payRight _ _ _ q415 _ (@HeckeWeil.Money.payRight 709836800 q74 _ q8 q15 (@HeckeWeil.Money.payLeft 709836800 q66 q16 q73 q15 (@HeckeWeil.Money.payLeaf 0 709836800 q15)))
   have q417 := HeckeWeil.Money.payLeft _ _ _ q350 _ (HeckeWeil.Money.payRight _ _ _ q401 _ q416)
   have q418 := HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 2 99) q395
   have q419 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q12) q418
   have q425 := fun (q420 : 0 < q36) (q421 : 0 ≤ q35) => have q424 := (fun (q422 : q4 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q421 q422) q420 :); (HeckeWeil.Money.refuteLe _ _ q424 :)
   have q426 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q34) (HeckeWeil.Money.DB.evenNN (ParamV.P u) 2000)
   have q431 := HeckeWeil.Money.payLeaf 8205713408 696898287454081973172991196020261297061887999692800000000000000000000000000000000000000000000000000069689828745408197317299119602026129706188800000000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q432 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48308989286316962380351749708124513112330076138704896
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q431
   have q433 := HeckeWeil.Money.payRight _ _ _ q114 _ (HeckeWeil.Money.payLeft _ _ _ q400 _ q432)
   let q434 := q415 + (q8 + (q16 + q73))
   have q435 := HeckeWeil.Money.payLeft _ _ _ q350 _ (HeckeWeil.Money.payLeft _ _ _ q434 _ q433)
   let q436 := HeckeWeil.Money.scale 48308989286316962380351749708124513112330076138704896
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8205713408 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q400
   let q437 := q114 + q436 + q434 + q350
   have q438 := HeckeWeil.Money.payScale 69689828745408197317299119602026129706188799969280000000000000000000000000000000000000000000000000006968982874540819731729911960202612970618880000000 10000 q437 (q401 + q434 + q350) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q435
   have q439 := HeckeWeil.Money.payLeft _ _ _ q434 _
     (@HeckeWeil.Money.payLeft 483089892863169623803517497081245131123300761387048960000000000000000000000000000000000000000000000048308989286316962380351749708124513112330076160000000 q114 _ q436 _
     (@HeckeWeil.Money.payLeft 483089892863169623803517497081245131123300761387048960000000000000000000000000000000000000000000000048308989286316962380351749708124513112330076160000000 _ _ q98 _
     (@HeckeWeil.Money.payLeaf 48308989286316962380351749708124513112330076160000000 483089892863169623803517497081245131123300761387048960000000000000000000000000000000000000000000000048308989286316962380351749708124513112330076160000000 _)))
   let q440 := HeckeWeil.Money.scale 483089892863169623803517497081245131123300761387048960000000000000000000000000000000000000000000000096617978572633924760703499416249026224660152320000000 1 + q98
   let q441 := q440 + q436 + q434
   let q442 := q441 + q350
   have q443 := HeckeWeil.Money.payScale 69689828745408197317299119602026129706188799969280000000000000000000000000000000000000000000000000006968982874540819731729911960202612970618880000000 6932 q437 q442 1
     (HeckeWeil.Money.payLeft _ _ _ q350 _ q439)
   have q444 := HeckeWeil.Money.payLt _ _ _ _ _ _ q438 q443 HeckeWeil.Money.LogConst.upper
   have q445 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7140958208 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q163
   have q446 := HeckeWeil.Money.payRight _ _ _ q325 _ (HeckeWeil.Money.payRight _ _ _ q349 _ q445)
   let q447 := q325 + (q349 + (HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 142606335 0)) + HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 16 0)) + (HeckeWeil.Money.scale 7140958208
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   let q448 := q441 + q447
   have q449 := HeckeWeil.Money.payScale 86650 4096 q448 q442 (Real.log (HeckeWeil.Money.NormLemma.qp 16 0)) (HeckeWeil.Money.payRight _ _ _ q441 _ q446)
   have q450 := HeckeWeil.Money.payLeaf 8205713408 1450780950 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q451 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48308989286316962380351749708124513112330076138704896
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q450
   have q452 := HeckeWeil.Money.payRight _ _ _ q440 _ (HeckeWeil.Money.payLeft _ _ _ q400 _ q451)
   have q453 := HeckeWeil.Money.payLeft _ _ _ q447 _ (HeckeWeil.Money.payLeft _ _ _ q434 _ q452)
   let q454 := HeckeWeil.Money.scale 48308989286316962380351749708124513112330076138704896
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 9656494358 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q400
   let q455 := q440 + q454 + q434
   have q456 := HeckeWeil.Money.payScale 86650 16743 q448 (q455 + q447) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q453
   have q457 := HeckeWeil.Money.LogConst.powBound 16 1 4096 16743 rfl
   have q458 := HeckeWeil.Money.stepTL _ _ _ q444 (HeckeWeil.Money.payLe _ _ _ _ _ _ q449 q456 q457)
   have q460 := HeckeWeil.Money.payRight _ _ _ (q348 + HeckeWeil.Money.scale 0 q50) _ q125
   have q461 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 142606335 0)) + HeckeWeil.Money.scale 354918400 (Real.log
     (HeckeWeil.Money.NormLemma.qp 16 0)) + (HeckeWeil.Money.scale 7140958208 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q460
   have q462 := HeckeWeil.Money.payRight _ _ _ q455 _ (HeckeWeil.Money.payRight _ _ _ q325 _ q461)
   have q463 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 48308989286316962380351749708124513112330076138704896 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _
     (HeckeWeil.Money.payRight _ _ _ q348 _ q316)
   have q464 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 142606335 0)) + HeckeWeil.Money.scale 354918400 (Real.log
     (HeckeWeil.Money.NormLemma.qp 16 0)) + (HeckeWeil.Money.scale 7140958208 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q463
   have q465 := HeckeWeil.Money.payRight _ _ _ q455 _ (HeckeWeil.Money.payRight _ _ _ q325 _ q464)
   have q466 := HeckeWeil.Money.payLe _ _ _ _ _ _ q462 q465 (@HeckeWeil.Money.DB.logPosLe _ q46 (@Real.exp_pos _) q342)
   let q467 := q348 + q51 + (HeckeWeil.Money.scale 48308989286316962380351749708124513112330076138704896 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 354918400 (Real.log
     (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 142606335 0)) + HeckeWeil.Money.scale 354918400 (Real.log
     (HeckeWeil.Money.NormLemma.qp 16 0)) + (HeckeWeil.Money.scale 7140958208 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q468 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 696898287454081973172991196020261297061887999692799999999999999999999999999999999999999999999999993837830210810520050251923407253963938215608949143342368 (Real.log
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q101
   have q469 := HeckeWeil.Money.payRight _ _ _ q38 _ (HeckeWeil.Money.payRight _ _ _ q220 _ q468)
   have q470 := HeckeWeil.Money.payRight _ _ _ q455 _ (HeckeWeil.Money.payLeft _ _ _ q467 _ q469)
   have q471 := HeckeWeil.Money.payLeft _ _ _ q434 _ (@HeckeWeil.Money.payLeft 1419673600000 q440 _ q454 q27 (@HeckeWeil.Money.payRight 1419673600000 q98 _ _ q27 (@HeckeWeil.Money.payRight 1419673600000 _ _ q97 q27
     (HeckeWeil.Money.payLeaf 0 1419673600000 q27))))
   let q472 := q38 + (q220 + (q43 + HeckeWeil.Money.scale 696898287454081973172991196020261297061887999692799999999999999999999999999999999999999999999999993837830210810520050251923407253963938215608949143342368 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + q467
   have q473 := HeckeWeil.Money.stepTL _ _ _ q390 (HeckeWeil.Money.flipEq _ _ q393)
   have q474 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 q473) q310
   have q475 := HeckeWeil.Money.payLe _ _ _ _ _ _ q470 (HeckeWeil.Money.payLeft _ _ _ q472 _ q471) q474
   have q476 := HeckeWeil.Money.payRight _ _ _ q415 _ (@HeckeWeil.Money.payRight 354918400 _ _ q8 q17 (@HeckeWeil.Money.payRight 354918400 q18 q73 q16 q17 (@HeckeWeil.Money.payLeaf 354918400 354918400 q17)))
   let q477 := q97 + HeckeWeil.Money.scale 1419673600000 q27
   let q478 := HeckeWeil.Money.scale 483089892863169623803517497081245131123300761387048960000000000000000000000000000000000000000000000096617978572633924760703499416249026224660152320000000 1 + q477
   let q479 := q478 + q454
   have q480 := HeckeWeil.Money.payLeft _ _ _ q472 _ (HeckeWeil.Money.payRight _ _ _ q479 _ q476)
   have q481 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 13599999999999999999999 0))) _ (HeckeWeil.Money.payLeaf 0 354918400 q40)
   have q482 := HeckeWeil.Money.payLeft _ _ _ (q43 + HeckeWeil.Money.scale 696898287454081973172991196020261297061887999692799999999999999999999999999999999999999999999999993837830210810520050251923407253963938215608949143342368 (Real.log
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q481
   have q483 := HeckeWeil.Money.payLeft _ _ _ q467 _ (HeckeWeil.Money.payRight _ _ _ q38 _ q482)
   let q484 := q415 + q19
   let q485 := q479 + q484
   have q487 := HeckeWeil.Money.payLeaf 0 696898287454081973172991196020261297061887999692799999999999999999999999999999999999999999999999993837830210810520050251923407253963938215608949143342368 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q488 := HeckeWeil.Money.payRight _ _ _ q42 _ (HeckeWeil.Money.payRight _ _ _ q43 _ q487)
   have q489 := HeckeWeil.Money.payLeft _ _ _ q467 _ (HeckeWeil.Money.payRight _ _ _ q38 _ q488)
   have q490 := HeckeWeil.Money.payLeaf 696898287454081973172991196020261297061887999692799999999999999999999999999999999999999999999999993934448189383153975012626906670212964440269101420752160 696898287454081973172991196020261297061887999692799999999999999999999999999999999999999999999999993837830210810520050251923407253963938215608949143342368
     (Real.log 1)
   have q491 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48308989286316962380351749708124513112330076138704896
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 9656494358 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
     (HeckeWeil.Money.payLeft _ _ _ q399 _ q490)
   have q492 := HeckeWeil.Money.payLeft _ _ _ q484 _ (HeckeWeil.Money.payRight _ _ _ q478 _ q491)
   let q493 := q38 + (q42 + (q43 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))))
   have q494 := HeckeWeil.Money.payLeft _ _ _ (q493 + q467) _ q492
   have q495 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q504 := fun (q496 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q497 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q499 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _ (@HeckeWeil.Money.payLeft 21264308 _ _ _ _
     (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) q496 :);
     have q500 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _ (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@HeckeWeil.Money.payScale 3069 6932 _ _ _
     (@HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21274308 _))) q497 :); have q503 := (fun (q498 : 1 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) => have q501 := (HeckeWeil.Money.stepTL _ _ _ q500
     (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 21274308 10000 _)) (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 10000 _)) q498) :);
     (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q499 q501) :) :); (HeckeWeil.Money.refuteLe _ _ q503 :)
   have q505 := HeckeWeil.Money.protectCut _ q504 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q506 := HeckeWeil.Money.Bridge.cmpLt _ _ _ q495 _ _ _ (HeckeWeil.Money.Bridge.right 1) q336 q505
   have q507 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q485 _ q489) q494 q506
   have q509 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 48308989286316962380351749708124513112330076138704896 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _
     (HeckeWeil.Money.payLeft _ _ _ q51 _ q321)
   have q510 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 142606335 0)) + HeckeWeil.Money.scale 354918400 (Real.log
     (HeckeWeil.Money.NormLemma.qp 16 0)) + (HeckeWeil.Money.scale 7140958208 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q509
   have q511 := HeckeWeil.Money.payRight _ _ _ (q478 + (HeckeWeil.Money.scale 48308989286316962380351749708124513112330076138704896
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 9656494358 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999385599999999999999999999999999999999999999999999999987772278400193674025264550313924176902655878050564094528
     (Real.log 1) + q399)) + q484) _ (HeckeWeil.Money.payRight _ _ _ q493 _ q510)
   have q512 := HeckeWeil.Money.payLeaf 48308989286316962380351749708124513112330076181295104 48308989286316962380351749708124513112330076138704896 q29
   have q513 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999385599999999999999999999999999999999999999999999999987772278400193674025264550313924176902655878050564094528
     (Real.log 1)) _ q512
   have q514 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48308989286316962380351749708124513112330076138704896
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 9656494358 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q513
   have q515 := HeckeWeil.Money.payLeft _ _ _ q484 _ (HeckeWeil.Money.payRight _ _ _ q478 _ q514)
   let q516 := q53 + (HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 142606335 0)) + HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 16 0)) + (HeckeWeil.Money.scale 7140958208 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q517 := q493 + q516
   have q521 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q366) _ (HeckeWeil.Money.payLeaf 0 1 q47)
   have q522 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q10) _ q521
   have q523 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q47) _ (HeckeWeil.Money.payLeaf 1 1 q366)
   have q524 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q10) _ q523
   have q529 := fun (q518 : q366 = q47) (q519 : q366 ≤ q10) => have q525 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q522 q524 (HeckeWeil.Money.flipEq _ _ q518) :); have q528 := (fun (q520 : q10 < q47) =>
     have q526 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q366 q10 q524 (@HeckeWeil.Money.payLeft 1 _ _ _ q10 (@HeckeWeil.Money.payLeaf 1 1 q10)) q519) (@HeckeWeil.Money.payLt 0 _ _ _ q10 q47
     (@HeckeWeil.Money.payLeft 1 _ _ _ q10 (@HeckeWeil.Money.payLeaf 1 1 q10)) q522 q520) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q525 q526) :) :); (HeckeWeil.Money.refuteLt _ _ q528 :)
   have q530 := HeckeWeil.Money.protectCut _ q529 (HeckeWeil.Money.DB.rpLog _ _ _ q388 q389) q394
   have q531 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q47) _ _ _ (HeckeWeil.Money.Bridge.right q10) (HeckeWeil.Money.DB.mulPP _ _ q336 q343) q530
   have q532 := HeckeWeil.Money.payLe _ _ _ _ _ _ q511 (HeckeWeil.Money.payLeft _ _ _ q517 _ q515) q531
   have q533 := HeckeWeil.Money.payLeaf 696898287454081973172991196020261297061887999692799999999999999999999999999999999999999999999999993886139200096837012632275156962088451327939025282047264 696898287454081973172991196020261297061887999692799999999999999999999999999999999999999999999999993886139200096837012632275156962088451327939025282047264
     (Real.log 1)
   have q534 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 96617978572633924760703499416249026224660152320000000 q29) _ q533
   have q535 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48308989286316962380351749708124513112330076138704896
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 9656494358 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q534
   have q536 := HeckeWeil.Money.payLeft _ _ _ q484 _ (HeckeWeil.Money.payRight _ _ _ q478 _ q535)
   let q537 := HeckeWeil.Money.scale 696898287454081973172991196020261297061887999692799999999999999999999999999999999999999999999999993886139200096837012632275156962088451327939025282047264
     (Real.log 1) + HeckeWeil.Money.scale 96617978572633924760703499416249026224660152320000000 q29
   have q538 := HeckeWeil.Money.payLeaf 9656494358 696898287454081973172991196020261297061887999692799999999999999999999999999999999999999999999999993886139200096837012632275156962088451327939025282047264 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q539 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48308989286316962380351749708124513112330076138704896
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q538
   have q540 := HeckeWeil.Money.payRight _ _ _ q478 _ (HeckeWeil.Money.payLeft _ _ _ q537 _ q539)
   have q541 := HeckeWeil.Money.payLeft _ _ _ q517 _ (HeckeWeil.Money.payLeft _ _ _ q484 _ q540)
   let q542 := q478 + (HeckeWeil.Money.scale 48308989286316962380351749708124513112330076138704896
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 696898287454081973172991196020261297061887999692799999999999999999999999999999999999999999999999993886139200096837012632275156962088451327939034938541622
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q537) + q484
   have q543 := HeckeWeil.Money.payScale 696898287454081973172991196020261297061887999692799999999999999999999999999999999999999999999999993886139200096837012632275156962088451327939025282047264 1
     (q478 + (HeckeWeil.Money.scale 48308989286316962380351749708124513112330076138704896
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 9656494358 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + q537) + q484 + q517) (q542 + q517) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q541
   have q544 := HeckeWeil.Money.payLeaf 0 696898287454081973172991196020261297061887999692799999999999999999999999999999999999999999999999993886139200096837012632275156962088451327939025282047264 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q545 := HeckeWeil.Money.payRight _ _ _ q42 _ (HeckeWeil.Money.payRight _ _ _ q43 _ q544)
   have q546 := HeckeWeil.Money.payLeft _ _ _ q516 _ (HeckeWeil.Money.payRight _ _ _ q38 _ q545)
   have q547 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q543 (HeckeWeil.Money.payRight _ _ _ q542 _ q546)
   have q553 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 13385692 5000 1)
   have q557 := fun (q548 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q549 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q551 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _ (@HeckeWeil.Money.payLeft 13390692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) q548 :); have q552 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 1931 10000 _ _ _ (@HeckeWeil.Money.payRight 19310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@HeckeWeil.Money.payScale 1931 6932 _ _ _ (@HeckeWeil.Money.payLeft 13385692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 13385692 _))) q549 :); have q556 := (fun (q550 : HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) => have q554 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 5000 2 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 10000 _))) q553 q550 :); have q555 := (HeckeWeil.Money.stepTT _ _ _ q551 (HeckeWeil.Money.stepTL _ _ _ q552 q554) :);
     (HeckeWeil.Money.crash _ q555 :) :); (HeckeWeil.Money.refuteLe _ _ q556 :)
   have q558 := HeckeWeil.Money.protectCut _ q557 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q559 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q495 1) HeckeWeil.Money.DB.onePos q558
   have q560 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q517 _ q536) q547 q559
   let q561 := HeckeWeil.Money.scale 483089892863169623803517497081245131123300761387048960000000000000000000000000000000000000000000000048308989286316962380351749708124513112330076160000000 1 + q477
   have q562 := HeckeWeil.Money.payLeaf 48308989286316962380351749708124513112330076160000000 48308989286316962380351749708124513112330076160000000 q29
   have q563 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 696898287454081973172991196020261297061887999692799999999999999999999999999999999999999999999999993886139200096837012632275156962088451327939025282047264
     (Real.log 1)) _ q562
   have q564 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48308989286316962380351749708124513112330076138704896
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 696898287454081973172991196020261297061887999692800000000000000000000000000000000000000000000000000069689828745408197317299119602026129706188783418541622
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q563
   have q565 := HeckeWeil.Money.payLeft _ _ _ q484 _ (HeckeWeil.Money.payRight _ _ _ q561 _ q564)
   let q566 := q45 + q516
   have q567 := HeckeWeil.Money.payLeaf 483089892863169623803517497081245131123300761387048960000000000000000000000000000000000000000000000048308989286316962380351749708124513112330076160000000 48308989286316962380351749708124513112330076160000000 1
   have q568 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 48308989286316962380351749708124513112330076138704896
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 696898287454081973172991196020261297061887999692800000000000000000000000000000000000000000000000000069689828745408197317299119602026129706188783418541622
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q537) _ (HeckeWeil.Money.payLeft _ _ _ q477 _ q567)
   have q569 := HeckeWeil.Money.payLeft _ _ _ q566 _ (HeckeWeil.Money.payLeft _ _ _ q484 _ q568)
   have q570 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q566 _ q565) q569
   have q571 := HeckeWeil.Money.payLeaf 696898287454081973172991196020261297061887999692799999999999999999999999999999999999999999999999993886139200096837012632275156962088451327939034938541622 6183550628648571184685023962639937678378249748480000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q572 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48308989286316962380351749708124513112330076138704896
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q571
   have q573 := HeckeWeil.Money.payRight _ _ _ q478 _ (HeckeWeil.Money.payLeft _ _ _ q537 _ q572)
   have q574 := HeckeWeil.Money.payLeft _ _ _ q566 _ (HeckeWeil.Money.payLeft _ _ _ q484 _ q573)
   let q575 := q542 + q566
   have q576 := HeckeWeil.Money.payScale 48308989286316962380351749708124513112330076160000000 128 q575 (q478 + (HeckeWeil.Money.scale 48308989286316962380351749708124513112330076138704896
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 696898287454081973172991196020261297061887999692800000000000000000000000000000000000000000000000000069689828745408197317299119602026129706188783418541622
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q537) + q484 + q566) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q574
   have q577 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q570 (HeckeWeil.Money.payNeg _ _ _ _ q576)
   let q578 := HeckeWeil.Money.scale 48308989286316962380351749708124513112330076138704896
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 696898287454081973172991196020261297061887999692800000000000000000000000000000000000000000000000000069689828745408197317299119602026129706188783418541622
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q31
   have q579 := HeckeWeil.Money.payScale 141967360000000 340282366920938463463374607431768211456 (q561 + q578 + q484 + q566) q575 (q29 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) q577
   have q580 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1419673600000 q27) _ (HeckeWeil.Money.payLeaf 0 141967360000000 q10)
   have q581 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 483089892863169623803517497081245131123300761387048960000000000000000000000000000000000000000000000048308989286316962380351749708124513112330076160000000 1) _ q580
   have q582 := HeckeWeil.Money.payLeft _ _ _ q484 _ (HeckeWeil.Money.payLeft _ _ _ q578 _ q581)
   have q587 := fun (q583 : 0 < q11) => have q586 := (fun (q584 : q10 ≤ 0) => have q585 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q10) q584 :); (HeckeWeil.Money.absurdLe _ _ q585 q583 :) :);
     (HeckeWeil.Money.refuteLe _ _ q586 :)
   have q588 := HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right q10) 128 (HeckeWeil.Money.protectCut _ q587 q395)
   have q589 := HeckeWeil.Money.payLe _ _ _ _ _ _ q579 (HeckeWeil.Money.payLeft _ _ _ q566 _ q582) q588
   have q590 := HeckeWeil.Money.payLeaf 3570479104 3570479104 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q591 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q590
   have q592 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 142606335 0)) + HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 16 0))) _ q591
   have q593 := HeckeWeil.Money.payRight _ _ _ q45 _ (HeckeWeil.Money.payRight _ _ _ q53 _ q592)
   let q594 := q28 + q578 + q484
   let q595 := q594 + q55
   have q596 := HeckeWeil.Money.payScale 871699 4096 q595 (q594 + q566) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q594 _ q593)
   have q597 := HeckeWeil.Money.payLeaf 696898287454081973172991196020261297061887999692800000000000000000000000000000000000000000000000000069689828745408197317299119602026129706188783418541622 16581458378 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q598 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48308989286316962380351749708124513112330076138704896
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q597
   have q599 := HeckeWeil.Money.payRight _ _ _ q28 _ (HeckeWeil.Money.payLeft _ _ _ q31 _ q598)
   have q600 := HeckeWeil.Money.payLeft _ _ _ q55 _ (HeckeWeil.Money.payLeft _ _ _ q484 _ q599)
   have q601 := HeckeWeil.Money.payScale 871699 19022 q595 (q33 + q484 + q55) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q600
   have q602 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
   have q603 := HeckeWeil.Money.stepLL _ _ _ q589 (HeckeWeil.Money.payLe _ _ _ _ _ _ q596 q601 q602)
   have q604 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepLT _ _ _ q532 q560) q603
   have q607 := fun (q1 : (¬ParamV.P u * ((2 * C0 - (-(2 * C0) - r0)) * (2 * (q3 / ParamV.P u ^ (2 * A)))) ≤ mist c ^ 2 :)) => have q284 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q283 q1) :);
     have q285 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.DB.evenNN q14 1) q284 :); have q286 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q285) :); have q298 := (HeckeWeil.Money.DB.mulLogP _ _
     (HeckeWeil.Money.protectCut _ q297 q285) :); have q299 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q214 _ q225) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q287 q291) (HeckeWeil.Money.weakenEq _ _ q298) :);
     have q300 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q215 q226 q286) q299 :); have q301 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q200 q210) q300 :);
     have q302 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q83 q129) (HeckeWeil.Money.stepLL _ _ _ q179 q301) :); have q427 := (HeckeWeil.Money.protectCut _ q425 (HeckeWeil.Money.protectCut _ q297 q285) q426 :);
     have q428 := (HeckeWeil.Money.DB.mulPP _ _ q419 (HeckeWeil.Money.DB.sqrtP _ q427) :); have q429 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q428) :); have q430 := (HeckeWeil.Money.stepLL _ _ _ q410
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q414 q417 q429) :); have q459 := (HeckeWeil.Money.stepLT _ _ _ q398 (HeckeWeil.Money.stepLT _ _ _ q430 q458) :); have q486 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q480
     (HeckeWeil.Money.payRight _ _ _ q485 _ q483) (@HeckeWeil.Money.DB.logPosLt _ q39 (@HeckeWeil.Money.DB.evenPos q14 2 q428) q284) :); have q508 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q466 q475)
     (HeckeWeil.Money.stepTT _ _ _ q486 q507) :); have q605 := (HeckeWeil.Money.stepTT _ _ _ q459 (HeckeWeil.Money.stepTT _ _ _ q508 q604) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q302 q605) :)
   exact Classical.byContradiction q607)

/-- Through translation: on the charged screen,
the start-of-path operators give nearby flags. -/
lemma splice (fine : u.P ^ (100*A) ≤ N) (sp : c.Splice w J s m T X) :
    dist (iris (c.printFlag N T Z)) (iris (c.printFlag N X Z)) ≤ 5 * c.mist := by
  obtain ⟨V,U,G,v,p,q,transit⟩ := sp
  have fa := p.start.fresh h.fresh_work
  have fb := q.start.fresh h.fresh_work
  let a := iris (cadd (c.printFlag N T Z) R)
  let b := iris (cadd (c.printFlag N X Z) R)
  have ca : InCap (-(2*C0) - r0) (2*C0) a := by
    apply c.iris_cap m
    rw [← p.start.unwarp_load N]
    exact h.cap_load.unwarp _
  have reach : dist (warp (see G) (warp (see V) a)) (iris Ω) ≤ 3 * c.mist := by
    refine (dist_triangle4 _ (warp (see V) (warp (see U) a)) (warp (see V) (iris Ω)) _).trans ?_
    rw [dist_warp (see V)]
    exact (add_le_add (add_le_add (transit.dist_bound v.turn p.turn q.turn ca)
      (h.leg p)) (v.motion fine h.fresh_work)).trans_eq (by ring)
  refine (c.iris_cancel w N m fa fb).ge.trans ?_
  refine (dist_triangle_left a b (warp (see V) a)).trans ?_
  have near : dist (warp (see V) a) b ≤ 3 * c.mist + c.mist := by
    rw [← dist_warp (see G)]
    exact (dist_triangle_right _ _ _).trans (add_le_add reach (h.leg q))
  exact (add_le_add (v.motion fine fa) near).trans_eq (by ring)

end Primer
end OAI.NumberTheory.ShaFiniteness.Activation.SceneV
