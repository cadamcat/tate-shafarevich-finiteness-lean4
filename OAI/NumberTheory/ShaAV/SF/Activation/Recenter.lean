-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Activation.Operator
public import OAI.NumberTheory.ShaAV.SF.Activation.Day
import OAI.NumberTheory.ShaFiniteness.Cross.Reference
import OAI.NumberTheory.ShaFiniteness.Activation.Perturb
import OAI.NumberTheory.ShaFiniteness.Activation.Parallax
import OAI.NumberTheory.ShaAV.SF.Activation.Bandwidth

/- Modified from ShaFiniteness.Activation.Recenter; see also credits in ShaFiniteness. -/

/-!
# Motion of probe offsets under re-centering

On the charged bar, a re-centering fixes every probe-fresh
input, and moves offsets little via the approximate band bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation.SceneV

open OAI.NumberTheory.RankCircuits EC Jets ParamV Stage OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)
variable (w : WorkshopV d (scale c.q)) (N : ℕ) [NeZero N]
variable (m : FinEmb d.K d.arena.p)

local notation "iris" => Board.Eye.iris (c.day m)
local notation "see" => Board.Eye.see (c.day m)
local notation "R" => c.offset w N

/-- Convenient scale for small distances on the charged bar. -/
def mist : ℝ := √(scale c.q * u.P) / u.L ^ (0.03:ℝ)

lemma day_rate :
    rate (F (c.day m).bar.Cut) = u.P * (actSlot c.q).width := by
  rw [rate_F, (c.day m).grade.total_eq]
  exact congrArg (u.P * ·) c.vol

lemma iris_cap {a b} {x : c.Flag} (hx : InCap a b x) : InCap a b (iris x) :=
  Cross.Run.push_cap (c.day m).grade.toPush hx

structure Translation (V : d.script.Bop) : Prop where
  ok (σ) : TranslateV w (d.script.emb m σ) (V σ)

namespace Translation

variable {c w m} {V : d.script.Bop} (h : c.Translation w m V)
include h

lemma pure : V.Pure := fun σ => (h.ok σ).pure

lemma turn : (c.day m).Turn V :=
  (c.day m).turn (fun σ => (h.ok σ).rat) (h.pure.safe _)
    (fun σ => Op.Supported.mono (h.ok σ).inv_pure
      (Set.singleton_subset_iff.mpr c.l.safe.one_mem))
    (fun σ => (h.ok σ).unit) (fun σ => (h.ok σ).here)

lemma fixes {x : c.Flag} (hx : ∀ t, c.P.Fresh w.probe (cut x t)) :
    warp (see V) (iris x) = iris x := by
  refine warp_eq fun t => ?_
  rw [(c.day m).cut_iris]
  exact (c.day m).map_trace_le h.turn.valid
    (hx t h.turn.valid.rat h.pure (fun σ => (h.ok σ).onPort))

variable {N}

lemma motion_offset (fine : u.P ^ (100*A) ≤ N) :
    dist (warp (see V) (iris R)) (iris R) ≤ c.mist := by
  have cap := c.iris_cap m (c.cap_offset w N)
  have leak (t) : gap (cut (warp (see V) (iris R)) t) (cut (iris R) (t - 1 / u.L)) ≤ 0 := by
    rw [cut_warp h.turn.bijective]
    apply le_of_eq
    apply gap_of_le
    refine (c.day m).map_iris_flag h.turn.valid (fun σ => ?_) t
    obtain ⟨Q,_,_,d,k⟩ := (h.ok σ).narrow
    exact ⟨Q,d, fun x y g e => w.band_tilt fine (k x y g e)⟩
  refine le_of_sq_le_sq ?_ (by (set_option backward.isDefEq.respectTransparency false in
                                rename_i qi1 qi2 _
                                let q2 := Real.log (Nat.cast (Param.r u.base))
                                let q3 := HeckeWeil.Money.NormLemma.qp 99 0 * q2
                                let q4 := HeckeWeil.Money.scale 1 q3
                                let q5 : ℝ := Nat.cast u.base.t
                                let q6 := HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5) + HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5))
                                let q7 := HeckeWeil.Money.scale 0 q2 + q4 + q6
                                have q8 := HeckeWeil.Money.payScale 1 100 q7 (HeckeWeil.Money.scale 100 q2 + q4 + q6) q2 (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 100 _)))
                                have q9 := HeckeWeil.Money.payScale 1 1 q7 (HeckeWeil.Money.scale 0 q2 + HeckeWeil.Money.scale 2 q3 + q6) q3 (@HeckeWeil.Money.payLeft 1 _ _ q6 q3 (@HeckeWeil.Money.payRight 1 q4 _ _ q3
                                  (@HeckeWeil.Money.payLeaf 1 1 q3)))
                                have q10 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulScale 99 0 q2)
                                have q11 := HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.rpLog _ q5 _ (@HeckeWeil.Money.NormLemma.ticomm q5 _) (@HeckeWeil.Money.relax _ _ (@HeckeWeil.Money.NormLemma.qp_pos 1 0)))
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
                                have q30 := fun (q25 : q26 < 0) => have q29 := (fun (q27 : 0 ≤ q3) => have q28 := (HeckeWeil.Money.DB.rpNN _ (HeckeWeil.Money.NormLemma.qp 2 99) q27 :); (HeckeWeil.Money.absurdLe _ _ q28 q25 :) :);
                                  (HeckeWeil.Money.refuteLe _ _ q29 :)
                                let q32 := q26⁻¹
                                have q36 := fun (q31 : q32 < 0) => have q35 := (fun (q33 : 0 ≤ q26) => have q34 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q26) q33 :); (HeckeWeil.Money.absurdLe _ _ q34 q31 :) :);
                                  (HeckeWeil.Money.refuteLe _ _ q35 :)
                                let q38 := ParamV.P u * scale c.q
                                have q43 := fun (q37 : q32 * √q38 < 0) (q39 : 0 ≤ √q38) => have q42 := (fun (q40 : 0 ≤ q32) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.DB.mulNN q32 _ q40 q39) q37 :);
                                  (HeckeWeil.Money.refuteLe _ _ q42 :)
                                have q44 := HeckeWeil.Money.NormLemma.ticomm (scale c.q) (ParamV.P u)
                                have q45 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                have q46 := HeckeWeil.Money.Translate.rdiv (Nat.cast 3) ((10 ^ 2 : ℝ) :)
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
                                have q66 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5) + HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5)) :) _ q65
                                have q67 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 100 q2 + q4 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5) + HeckeWeil.Money.scale 100 (Real.log
                                  (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5))) :)
                                have q76 := fun (q68 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q69 : HeckeWeil.Money.scale 10000 (Real.log
                                  (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q71 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                  (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q68 :);
                                  have q72 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                                  (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q69 :); have q75 := (fun (q70 : Real.log
                                  (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q73 := (HeckeWeil.Money.stepTL _ _ _ q72 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                  (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q70) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q71 q73) :) :); (HeckeWeil.Money.refuteLe _ _ q75 :)
                                have q77 := HeckeWeil.Money.protectCut _ q76 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                have q78 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9)
                                  (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                  (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                have q79 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q78
                                have q80 := HeckeWeil.Money.NormLemma.tr _ _ _ q79 (@HeckeWeil.Money.NormLemma.ti1' _)
                                have q81 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q80
                                have q82 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q81) (HeckeWeil.Money.NormLemma.rr q5)
                                have q83 := HeckeWeil.Money.Translate.yes _ _ q82 (Param.t_big u.base)
                                have q84 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q83
                                have q85 := HeckeWeil.Money.payZero 100 (HeckeWeil.Money.scale 100 q2 + q4 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5) + HeckeWeil.Money.scale 100 (Real.log
                                  (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5))) :)
                                have q86 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q2 + q4) _ q13
                                have q87 := HeckeWeil.Money.payLt _ _ _ _ _ _ q85 q86 (HeckeWeil.Money.DB.mulPP _ _ q77 q84)
                                have q90 := fun (q1 : ¬0 ≤ mist c) => have q62 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q61 q1) :); have q63 := (HeckeWeil.Money.protectCut _ q43 q62 (Real.sqrt_nonneg q38) :);
                                  have q64 := (HeckeWeil.Money.protectCut _ q30 (HeckeWeil.Money.protectCut _ q36 q63) :); have q88 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q66 q67 q64) q87 :);
                                  have q89 := (HeckeWeil.Money.stepLT _ _ _ q18 (HeckeWeil.Money.stepLT _ _ _ q24 q88) :); (HeckeWeil.Money.crash _ q89 :)
                                exact Classical.byContradiction q90))
  refine (Arch.dist_sq_of_leakage (by (set_option backward.isDefEq.respectTransparency false in
                                       have q6 := fun (q2 : 0 < -HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0) => have q5 := (fun (q3 : 0 ≤ HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0) => HeckeWeil.Money.absurdLe _ _
                                         (HeckeWeil.Money.DB.negGe _ q3) q2 :); (HeckeWeil.Money.refuteLe _ _ q5 :)
                                       have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                       have q8 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
                                       have q9 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
                                       have q10 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
                                       have q11 := HeckeWeil.Money.NormLemma.tr _ _ _ q8 (HeckeWeil.Money.NormLemma.tr _ _ _ q9 q10)
                                       have q12 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q11
                                       have q13 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q12
                                       have q14 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                                       have q15 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q13 q14)
                                       have q16 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 63) q15
                                       have q17 := HeckeWeil.Money.NormLemma.qp_mul 63 0 99999999999999999999 0 6399999999999999999999 0 rfl
                                       have q18 := HeckeWeil.Money.NormLemma.co Neg.neg _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q16 q17)
                                       have q19 := HeckeWeil.Money.Translate.r_le (-r0) _ _ _ q18 (HeckeWeil.Money.NormLemma.rr 0)
                                       have q21 := HeckeWeil.Money.NormLemma.qp_pos 6399999999999999999999 0
                                       have q23 := fun (q1 : ¬-r0 ≤ 0) => have q20 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q19 q1) :);
                                         (HeckeWeil.Money.badPair _ _ (HeckeWeil.Money.protectCut _ q6 q20) (HeckeWeil.Money.relax _ _ q21) :)
                                       exact Classical.byContradiction q23)) (cap.warp _) cap
    (by simp) (by (set_option backward.isDefEq.respectTransparency false in
                   let q2 := Real.log (Nat.cast (Param.r u.base))
                   let q3 := HeckeWeil.Money.NormLemma.qp 99 0 * q2
                   let q4 := HeckeWeil.Money.scale 1 q3
                   let q5 : ℝ := Nat.cast u.base.t
                   let q6 := HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5) + HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5))
                   let q7 := HeckeWeil.Money.scale 0 q2 + q4 + q6
                   have q8 := HeckeWeil.Money.payScale 1 100 q7 (HeckeWeil.Money.scale 100 q2 + q4 + q6) q2 (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 100 _)))
                   have q9 := HeckeWeil.Money.payScale 1 1 q7 (HeckeWeil.Money.scale 0 q2 + HeckeWeil.Money.scale 2 q3 + q6) q3 (@HeckeWeil.Money.payLeft 1 _ _ q6 q3 (@HeckeWeil.Money.payRight 1 q4 _ _ q3 (@HeckeWeil.Money.payLeaf 1 1 q3)))
                   have q10 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulScale 99 0 q2)
                   have q11 := HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.rpLog _ q5 _ (@HeckeWeil.Money.NormLemma.ticomm q5 _) (@HeckeWeil.Money.relax _ _ (@HeckeWeil.Money.NormLemma.qp_pos 1 0)))
                   have q12 := HeckeWeil.Money.payLeaf 0 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5)
                   have q13 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5)) :) _ q12
                   have q14 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q2 + HeckeWeil.Money.scale 2 q3) _ q13
                   have q15 := HeckeWeil.Money.payLeaf 100 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5) :)
                   have q16 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5)) _ q15
                   have q17 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q2 + HeckeWeil.Money.scale 2 q3) _ q16
                   have q18 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q8 q9 q10) (HeckeWeil.Money.payLe _ _ _ _ _ _ q14 q17 q11)
                   have q23 := fun (q19 : q3⁻¹ < 0) => have q22 := (fun (q20 : 0 ≤ q3) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.DB.Same.nn q3 _ (@HeckeWeil.Money.DB.invSame q3) q20) q19 :); (HeckeWeil.Money.refuteLe _ _ q22 :)
                   have q24 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q3 (@HeckeWeil.Money.NormLemma.co₂ _ q2 q2 _ _ (@HeckeWeil.Money.NormLemma.rr q2) (@HeckeWeil.Money.NormLemma.qp_nat 99))
                     (@HeckeWeil.Money.NormLemma.ticomm q2 _))
                   have q25 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q24
                   have q26 := HeckeWeil.Money.NormLemma.tr _ _ _ q25 (@HeckeWeil.Money.NormLemma.ti1' _)
                   have q27 := HeckeWeil.Money.NormLemma.tr _ (1 * (q2 * 100)⁻¹) _ (HeckeWeil.Money.Translate.rdiv 1 (L u)) q26
                   have q28 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) q27
                   have q30 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q2) _ (HeckeWeil.Money.payLeaf 1 1 q3)
                   have q31 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5) + HeckeWeil.Money.scale 200 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5)) :) _ q30
                   have q32 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 0 q2 + q4 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5) + HeckeWeil.Money.scale 200 (Real.log
                     (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5))) :)
                   have q34 := HeckeWeil.Money.DB.rpPos _ q5 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                   have q35 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                   have q36 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q5 q5
                     (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q5)))
                   have q37 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q35 q36) (Param.r_eq u.base)
                   have q38 := HeckeWeil.Money.DB.logPosLe _ _ q34 (HeckeWeil.Money.flipEq _ _ q37)
                   have q39 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 100 _ _ _ _ q16) (@HeckeWeil.Money.payLeft 100 _ _ _ q2 (@HeckeWeil.Money.payLeft 100 _ _ q4 q2 (@HeckeWeil.Money.payLeaf 0 100 q2))) q38
                   have q48 := fun (q40 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q41 : HeckeWeil.Money.scale 10000 (Real.log
                     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q43 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                     (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q40 :);
                     have q44 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                     (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q41 :); have q47 := (fun (q42 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
                     have q45 := (HeckeWeil.Money.stepTL _ _ _ q44 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q42) :);
                     (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q43 q45) :) :); (HeckeWeil.Money.refuteLe _ _ q47 :)
                   have q49 := HeckeWeil.Money.protectCut _ q48 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                   have q50 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                   have q51 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                   have q52 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q51
                   have q53 := HeckeWeil.Money.NormLemma.tr _ _ _ q52 (@HeckeWeil.Money.NormLemma.ti1' _)
                   have q54 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q53
                   have q55 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q54) (HeckeWeil.Money.NormLemma.rr q5)
                   have q56 := HeckeWeil.Money.Translate.yes _ _ q55 (Param.t_big u.base)
                   have q57 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q56
                   have q58 := HeckeWeil.Money.payZero 100 (HeckeWeil.Money.scale 100 q2 + q4 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5) + HeckeWeil.Money.scale 100 (Real.log
                     (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5))) :)
                   have q59 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q2 + q4) _ q13
                   have q60 := HeckeWeil.Money.payLt _ _ _ _ _ _ q58 q59 (HeckeWeil.Money.DB.mulPP _ _ q49 q57)
                   have q63 := fun (q1 : ¬0 ≤ 1 / L u) => have q29 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q28 q1) :); have q33 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q31 q32
                     (HeckeWeil.Money.protectCut _ q23 q29) :); have q61 := (HeckeWeil.Money.stepTT _ _ _ q33 (HeckeWeil.Money.stepLT _ _ _ q39 q60) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q18 q61) :)
                   exact Classical.byContradiction q63)) leak).trans ?_
  rw [c.day_rate, actSlot_width, mul_zero, zero_add]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := scale c.q
   let q4 := q3 * ParamV.P u
   let q5 := HeckeWeil.Money.scale 256000000 (Real.log q4)
   let q6 := √q4
   let q7 := Real.log q6
   let q8 := q5 + HeckeWeil.Money.scale 512000000 q7
   let q9 : ℝ := Nat.cast (Param.r u.base)
   let q10 := Real.log q9
   let q11 := HeckeWeil.Money.NormLemma.qp 99 0 * q10
   let q12 := q11 ^ HeckeWeil.Money.NormLemma.qp 2 99
   let q13 := q12⁻¹
   let q14 := q13 * q6
   let q15 := Real.log q14
   let q16 := HeckeWeil.Money.scale 512000000 q15
   let q17 := Real.log (q14 ^ 2)
   let q18 := HeckeWeil.Money.scale 256000000 q17
   let q19 := q8 + (q16 + q18)
   let q20 := Real.log q13
   let q21 := Real.log q12
   have q22 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 512000000 q20) _ (HeckeWeil.Money.payLeaf 512000000 512000000 q21)
   have q23 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q22
   let q24 := HeckeWeil.Money.scale 240640000 (Real.log q10)
   let q25 := Real.log q11
   let q26 := HeckeWeil.Money.scale 256000000 q25
   let q27 := HeckeWeil.Money.scale 1280000000 (Real.log 1) + (q24 + q26)
   let q28 := HeckeWeil.Money.scale 16681164799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919125791707316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883332552410000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q27
   have q29 := HeckeWeil.Money.payRight _ _ _ q28 _ (HeckeWeil.Money.payLeft _ _ _ q19 _ q23)
   let q30 := q11⁻¹
   let q31 := Real.log q30
   let q32 := HeckeWeil.Money.scale 256000000 q31
   let q33 := q30 * q4
   let q34 := HeckeWeil.Money.scale 256000000 (Real.log q33)
   let q35 := HeckeWeil.Money.NormLemma.qp 1279999999999999999999 0 * q33
   let q36 := Real.log q35
   let q37 := q34 + HeckeWeil.Money.scale 256000000 q36
   let q38 := q32 + q37
   let q39 : ℝ := Nat.cast u.base.t
   let q40 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q39
   let q41 := Real.log q40
   let q42 := Real.log q39
   let q43 := HeckeWeil.Money.scale 240640000 q41 + HeckeWeil.Money.scale 240640000 q42
   let q44 := HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1279999999999999999999 0)) + HeckeWeil.Money.scale 240640000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q43
   let q45 := q38 + q44
   let q46 := q45 + (HeckeWeil.Money.scale 240640000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 67108863 0)) + HeckeWeil.Money.scale 1024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 4864000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q47 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q46 _ q29)
   have q48 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1024000000 q21) _ (HeckeWeil.Money.payLeaf 512000000 512000000 q20)
   have q49 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q48
   have q50 := HeckeWeil.Money.payRight _ _ _ q28 _ (HeckeWeil.Money.payLeft _ _ _ q19 _ q49)
   have q51 := HeckeWeil.Money.payLe _ _ _ _ _ _ q47 (HeckeWeil.Money.payLeft _ _ _ q46 _ q50) (@HeckeWeil.Money.flipEq q20 _ (@Real.log_inv q12))
   let q52 := HeckeWeil.Money.scale 1024000000 q20
   let q53 := HeckeWeil.Money.scale 1024000000 q21 + q52
   let q54 := HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q53
   have q55 := HeckeWeil.Money.payRight _ _ _ q54 _ (@HeckeWeil.Money.payRight 512000000 _ _ q8 q15 (@HeckeWeil.Money.payLeft 512000000 _ q16 q18 q15 (@HeckeWeil.Money.payLeaf 0 512000000 q15)))
   have q56 := HeckeWeil.Money.payLeft _ _ _ q46 _ (HeckeWeil.Money.payRight _ _ _ q28 _ q55)
   let q57 := HeckeWeil.Money.scale 0 q15
   have q58 := HeckeWeil.Money.payScale 256000000 2 (q28 + (q54 + (q8 + (q57 + q18))) + q46) (q28 + (q54 + q19) + q46) q15 q56
   have q59 := HeckeWeil.Money.payRight _ _ _ q54 _ (@HeckeWeil.Money.payRight 256000000 _ _ q8 q17 (@HeckeWeil.Money.payRight 256000000 q18 _ q57 q17 (@HeckeWeil.Money.payLeaf 256000000 256000000 q17)))
   have q60 := HeckeWeil.Money.payLeft _ _ _ q46 _ (HeckeWeil.Money.payRight _ _ _ q28 _ q59)
   have q61 := HeckeWeil.Money.payLe _ _ _ _ _ _ q58 q60 (@HeckeWeil.Money.flipEq q17 _ (@HeckeWeil.Money.DB.powLog q14 2))
   have q62 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 240640000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 67108863 0)) + HeckeWeil.Money.scale 1024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 4864000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (@HeckeWeil.Money.payLeft 256000000 _ q38 q44 q31 (@HeckeWeil.Money.payLeft 256000000 _ q32 q37 q31
     (@HeckeWeil.Money.payLeaf 0 256000000 q31)))
   let q63 := HeckeWeil.Money.scale 512000000 q17
   let q64 := q57 + q63
   let q65 := q8 + q64
   let q66 := q54 + q65
   have q67 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1280000000 (Real.log 1)) _ (@HeckeWeil.Money.payRight 256000000 _ q26 q24 q25 (@HeckeWeil.Money.payLeaf 0 256000000 q25))
   have q68 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16681164799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919125791707316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883332552410000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q67
   let q69 := HeckeWeil.Money.scale 0 q31
   let q70 := q69 + q37
   let q71 := q70 + q44
   let q72 := q71 + (HeckeWeil.Money.scale 240640000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 67108863 0)) + HeckeWeil.Money.scale 1024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 4864000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q73 := HeckeWeil.Money.payLeft _ _ _ q72 _ (HeckeWeil.Money.payLeft _ _ _ q66 _ q68)
   have q74 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ (q28 + q66) _ q62) (HeckeWeil.Money.payNeg _ _ _ _ q73) (@HeckeWeil.Money.weakenEq q31 _ (@Real.log_inv q11))
   have q75 := HeckeWeil.Money.stepLL _ _ _ q51 (HeckeWeil.Money.stepLL _ _ _ q61 q74)
   let q76 := HeckeWeil.Money.scale 0 q25
   let q77 := q24 + q76
   let q78 := HeckeWeil.Money.scale 1280000000 (Real.log 1) + q77
   have q79 := HeckeWeil.Money.payLeaf 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919125791707316 2406400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q80 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883332552410000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q79
   have q81 := HeckeWeil.Money.payLeft _ _ _ q66 _ (HeckeWeil.Money.payLeft _ _ _ q78 _ q80)
   let q82 := HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919125791707316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883332552410000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q78 + q66
   let q83 := q82 + q72
   have q84 := HeckeWeil.Money.payScale 240640000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q83
     (HeckeWeil.Money.scale 16681164799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919125791707316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883332552410000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q78 + q66 + q72) 1 (HeckeWeil.Money.payLeft _ _ _ q72 _ q81)
   have q85 := HeckeWeil.Money.payLeaf 240640000 240640000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q86 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883332552410000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q85
   have q87 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919125791707316 1) _ q86
   have q88 := HeckeWeil.Money.payLeft _ _ _ q66 _ (HeckeWeil.Money.payLeft _ _ _ q78 _ q87)
   have q89 := HeckeWeil.Money.payScale 240640000 1 q83 (HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919125791707316 1 + (HeckeWeil.Money.scale 481280000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883332552410000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q78 + q66 + q72) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (HeckeWeil.Money.payLeft _ _ _ q72 _ q88)
   have q90 := HeckeWeil.Money.payLe _ _ _ _ _ _ q84 q89 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q91 := HeckeWeil.Money.payLeaf 240640000 240640000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q92 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) _ q91
   have q93 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)) + HeckeWeil.Money.scale 1024000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 4864000000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q92
   have q94 := HeckeWeil.Money.payRight _ _ _ q82 _ (HeckeWeil.Money.payRight _ _ _ q71 _ q93)
   have q95 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q72 _ q88) q94 (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
   have q96 := HeckeWeil.Money.payLeaf 481280000 798720000 (Real.log 1)
   have q97 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919125791707316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883332552410000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q77 _ q96)
   have q98 := HeckeWeil.Money.payLeft _ _ _ (q71 + (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 67108863 0)) + HeckeWeil.Money.scale 1024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 4864000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ (HeckeWeil.Money.payLeft _ _ _ q66 _ q97)
   have q99 := HeckeWeil.Money.payLe _ _ _ _ _ _ q98 (@HeckeWeil.Money.payZero 798720000 _) (HeckeWeil.Money.weakenEq _ _ Real.log_one)
   have q100 := HeckeWeil.Money.stepLL _ _ _ q90 (HeckeWeil.Money.stepLL _ _ _ q95 q99)
   have q101 := HeckeWeil.Money.payLeaf 0 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1279999999999999999999 0))
   have q102 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 240640000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q101
   have q103 := HeckeWeil.Money.payRight _ _ _ q70 _ (HeckeWeil.Money.payLeft _ _ _ q43 _ q102)
   have q104 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 67108863 0)) + HeckeWeil.Money.scale 1024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 4864000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q103
   let q105 := HeckeWeil.Money.scale 481280000 (Real.log 1) + q77
   let q106 := HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919125791707316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883332552410000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q105 + q66
   have q107 := HeckeWeil.Money.payLeaf 256000000 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 19073486328124 0))
   have q108 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) _ q107
   have q109 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q108
   have q110 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)) + HeckeWeil.Money.scale 1024000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 4864000000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q109
   let q111 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1279999999999999999999 0)) + HeckeWeil.Money.scale 240640000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q43
   let q112 := q70 + q111
   have q113 := HeckeWeil.Money.payRight _ _ _ q106 _ (HeckeWeil.Money.payRight _ _ _ q112 _ q110)
   let q114 := q112 + (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 67108863 0)) + HeckeWeil.Money.scale 1024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 4864000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   let q115 := q112 + (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 512000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 67108863 0)) + HeckeWeil.Money.scale 1024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 4864000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   let q116 := q106 + q115
   have q117 := HeckeWeil.Money.payScale 256000000 1 (q106 + q114) q116 (Real.log (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) q113
   have q118 := HeckeWeil.Money.payLeaf 256000000 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0))
   have q119 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) _ q118
   have q120 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4864000000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q119
   have q121 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 512000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)))) _ q120
   have q122 := HeckeWeil.Money.payRight _ _ _ q106 _ (HeckeWeil.Money.payRight _ _ _ q112 _ q121)
   have q123 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q106 _ q104) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q117 q122) (@HeckeWeil.Money.weakenEq _ _
     (@HeckeWeil.Money.LogConst.splitLog 1279999999999999999999 19073486328124 1 67108863 rfl))
   have q124 := HeckeWeil.Money.payLeaf 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883332552410000 6656000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q125 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 240640000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q124
   have q126 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919125791707316 1) _ q125
   have q127 := HeckeWeil.Money.payLeft _ _ _ q66 _ (HeckeWeil.Money.payLeft _ _ _ q105 _ q126)
   have q128 := HeckeWeil.Money.payScale 256000000 26 q116 (HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919125791707316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883339208410000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q105 + q66 + q115) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q115 _ q127)
   have q129 := HeckeWeil.Money.payLeaf 481280000 256000000 (Real.log 1)
   have q130 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919125791707316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883339208410000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q77 _ q129)
   have q131 := HeckeWeil.Money.payLeft _ _ _ q115 _ (HeckeWeil.Money.payLeft _ _ _ q66 _ q130)
   have q132 := HeckeWeil.Money.payLe _ _ _ _ _ _ q122 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q128 q131) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 67108863 1 26 0 rfl))
   have q133 := HeckeWeil.Money.payLeaf 768000000 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))
   have q134 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 19073486328124 0))) _ q133
   have q135 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q134
   have q136 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)) + HeckeWeil.Money.scale 1024000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 4864000000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q135
   let q137 := HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919125791707316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883339208410000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 737280000 (Real.log 1) + q77) + q66
   have q138 := HeckeWeil.Money.payRight _ _ _ q137 _ (HeckeWeil.Money.payRight _ _ _ q112 _ q136)
   have q139 := HeckeWeil.Money.payScale 256000000 3 (q137 + q114) (q137 + (q112 + (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 1536000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 67108863 0)) + HeckeWeil.Money.scale 1024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 4864000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) q138
   have q140 := HeckeWeil.Money.payLeaf 1024000000 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))
   have q141 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0))) _ q140
   have q142 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4864000000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q141
   have q143 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 1536000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)))) _ q142
   have q144 := HeckeWeil.Money.payRight _ _ _ q137 _ (HeckeWeil.Money.payRight _ _ _ q112 _ q143)
   have q145 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 256000000 q114 q115 _ _ (HeckeWeil.Money.payRight _ _ _ q112 _ q110)) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q139 q144) (@HeckeWeil.Money.weakenEq _ _
     (@HeckeWeil.Money.LogConst.splitLog 19073486328124 3124 3 624 rfl))
   have q146 := HeckeWeil.Money.stepLL _ _ _ q123 (HeckeWeil.Money.stepLL _ _ _ q132 q145)
   have q147 := HeckeWeil.Money.payLeaf 1280000000 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))
   have q148 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0))) _ q147
   have q149 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4864000000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q148
   have q150 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)))) _ q149
   have q151 := HeckeWeil.Money.payRight _ _ _ q137 _ (HeckeWeil.Money.payRight _ _ _ q112 _ q150)
   have q152 := HeckeWeil.Money.payScale 768000000 1 (q137 + (q112 + (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 67108863 0)) + HeckeWeil.Money.scale 1280000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 4864000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (q137 + (q112 + (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 67108863 0)) + HeckeWeil.Money.scale 2048000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 4864000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) q151
   have q153 := HeckeWeil.Money.payLeaf 4864000000 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
   have q154 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q153
   have q155 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)) + HeckeWeil.Money.scale 2048000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) _ q154
   have q156 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)))) _ q155
   have q157 := HeckeWeil.Money.payRight _ _ _ q137 _ (HeckeWeil.Money.payRight _ _ _ q112 _ q156)
   have q158 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 768000000 _ _ q137 _ (@HeckeWeil.Money.payRight 768000000 _ _ q112 _ (@HeckeWeil.Money.payLeft 768000000 _ _ _ _ q135)))
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q152 q157) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3124 624 1 4 rfl))
   have q159 := HeckeWeil.Money.payLeaf 1024000000 1024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))
   have q160 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0))) _ q159
   have q161 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5632000000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q160
   have q162 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)))) _ q161
   have q163 := HeckeWeil.Money.payRight _ _ _ q137 _ (HeckeWeil.Money.payRight _ _ _ q112 _ q162)
   have q164 := HeckeWeil.Money.payLeaf 5632000000 4096000000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
   have q165 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q164
   have q166 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)) + HeckeWeil.Money.scale 1024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) _ q165
   have q167 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)))) _ q166
   have q168 := HeckeWeil.Money.payRight _ _ _ q137 _ (HeckeWeil.Money.payRight _ _ _ q112 _ q167)
   let q169 := q112 + (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 67108863 0)) + HeckeWeil.Money.scale 1024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 9728000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q170 := HeckeWeil.Money.payScale 1024000000 4 (q137 + (q112 + (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 67108863 0)) + HeckeWeil.Money.scale 1024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 5632000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (q137 + q169) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) q168
   have q171 := HeckeWeil.Money.payLeaf 737280000 1024000000 (Real.log 1)
   have q172 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919125791707316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883339208410000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q77 _ q171)
   have q173 := HeckeWeil.Money.payLeft _ _ _ q169 _ (HeckeWeil.Money.payLeft _ _ _ q66 _ q172)
   have q174 := HeckeWeil.Money.payLe _ _ _ _ _ _ q163 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q170 q173) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 624 4 4 0 rfl))
   have q175 := HeckeWeil.Money.payLeaf 9246720000 481280000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
   have q176 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q175
   have q177 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)) + HeckeWeil.Money.scale 1024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) _ q176
   have q178 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)))) _ q177
   let q179 := HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919125791707316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883339208410000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 1761280000 (Real.log 1) + q77)
   let q180 := q179 + q66
   have q181 := HeckeWeil.Money.payRight _ _ _ q180 _ (HeckeWeil.Money.payRight _ _ _ q112 _ q178)
   let q182 := q112 + (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 67108863 0)) + HeckeWeil.Money.scale 1024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 9246720000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0
     (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q183 := HeckeWeil.Money.payScale 240640000 2 (q180 + q182) (q180 + (q112 + (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 67108863 0)) + HeckeWeil.Money.scale 1024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 9728000000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0
     (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) q181
   have q184 := HeckeWeil.Money.payLeaf 0 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
   have q185 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9728000000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q184
   have q186 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)) + HeckeWeil.Money.scale 1024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) _ q185
   have q187 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)))) _ q186
   have q188 := HeckeWeil.Money.payRight _ _ _ q180 _ (HeckeWeil.Money.payRight _ _ _ q112 _ q187)
   have q189 := HeckeWeil.Money.payRight _ _ _ q179 _ (@HeckeWeil.Money.payLeft 240640000 q54 _ q65 _ (@HeckeWeil.Money.payLeft 240640000 _ _ q53 _ (@HeckeWeil.Money.payLeaf 240640000 240640000 _)))
   have q190 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q183 q188) (HeckeWeil.Money.payLeft _ _ _ q182 _ q189) (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 4 2 3 rfl))
   let q191 := HeckeWeil.Money.scale 1520640000 (Real.log 1) + q77
   have q192 := HeckeWeil.Money.payLeaf 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883338727130000 481280000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q193 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 240640000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q192
   have q194 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919125791707316 1) _ q193
   let q195 := HeckeWeil.Money.scale 481280000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q53
   let q196 := q195 + q65
   have q197 := HeckeWeil.Money.payLeft _ _ _ q196 _ (HeckeWeil.Money.payLeft _ _ _ q191 _ q194)
   let q198 := HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919125791707316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883338727130000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q191
   let q199 := q198 + q196
   have q200 := HeckeWeil.Money.payScale 240640000 2 (q199 + q182) (HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919125791707316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883339208410000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q191 + q196 + q182) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q182 _ q197)
   have q201 := HeckeWeil.Money.payLeaf 1520640000 240640000 (Real.log 1)
   have q202 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919125791707316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883339208410000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q77 _ q201)
   have q203 := HeckeWeil.Money.payLeft _ _ _ q182 _ (HeckeWeil.Money.payLeft _ _ _ q196 _ q202)
   have q204 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9246720000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q184
   have q205 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)) + HeckeWeil.Money.scale 1024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) _ q204
   have q206 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)))) _ q205
   have q207 := HeckeWeil.Money.payRight _ _ _ q199 _ (HeckeWeil.Money.payRight _ _ _ q112 _ q206)
   have q208 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q200 q203) q207 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
   have q209 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q158 q174) (HeckeWeil.Money.stepLL _ _ _ q190 q208)
   have q210 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q75 q100) (HeckeWeil.Money.stepLL _ _ _ q146 q209)
   have q211 := HeckeWeil.Money.payLeft _ _ _ q111 _ (@HeckeWeil.Money.payRight 256000000 _ q37 q69 q36 (@HeckeWeil.Money.payRight 256000000 _ _ q34 q36 (@HeckeWeil.Money.payLeaf 0 256000000 q36)))
   have q212 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 67108863 0)) + HeckeWeil.Money.scale 1024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 9246720000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q211
   have q213 := HeckeWeil.Money.payLeaf 256000000 256000000 (Real.log q33)
   have q214 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q36) _ q213
   have q215 := HeckeWeil.Money.payLeft _ _ _ q44 _ (HeckeWeil.Money.payRight _ _ _ q69 _ q214)
   have q216 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 67108863 0)) + HeckeWeil.Money.scale 1024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 9246720000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q215
   have q217 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 256000000 _ _ q199 _ (@HeckeWeil.Money.payLeft 256000000 _ _ _ _ (@HeckeWeil.Money.payRight 256000000 q111 q44 _ _ (HeckeWeil.Money.payLeft _ _ _ q43 _ q102))))
     (HeckeWeil.Money.payRight _ _ _ q199 _ q216)
   have q218 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q219 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
   have q220 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
   have q221 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
   have q222 := HeckeWeil.Money.NormLemma.tr _ _ _ q219 (HeckeWeil.Money.NormLemma.tr _ _ _ q220 q221)
   have q223 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q222
   have q224 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q223
   have q225 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
   have q226 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q224 q225)
   have q227 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 63) q226
   have q228 := HeckeWeil.Money.NormLemma.qp_mul 63 0 99999999999999999999 0 6399999999999999999999 0 rfl
   have q229 := HeckeWeil.Money.NormLemma.co Neg.neg _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q227 q228)
   have q230 := HeckeWeil.Money.NormLemma.nene (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0)
   have q231 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q229) q230
   have q232 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) q231
   have q233 := HeckeWeil.Money.NormLemma.pl0' (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0)
   have q234 := HeckeWeil.Money.NormLemma.tr _ (0 + - -(64 * OfScientific.ofScientific 1 false 20)) _ (HeckeWeil.Money.Translate.rsub 0 (-r0)) (HeckeWeil.Money.NormLemma.tr _ _ _ q232 q233)
   have q235 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 1 : ℝ) :)
   have q236 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
   have q237 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
   have q238 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
   have q239 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q237 q238
   have q240 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q236 q239)
   have q241 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q240) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
   have q242 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q241
   have q243 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 9)
   have q244 := HeckeWeil.Money.NormLemma.tr _ _ _ q235 (HeckeWeil.Money.NormLemma.tr _ _ _ q242 q243)
   have q245 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 1) q244
   have q246 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) q245
   have q247 := HeckeWeil.Money.NormLemma.ticomm q3 (HeckeWeil.Money.NormLemma.qp 0 9)
   have q248 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (HeckeWeil.Money.NormLemma.tr _ _ _ q246 q247)
   have q249 := HeckeWeil.Money.NormLemma.tr _ _ _ q248 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm _ _) (@HeckeWeil.Money.NormLemma.tiass _ q3 _))
   have q250 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q11 (@HeckeWeil.Money.NormLemma.co₂ _ q10 q10 _ _ (@HeckeWeil.Money.NormLemma.rr q10) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q10 _))
   have q251 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q250
   have q252 := HeckeWeil.Money.NormLemma.tr _ _ _ q251 (HeckeWeil.Money.NormLemma.ti1' q30)
   have q253 := HeckeWeil.Money.NormLemma.tr _ (1 * (q10 * 100)⁻¹) _ (HeckeWeil.Money.Translate.rdiv 1 (L u)) q252
   have q254 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q249 q253
   have q255 := HeckeWeil.Money.NormLemma.tr _ _ _ q254 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ q4 q30) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q33 (@HeckeWeil.Money.NormLemma.rr _)
     (@HeckeWeil.Money.NormLemma.ticomm q4 q30)))
   have q256 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q255
   have q257 := HeckeWeil.Money.NormLemma.tr _ _ _ q256 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass' _ _ q33) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q33 q33 (@HeckeWeil.Money.NormLemma.qp_mul 1 0 0 9 0 4 rfl)
     (@HeckeWeil.Money.NormLemma.rr q33)))
   have q258 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q234 q257
   have q259 := HeckeWeil.Money.NormLemma.tr _ _ _ q258 (@HeckeWeil.Money.NormLemma.tr _ _ q35 (@HeckeWeil.Money.NormLemma.tiass' _ _ q33) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q33 q33
     (@HeckeWeil.Money.NormLemma.qp_mul 6399999999999999999999 0 0 4 1279999999999999999999 0 rfl) (@HeckeWeil.Money.NormLemma.rr q33)))
   have q260 := HeckeWeil.Money.Translate.rdiv (Nat.cast 3) ((10 ^ 2 : ℝ) :)
   have q261 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 1)
   have q262 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 1
   have q263 := HeckeWeil.Money.NormLemma.tr _ _ _ q262 (HeckeWeil.Money.NormLemma.qp_pow 9 0 2 99 0 rfl)
   have q264 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 2) (HeckeWeil.Money.NormLemma.tr _ _ _ q261 q263)
   have q265 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q264) (HeckeWeil.Money.NormLemma.qp_inv 99 0)
   have q266 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 2) q265
   have q267 := HeckeWeil.Money.NormLemma.qp_mul 2 0 0 99 2 99 rfl
   have q268 := HeckeWeil.Money.NormLemma.tr _ _ _ q260 (HeckeWeil.Money.NormLemma.tr _ _ _ q266 q267)
   have q269 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 3 2) q268
   have q270 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q11 (@HeckeWeil.Money.NormLemma.co₂ _ q10 q10 _ _ (@HeckeWeil.Money.NormLemma.rr q10) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q10 _)) q269
   have q271 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q6) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q270)
   have q272 := HeckeWeil.Money.NormLemma.tr _ _ _ q271 (HeckeWeil.Money.NormLemma.ticomm q6 q13)
   have q273 := HeckeWeil.Money.Translate.rdiv q6 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.03)
   have q274 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ q6 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (q10 * 100) 0.03))) _ q273 q272
   have q275 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q274 (HeckeWeil.Money.NormLemma.qp_nat 1)
   have q276 := HeckeWeil.Money.NormLemma.tr _ _ _ q275 (HeckeWeil.Money.NormLemma.rpnat q14 1)
   have q277 := HeckeWeil.Money.NormLemma.tr _ (@HPow.hPow ℝ ℝ ℝ _ (@HDiv.hDiv ℝ ℝ ℝ _ q6 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.03)) (Nat.cast 2)) _ (HeckeWeil.Money.Translate.rpowN (mist c) 2) q276
   let q282 := q34 + HeckeWeil.Money.scale 0 q36
   have q283 := HeckeWeil.Money.payLeft _ _ _ q282 _ (HeckeWeil.Money.payLeaf 0 256000000 q31)
   have q284 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 67108863 0)) + HeckeWeil.Money.scale 1024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 9246720000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payLeft _ _ _ q44 _ q283)
   have q285 := HeckeWeil.Money.payRight _ _ _ q195 _ (@HeckeWeil.Money.payLeft 256000000 q8 _ q64 _ (@HeckeWeil.Money.payLeft 256000000 q5 _ _ _ (@HeckeWeil.Money.payLeaf 256000000 256000000 _)))
   let q286 := q32 + q282
   let q287 := q286 + q44 + (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 67108863 0)) + HeckeWeil.Money.scale 1024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 9246720000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q288 := HeckeWeil.Money.payLeft _ _ _ q287 _ (HeckeWeil.Money.payRight _ _ _ q198 _ q285)
   have q289 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q199 _ q284) q288
   have q292 := HeckeWeil.Money.DB.scaleSame 1279999999999999999999 0 q33
   have q295 := fun (q290 : 0 < q35) => have q294 := (fun (q291 : q33 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.Same.np q292 q291) q290 :); (HeckeWeil.Money.refuteLe _ _ q294 :)
   have q298 := HeckeWeil.Money.payRight _ _ _ q195 _ (@HeckeWeil.Money.payLeft 512000000 q8 _ q64 q7 (@HeckeWeil.Money.payRight 512000000 _ _ q5 q7 (@HeckeWeil.Money.payLeaf 512000000 512000000 q7)))
   have q299 := HeckeWeil.Money.payLeft _ _ _ q287 _ (HeckeWeil.Money.payRight _ _ _ q198 _ q298)
   let q300 := q5 + HeckeWeil.Money.scale 1024000000 q7 + q64
   let q301 := q195 + q300
   have q302 := HeckeWeil.Money.payScale 256000000 2 (q199 + q287) (q198 + q301 + q287) q7 q299
   have q303 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q9 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ q9 q9 _ _
     (@HeckeWeil.Money.NormLemma.rr q9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat q9 99))
   have q304 := HeckeWeil.Money.Translate.r_le _ _ _ _ q303 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
   have q305 := HeckeWeil.Money.Translate.yes _ _ q304 (@And.left _ _ (@P_bounds u))
   have q306 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.DB.evenNN q9 50) q305
   have q307 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.relax _ _ (scale_pos c.q)) q306
   have q308 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.sqrtLog _ q307)
   have q310 := HeckeWeil.Money.payLeaf 240640000 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   have q311 := HeckeWeil.Money.payLeft _ _ _ q300 _ (HeckeWeil.Money.payLeft _ _ _ q53 _ q310)
   let q312 := HeckeWeil.Money.scale 0 (Real.log q10)
   have q313 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919125791707316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883338727130000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 1520640000 (Real.log 1) + (q312 + q76))) _ q311
   have q314 := HeckeWeil.Money.payLeaf 0 240640000 (Real.log q10)
   have q315 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1520640000 (Real.log 1)) _ (HeckeWeil.Money.payLeft _ _ _ q76 _ q314)
   have q316 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919125791707316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883338727130000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q315
   have q317 := HeckeWeil.Money.payLeft _ _ _ q287 _ (HeckeWeil.Money.payLeft _ _ _ q301 _ q316)
   have q318 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q287 _ q313) q317
   have q319 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1520640000 (Real.log 1)) _ (@HeckeWeil.Money.payRight 240640000 q76 _ q312 q25 (@HeckeWeil.Money.payLeaf 0 240640000 q25))
   have q320 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919125791707316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883338727130000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q319
   let q321 := q54 + q300
   have q322 := HeckeWeil.Money.payLeft _ _ _ q287 _ (HeckeWeil.Money.payLeft _ _ _ q321 _ q320)
   have q327 := fun (q323 : 0 < q30) => have q326 := (fun (q324 : q11 ≤ 0) => have q325 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame q11) q324 :); (HeckeWeil.Money.absurdLe _ _ q325 q323 :) :);
     (HeckeWeil.Money.refuteLe _ _ q326 :)
   have q333 := fun (q328 : 0 < q33) (q329 : 0 ≤ q4) => have q332 := (fun (q330 : q30 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q330 q329) q328 :); (HeckeWeil.Money.refuteLe _ _ q332 :)
   let q337 := HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919125791707316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883338727130000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 1520640000 (Real.log 1) + (q312 + HeckeWeil.Money.scale 240640000 q25))
   have q338 := HeckeWeil.Money.payRight _ _ _ q337 _ (@HeckeWeil.Money.payLeft 512000000 _ q54 q300 q21 (@HeckeWeil.Money.payRight 512000000 _ q53 _ q21 (@HeckeWeil.Money.payLeft 512000000 _ _ q52 q21
     (HeckeWeil.Money.payLeaf 512000000 512000000 q21))))
   let q339 := HeckeWeil.Money.scale 512000000 q21
   let q340 := HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + (q339 + q52)
   let q341 := q340 + q300
   let q342 := q337 + q341 + q287
   have q343 := HeckeWeil.Money.payScale 5120000 100 q342 (q337 + q321 + q287) q21 (HeckeWeil.Money.payLeft _ _ _ q287 _ q338)
   have q344 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1520640000 (Real.log 1)) _ (@HeckeWeil.Money.payRight 15360000 _ q26 q312 q25 (@HeckeWeil.Money.payLeaf 240640000 15360000 q25))
   have q345 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919125791707316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883338727130000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q344
   have q346 := HeckeWeil.Money.payLeft _ _ _ q287 _ (HeckeWeil.Money.payLeft _ _ _ q341 _ q345)
   let q347 := HeckeWeil.Money.scale 1520640000 (Real.log 1) + (q312 + q26)
   let q348 := HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919125791707316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883338727130000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q347
   have q349 := HeckeWeil.Money.payScale 5120000 3 q342 (q348 + q341 + q287) q25 q346
   have q354 := fun (q350 : 0 ≤ q30) => have q353 := (fun (q351 : q11 < 0) => have q352 := (HeckeWeil.Money.DB.Same.neg (HeckeWeil.Money.DB.invSame q11) q351 :); (HeckeWeil.Money.absurdLt _ _ q352 q350 :) :);
     (HeckeWeil.Money.refuteLt _ _ q353 :)
   have q358 := HeckeWeil.Money.payRight _ _ _ q348 _ (@HeckeWeil.Money.payLeft 512000000 _ q340 q65 q20 (@HeckeWeil.Money.payRight 512000000 _ _ _ q20 (@HeckeWeil.Money.payRight 512000000 _ q52 q339 q20
     (HeckeWeil.Money.payLeaf 512000000 512000000 q20))))
   have q359 := HeckeWeil.Money.payRight _ _ _ q340 _ (@HeckeWeil.Money.payLeft 512000000 q8 _ q64 q7 (@HeckeWeil.Money.payRight 512000000 _ _ q5 q7 (@HeckeWeil.Money.payLeaf 512000000 512000000 q7)))
   have q360 := HeckeWeil.Money.payLeft _ _ _ q287 _ (HeckeWeil.Money.payRight _ _ _ q348 _ q359)
   have q361 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q287 _ q358) q360
   let q362 := HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + (q339 + HeckeWeil.Money.scale 512000000 q20)
   have q363 := HeckeWeil.Money.payRight _ _ _ q362 _ (@HeckeWeil.Money.payRight 512000000 q64 _ q8 q15 (@HeckeWeil.Money.payLeft 512000000 q57 q16 q63 q15 (@HeckeWeil.Money.payLeaf 0 512000000 q15)))
   have q364 := HeckeWeil.Money.payLeft _ _ _ q287 _ (HeckeWeil.Money.payRight _ _ _ q348 _ q363)
   have q372 := fun (q367 : 0 < q33) (q368 : 0 ≤ q30) => have q371 := (fun (q369 : q4 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q368 q369) q367 :); (HeckeWeil.Money.refuteLe _ _ q371 :)
   have q376 := HeckeWeil.Money.payLeaf 0 240640000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q377 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1279999999999999999999 0))) _ q376
   have q378 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 240640000 q41 + HeckeWeil.Money.scale 0 q42) _ q377
   have q379 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 67108863 0)) + HeckeWeil.Money.scale 1024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 9246720000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ q286 _ q378)
   let q380 := q362 + (q8 + (q16 + q63))
   let q381 := q348 + q380
   have q382 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 240640000 q41) _ (HeckeWeil.Money.payLeaf 0 240640000 q42)
   have q383 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1279999999999999999999 0)) + HeckeWeil.Money.scale 240640000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q382
   have q384 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 67108863 0)) + HeckeWeil.Money.scale 1024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 9246720000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ q286 _ q383)
   have q385 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q381 _ q379) (HeckeWeil.Money.payRight _ _ _ q381 _ q384)
   have q386 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q42) _ (HeckeWeil.Money.payLeaf 240640000 240640000 q41)
   have q387 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1279999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q386
   have q388 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 67108863 0)) + HeckeWeil.Money.scale 1024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 9246720000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ q286 _ q387)
   let q390 := HeckeWeil.Money.scale 1 q11
   let q391 := HeckeWeil.Money.scale 100 q10
   let q393 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q39)
   let q397 := HeckeWeil.Money.scale 0 q11
   let q398 := HeckeWeil.Money.scale 100 q40 + HeckeWeil.Money.scale 100 q393
   let q399 := q391 + q397 + q398
   have q400 := HeckeWeil.Money.payScale 1 1 q399 (q391 + q390 + q398) q11 (@HeckeWeil.Money.payLeft 1 _ _ _ q11 (@HeckeWeil.Money.payRight 1 _ q390 q391 q11 (@HeckeWeil.Money.payLeaf 0 1 q11)))
   have q401 := HeckeWeil.Money.payScale 1 100 q399 (HeckeWeil.Money.scale 200 q10 + q397 + q398) q10 (@HeckeWeil.Money.payLeft 100 _ _ q398 q10 (@HeckeWeil.Money.payLeft 100 q391 _ q397 q10 (@HeckeWeil.Money.payLeaf 100 100 q10)))
   have q403 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q40) _ (HeckeWeil.Money.payLeaf 0 100 q393)
   have q404 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q10 + q397) _ q403
   have q405 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q393) _ (HeckeWeil.Money.payLeaf 100 100 q40)
   have q406 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q10 + q397) _ q405
   have q408 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 200 q10 + q397 + (HeckeWeil.Money.scale 200 q40 + HeckeWeil.Money.scale 0 q393))
   have q409 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q10) _ (HeckeWeil.Money.payLeaf 0 1 q11)
   have q410 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 200 q40 + HeckeWeil.Money.scale 0 q393) _ q409
   have q416 := fun (q389 : q390 = q391) (q392 : q393 = q40) (q394 : 0 < q11) (q395 : q10 ≤ q393) => have q402 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q400 q401 (HeckeWeil.Money.weakenEq _ _ q389) :);
     have q407 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q404 q406 (HeckeWeil.Money.weakenEq _ _ q392) :); have q411 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ q10 (@HeckeWeil.Money.payLeft 100 q391 _ q390 q10
     (@HeckeWeil.Money.payLeaf 100 100 q10))) (@HeckeWeil.Money.payRight 100 _ q398 _ q393 q403) q395 :); have q415 := (fun (q396 : q40 ≤ 0) => have q412 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ q40 _
     (@HeckeWeil.Money.payRight 100 _ _ _ q40 q405) (@HeckeWeil.Money.payZero 100 _) q396) q411 :); have q413 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q408 q410 q394) q412 :);
     have q414 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q402 q407) q413 :); (HeckeWeil.Money.crash _ q414 :) :); (HeckeWeil.Money.refuteLe _ _ q415 :)
   have q417 := HeckeWeil.Money.NormLemma.ticomm q39 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q418 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q419 := HeckeWeil.Money.DB.rpPos _ q39 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q420 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q39 q39
     (HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q39)))
   have q421 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q9) q420
   have q422 := HeckeWeil.Money.Translate.yes _ _ q421 (Param.r_eq u.base)
   have q423 := HeckeWeil.Money.stepTL _ _ _ q419 (HeckeWeil.Money.flipEq _ _ q422)
   have q424 := HeckeWeil.Money.DB.logPosLe _ _ q423 (HeckeWeil.Money.weakenEq _ _ q422)
   have q430 := HeckeWeil.Money.payLeaf 0 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919125791707316 1
   have q431 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883338727130000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q430
   have q432 := HeckeWeil.Money.payLeft _ _ _ q380 _ (HeckeWeil.Money.payLeft _ _ _ q347 _ q431)
   let q433 := HeckeWeil.Money.scale 481280000 q41
   let q434 := q286 + (HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1279999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + (q433 + HeckeWeil.Money.scale 0 q42))
   let q435 := q434 + (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 67108863 0)) + HeckeWeil.Money.scale 1024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 9246720000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   let q436 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883338727130000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q347 + q380 + q435
   have q437 := HeckeWeil.Money.payScale 2406399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999988331523836 6931 q436 (q381 + q435) 1 (HeckeWeil.Money.payLeft _ _ _ q435 _ q432)
   have q438 := HeckeWeil.Money.payLeaf 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883338727130000 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883315238360000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q439 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 240640000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q438
   have q440 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q439
   have q441 := HeckeWeil.Money.payLeft _ _ _ q380 _ (HeckeWeil.Money.payLeft _ _ _ q347 _ q440)
   let q442 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 48127999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999766653965490000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q347 + q380 + q435
   have q443 := HeckeWeil.Money.payScale 2406399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999988331523836 10000 q436 q442 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     (HeckeWeil.Money.payLeft _ _ _ q435 _ q441)
   have q444 := HeckeWeil.Money.payLt _ _ _ _ _ _ q437 q443 HeckeWeil.Money.LogConst.lower
   have q445 := HeckeWeil.Money.payLeaf 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883321894360000 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883332071130000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q446 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 240640000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q445
   have q447 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q446
   have q448 := HeckeWeil.Money.payLeft _ _ _ q380 _ (HeckeWeil.Money.payLeft _ _ _ q347 _ q447)
   let q449 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883321894360000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q347 + q380 + q435
   have q450 := HeckeWeil.Money.payScale 2406399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999988333207113 10000 q449 q442 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     (HeckeWeil.Money.payLeft _ _ _ q435 _ q448)
   have q451 := HeckeWeil.Money.payLeaf 0 16681164799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919125791707316 1
   have q452 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883321894360000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q451
   have q453 := HeckeWeil.Money.payLeft _ _ _ q380 _ (HeckeWeil.Money.payLeft _ _ _ q347 _ q452)
   let q454 := HeckeWeil.Money.scale 16681164799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919125791707316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883321894360000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q347
   let q455 := q454 + q380
   have q456 := HeckeWeil.Money.payScale 2406399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999988333207113 6932 q449 (q455 + q435) 1 (HeckeWeil.Money.payLeft _ _ _ q435 _ q453)
   have q457 := HeckeWeil.Money.payLt _ _ _ _ _ _ q450 q456 HeckeWeil.Money.LogConst.upper
   have q458 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1279999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _
     (@HeckeWeil.Money.payRight 240640000 _ _ q433 q42 (HeckeWeil.Money.payLeaf 0 240640000 q42))
   have q459 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 240640000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 67108863 0)) + HeckeWeil.Money.scale 1024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 9246720000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ q286 _ q458)
   have q460 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q461 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q460
   have q462 := HeckeWeil.Money.NormLemma.tr _ _ _ q461 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q463 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q462
   have q464 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q463) (HeckeWeil.Money.NormLemma.rr q39)
   have q465 := HeckeWeil.Money.Translate.yes _ _ q464 (Param.t_big u.base)
   have q466 := HeckeWeil.Money.DB.logPosLe _ _ (@Real.exp_pos _) q465
   have q467 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 240640000 _ q435 q455 _ (@HeckeWeil.Money.payRight 240640000 _ _ q434 _ (@HeckeWeil.Money.payLeft 240640000 _ _ _ _ q92)))
     (HeckeWeil.Money.payRight _ _ _ q455 _ q459) q466
   have q468 := HeckeWeil.Money.stepTT _ _ _ q444 (HeckeWeil.Money.stepTL _ _ _ q457 q467)
   have q469 := HeckeWeil.Money.payRight _ _ _ q362 _ (@HeckeWeil.Money.payRight 256000000 _ _ q8 q17 (@HeckeWeil.Money.payRight 256000000 q18 q63 q16 q17 (@HeckeWeil.Money.payLeaf 256000000 256000000 q17)))
   let q470 := HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1279999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + (q433 + HeckeWeil.Money.scale 240640000 q42)
   have q471 := HeckeWeil.Money.payLeft _ _ _ (q286 + q470 + (HeckeWeil.Money.scale 240640000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 67108863 0)) + HeckeWeil.Money.scale 1024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 9246720000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ (HeckeWeil.Money.payRight _ _ _ q454 _ q469)
   have q472 := HeckeWeil.Money.payRight _ _ _ q32 _ (@HeckeWeil.Money.payRight 256000000 _ _ q34 q36 (@HeckeWeil.Money.payLeaf 0 256000000 q36))
   have q473 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 240640000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 67108863 0)) + HeckeWeil.Money.scale 1024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 9246720000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payLeft _ _ _ q470 _ q472)
   let q474 := q362 + q19
   let q475 := q454 + q474
   have q477 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 240640000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 67108863 0)) + HeckeWeil.Money.scale 1024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 9246720000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (@HeckeWeil.Money.payRight 240640000 _ q470 q38 q41 (@HeckeWeil.Money.payRight 240640000 q43 _ _ q41
     (@HeckeWeil.Money.payLeft 240640000 _ q433 _ q41 (HeckeWeil.Money.payLeaf 240640000 240640000 q41))))
   have q478 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1520640000 (Real.log 1)) _ (HeckeWeil.Money.payLeft _ _ _ q26 _ q314)
   have q479 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16681164799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919125791707316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883321894360000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q478
   let q480 := q38 + (HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1279999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + q43) + (HeckeWeil.Money.scale 240640000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 67108863 0)) + HeckeWeil.Money.scale 1024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 9246720000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q481 := HeckeWeil.Money.payLeft _ _ _ q480 _ (HeckeWeil.Money.payLeft _ _ _ q474 _ q479)
   have q485 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q393) _ (HeckeWeil.Money.payLeaf 0 1 q40)
   have q486 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q10) _ q485
   have q487 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q40) _ (HeckeWeil.Money.payLeaf 1 1 q393)
   have q488 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q10) _ q487
   have q493 := fun (q482 : q393 = q40) (q483 : q393 ≤ q10) => have q489 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q486 q488 (HeckeWeil.Money.flipEq _ _ q482) :); have q492 := (fun (q484 : q10 < q40) =>
     have q490 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q393 q10 q488 (@HeckeWeil.Money.payLeft 1 _ _ _ q10 (@HeckeWeil.Money.payLeaf 1 1 q10)) q483) (@HeckeWeil.Money.payLt 0 _ _ _ q10 q40
     (@HeckeWeil.Money.payLeft 1 _ _ _ q10 (@HeckeWeil.Money.payLeaf 1 1 q10)) q486 q484) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q489 q490) :) :); (HeckeWeil.Money.refuteLt _ _ q492 :)
   have q494 := HeckeWeil.Money.DB.logPosLe _ _ q419 (HeckeWeil.Money.flipEq _ _ q422)
   have q495 := HeckeWeil.Money.protectCut _ q493 (HeckeWeil.Money.DB.rpLog _ _ _ q417 q418) q494
   have q498 := HeckeWeil.Money.payLeaf 1280000000 240640000 (Real.log 1)
   have q499 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16681164799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919125791707316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883321894360000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ (q24 + q26) _ q498)
   have q500 := HeckeWeil.Money.payLeft _ _ _ q480 _ (HeckeWeil.Money.payLeft _ _ _ q474 _ q499)
   have q501 := HeckeWeil.Money.payLeaf 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883321894360000 481280000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q502 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 240640000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q501
   have q503 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16681164799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919125791707316 1) _ q502
   have q504 := HeckeWeil.Money.payLeft _ _ _ q474 _ (HeckeWeil.Money.payLeft _ _ _ q27 _ q503)
   let q505 := HeckeWeil.Money.scale 16681164799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919125791707316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883322375640000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q27 + q474
   have q506 := HeckeWeil.Money.payScale 240640000 2 (HeckeWeil.Money.scale 16681164799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919125791707316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883321894360000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q27 + q474 + q480) (q505 + q480) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q480 _ q504)
   have q507 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 240640000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 67108863 0)) + HeckeWeil.Money.scale 1024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 9246720000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (@HeckeWeil.Money.payRight 240640000 _ q44 q38 _ (@HeckeWeil.Money.payLeft 240640000 _ _ q43 _ q377))
   have q508 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q506 (HeckeWeil.Money.payRight _ _ _ q505 _ q507)
   have q509 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q515 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
   have q519 := fun (q510 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q511 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q513 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q510 :); have q514 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 30715692 _))) q511 :); have q518 := (fun (q512 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q516 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q515 q512 :); have q517 := (HeckeWeil.Money.stepTT _ _ _ q513 (HeckeWeil.Money.stepTT _ _ _ q514 q516) :);
     (HeckeWeil.Money.crash _ q517 :) :); (HeckeWeil.Money.refuteLt _ _ q518 :)
   have q520 := HeckeWeil.Money.protectCut _ q519 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q521 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q509 2) HeckeWeil.Money.DB.onePos q520
   have q522 := HeckeWeil.Money.payLeaf 4864000000 4382720000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
   have q523 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q522
   have q524 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)) + HeckeWeil.Money.scale 1024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) _ q523
   have q525 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 240640000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)))) _ q524
   have q526 := HeckeWeil.Money.payRight _ _ _ q505 _ (HeckeWeil.Money.payRight _ _ _ q45 _ q525)
   let q527 := q505 + q46
   have q528 := HeckeWeil.Money.payScale 1070000 4096 q527 (q505 + (q45 + (HeckeWeil.Money.scale 240640000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 19073486328124 0)) + HeckeWeil.Money.scale 768000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 67108863 0)) + HeckeWeil.Money.scale 1024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 9246720000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) q526
   have q529 := HeckeWeil.Money.payLeaf 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883322375640000 10176770000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q530 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 240640000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q529
   have q531 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16681164799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919125791707316 1) _ q530
   have q532 := HeckeWeil.Money.payLeft _ _ _ q474 _ (HeckeWeil.Money.payLeft _ _ _ q27 _ q531)
   have q533 := HeckeWeil.Money.payScale 1070000 9511 q527 (q28 + q474 + q46) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q46 _ q532)
   have q534 := HeckeWeil.Money.LogConst.powBound 4 1 4096 9511 rfl
   have q535 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q500 q508 q521) (HeckeWeil.Money.payLe _ _ _ _ _ _ q528 q533 q534)
   have q539 := fun (q1 : (¬(0 - -r0) * (2 * (ParamV.P u * (q3 * 0.1) * (1 / L u))) ≤ mist c ^ 2 :)) => have q278 := (HeckeWeil.Money.Translate.no _ _ (HeckeWeil.Money.Translate.r_le _ _ _ _ q259 q277) q1 :);
     have q279 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.DB.evenNN q14 1) (HeckeWeil.Money.refuteLe _ _ q278) :); have q280 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q279) :);
     have q281 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q199 _ q212) q217 q280 :); have q296 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q295 q279) :);
     have q297 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q199 _ q216) q289 (HeckeWeil.Money.weakenEq _ _ q296) :); have q309 := (HeckeWeil.Money.stepLL _ _ _ q297
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q288 q302 q308) :); have q334 := (HeckeWeil.Money.protectCut _ q333 (HeckeWeil.Money.protectCut _ q295 q279) q307 :); have q335 := (HeckeWeil.Money.DB.mulLogP _ _
     (HeckeWeil.Money.protectCut _ q327 q334) :); have q336 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q318 q322 (HeckeWeil.Money.flipEq _ _ q335) :); have q355 := (HeckeWeil.Money.protectCut _ q354 (HeckeWeil.Money.relax _ _ q334) :);
     have q356 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.rpQ _ 2 99 q355) :); have q357 := (HeckeWeil.Money.stepLL _ _ _ q336 (HeckeWeil.Money.payLe _ _ _ _ _ _ q343 q349 q356) :); have q365 := (HeckeWeil.Money.DB.rpPos _
     (HeckeWeil.Money.NormLemma.qp 2 99) (HeckeWeil.Money.protectCut _ q327 q334) :); have q366 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q12) q365 :); have q373 := (HeckeWeil.Money.protectCut _ q372
     (HeckeWeil.Money.protectCut _ q295 q279) (HeckeWeil.Money.relax _ _ q334) :); have q374 := (HeckeWeil.Money.DB.mulPP _ _ q366 (HeckeWeil.Money.DB.sqrtP _ q373) :); have q375 := (HeckeWeil.Money.flipEq _ _
     (HeckeWeil.Money.DB.mulLogP _ _ q374) :); have q425 := (HeckeWeil.Money.protectCut _ q416 (HeckeWeil.Money.DB.mulScale 99 0 q10) (HeckeWeil.Money.DB.rpLog _ _ _ q417 q418) (HeckeWeil.Money.protectCut _ q327 q334) q424 :);
     have q426 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q425) :); have q427 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q385 (HeckeWeil.Money.payRight _ _ _ q381 _ q388) q426 :); have q428 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q361 q364 q375) q427 :); have q429 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q281 q309) (HeckeWeil.Money.stepLL _ _ _ q357 q428) :);
     have q476 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q471 (HeckeWeil.Money.payRight _ _ _ q475 _ q473) (@HeckeWeil.Money.DB.logPosLt _ q35 (@HeckeWeil.Money.DB.evenPos q14 2 q374) (HeckeWeil.Money.refuteLe _ _ q278)) :);
     have q496 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q40) _ _ _ (HeckeWeil.Money.Bridge.right q10) q425 q495 :); have q497 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q475 _ q477) q481 q496 :); have q536 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTL _ _ _ q476 q497) q535 :); have q537 := (HeckeWeil.Money.stepLT _ _ _ q429
     (HeckeWeil.Money.stepTT _ _ _ q468 q536) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q210 q537) :)
   exact Classical.byContradiction q539)

lemma motion (fine : u.P ^ (100*A) ≤ N)
    {x : c.Flag} (hx : ∀ t, c.P.Fresh w.probe (cut x t)) :
    dist (warp (see V) (iris (cadd x R))) (iris (cadd x R)) ≤ c.mist := by
  have he : iris (cadd x R) = cadd (iris x) (iris R) :=
    (c.day m).iris_block (c.fits_racks w N hx) _
  rw [he, warp_cadd, h.fixes hx]
  refine (dist_cadd_le ..).trans ?_
  rw [dist_self, zero_add]
  exact h.motion_offset fine

end Translation

lemma iris_cancel {x y : c.Flag}
    (hx : ∀ t, c.P.Fresh w.probe (cut x t))
    (hy : ∀ t, c.P.Fresh w.probe (cut y t)) :
    dist (iris (cadd x R)) (iris (cadd y R)) = dist (iris x) (iris y) :=
  (c.day m).dist_iris_block (c.fits_racks w N hx) (c.fits_racks w N hy) _

end OAI.NumberTheory.ShaFiniteness.Activation.SceneV
