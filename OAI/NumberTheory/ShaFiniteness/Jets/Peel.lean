-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Jets.Cauchy

/-!
## Estimating a simple pole from the opposite principal part

An elementary residue-type estimate. Suppose a function has only two poles,
one simple, and we know a local representative of the principal part at the
other. Peel off high order poles by explicitly bounded functions; for the final
two simple poles, symmetry identifies the principal coefficients up to sign.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.FF

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Divisor Filter

variable {E : Geo} {w : World} {P : Pt} {f g : FF E}

lemma Fits.single {D : Divisor} (h : f.Fits D) (hd : degree D = 1) :
    f.Fits (D - atom (abelSum D)) := by
  rcases eq_or_ne f 0 with rfl|hne
  · exact fits_zero _
  obtain ⟨d,hf⟩ := exists_div hne
  have h0 : 0 ≤ d+D := neg_le_iff_add_nonneg.mp (hf.fits_iff.mp h)
  have hd' : degree (d+D) = 1 := by simp [hf.deg,hd]
  obtain ⟨Q,hQ⟩ := has_pos h0 (by intro e; simp [e] at hd')
  have e := eq_of_degree (atom_le h0 hQ) (by simp [hd'])
  have ha : Q = abelSum D := by simpa [hf.abel] using congrArg abelSum e
  rw [← ha, e, hf.fits_iff, neg_sub, add_sub_cancel_right]

lemma symmetry (h : f.Fits (atom 0 + atom P)) : reflect (shift P f) = f := by
  apply ext
  have avoid (R : Pt) : ∀ᶠ Q in cofinite, Q ≠ R := le_cofinite_iff_eventually_ne.mp le_rfl _
  filter_upwards [avoid 0, avoid P] with Q hQ hQ'
  rw [eval_reflect, eval_shift, add_comm, ← sub_eq_add_neg]
  rcases eq_or_ne (P-Q) Q with e|e
  · rw [e]
  have hc : (constant (E := E) (f.eval Q)).Fits (atom 0 + atom P) :=
    fun R => (reg_constant ..).mono (neg_nonpos.mpr
      (add_nonneg (atom_nonneg 0 R) (atom_nonneg P R)))
  have hreg : f.Reg Q := h.reg (by simp [hQ,hQ'])
  have hs := (fits_sub_atom.mpr ⟨h.sub hc,
    by simpa [hQ,hQ'] using hreg.peel⟩ :
    (f - constant (f.eval Q)).Fits (atom 0 + atom P - atom Q)).single (by simp)
  have ne := sub_ne_zero.mpr hQ'.symm
  have ne' : P-Q ≠ P := by simpa using hQ
  have hv : (f - constant (f.eval Q)).Van (P-Q) 1 := by
    simpa [e,ne,ne'] using hs (P-Q)
  simpa [eval_sub (show f.Reg (P-Q) from h.reg (by simp [ne,ne']))
    (reg_constant ..), sub_eq_zero] using hv.eval_eq

def coeff (f : FF E) (P) := (f * param E P).eval P

lemma coeff_opposite (h : f.Fits (atom 0 + atom P)) : coeff f P = -coeff f 0 := by
  have : reflect (shift P (f * param E P)) = -(f * param E 0) := by
    simp [symmetry h]
  simpa only [coeff, eval_reflect, eval_shift, eval_neg, neg_zero, zero_add] using congrArg (fun g : FF E => g.eval 0) this

lemma coeff_eq (hf : f.Van P (-1)) (h : (g - f).Reg P) :
    coeff g P = coeff f P := by
  have hv := h.mul_right (jump_param E P).van
  unfold coeff
  rw [← sub_add_cancel g f, add_mul, eval_add (hv.reg (by decide))
    (show (f * param E P).Reg P from hf.mul (jump_param E P).van), hv.eval_eq, zero_add]

lemma pole_large (hn : P ≠ 0) (hp : E.rho w P * E.slack w ^ 32 < 1) (n) :
    1 ≤ w.v ((pole E n).eval P) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [pole]
  | one =>
    rw [pole, eval_inv, map_inv₀]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := DFunLike.coe (World.v w) (eval (u E) P)
     let q3 : ℝ := Tropic.Op.inv Mist.kit q2
     let q4 := Real.log q3
     let q5 := Real.log q2
     let q6 : ℝ := Tropic.Step.one Mist.kit
     let q7 : ℝ := Tropic.Op.sub Mist.kit (Real.log q6) q4
     let q8 := Geo.slack E w
     let q9 : ℝ := Tropic.Op.pow Mist.kit q8 32
     let q10 := Model.rho E.toModel w P
     let q11 := Real.log q10
     let q12 : ℝ := Tropic.Op.add Mist.kit q11 (Real.log q9)
     let q13 : ℝ := Tropic.Op.mul Mist.kit q10 q9
     let q14 := Real.log q13
     let q15 : ℝ := Tropic.Op.sub Mist.kit q12 q14
     let q16 : ℝ := Tropic.Op.pow Mist.kit q8 12
     let q17 := Real.log q16
     let q18 : ℝ := Tropic.Op.add Mist.kit q11 q17
     let q19 : ℝ := Tropic.Op.mul Mist.kit q10 q16
     let q20 := Real.log q19
     let q21 : ℝ := Tropic.Op.sub Mist.kit q18 q20
     let q22 : ℝ := Tropic.Op.add Mist.kit q5 q17
     let q23 : ℝ := Tropic.Op.mul Mist.kit q2 q16
     let q24 := Real.log q23
     let q25 : ℝ := Tropic.Op.sub Mist.kit q22 q24
     let q26 : (Tropic.Basis Mist.kit) := { base := 709, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q4) fun h => q5) (Tropic.fork Mist.kit 2 (fun h =>
                                              Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => q7) fun h => Real.log q6))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log q9) fun h => Real.log q8)
                                              (Tropic.fork Mist.kit 7 (fun h => q11) (Tropic.fork Mist.kit 8 (fun h => q12) fun h => q15)))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => q14) fun h =>
       Tropic.Op.sub Mist.kit (Real.log q6) q14) (Tropic.fork Mist.kit 12 (fun h => q17) (Tropic.fork Mist.kit 13 (fun h => q18) fun h => q21))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15 (fun h => q20) (Tropic.fork Mist.kit 16
       (fun h => Tropic.Op.sub Mist.kit q5 q20) fun h => q22)) (Tropic.fork Mist.kit 18 (fun h => q25) (Tropic.fork Mist.kit 19 (fun h => q24) fun h => Tropic.Op.sub Mist.kit q11 q24)))) }
     have q27 := Tropic.spot_intro Mist.kit q26 4 (Real.log q6) 709 rfl rfl
     have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q26 3 q7 709 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q26 0 q4 709 rfl rfl) _ _ q27 (Tropic.Op.subRow Mist.kit (Real.log q6) q4)
     have q29 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q28) 6
     have q30 := Tropic.Lin.rzPlus _ _ _ q29 _ (@Tropic.Lin.rzTimes _ q26 _ (@Tropic.Lin.rscale _ q26 _ _ (@Tropic.spot_intro _ q26 5 _ 709 rfl rfl) _ _ (@Tropic.spot_intro _ q26 6 _ 709 rfl rfl) 1 32 (@Mist.Rule.log_pow q8 32)) 6)
     have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 709 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 709 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 709 rfl rfl)
       (@Mist.Rule.log_inv q2)) 6) _ q30
     have q32 := Tropic.spot_intro Mist.kit q26 5 (Real.log q9) 709 rfl rfl
     have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q26 7 q11 709 rfl rfl) _ _ q32 _ _ (Tropic.spot_intro Mist.kit q26 8 q12 709 rfl rfl) (@Eq.refl ℝ q12)
     have q34 := Tropic.Lin.rzNeg Mist.kit q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 709 7)) (Tropic.Pack.spot (Nat.pow 709 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 709 8)))) q33
     have q35 := Tropic.spot_intro Mist.kit q26 10 q14 709 rfl rfl
     have q36 := Tropic.spot_intro Mist.kit q26 11 (Tropic.Op.sub Mist.kit (Real.log q6) q14) 709 rfl rfl
     have q37 := Tropic.Lin.radd _ _ _ _ q36 _ _ q35 _ _ q27 (Tropic.Op.subRow Mist.kit (Real.log q6) q14)
     have q38 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q37) 6
     have q39 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q26 9 q15 709 rfl rfl) _ _ q35 _ _ (Tropic.spot_intro Mist.kit q26 8 q12 709 rfl rfl) (Tropic.Op.subRow Mist.kit q12 q14)
     have q40 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q39 6) _ q38
     have q41 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q34 6) _ q40
     have q42 := Tropic.spot_intro Mist.kit q26 12 q17 709 rfl rfl
     have q43 := Tropic.spot_intro Mist.kit q26 6 (Real.log q8) 709 rfl rfl
     have q44 := Tropic.Lin.rscale Mist.kit q26 q17 (Tropic.Pack.spot (Nat.pow 709 12)) q42 (Real.log q8) (Tropic.Pack.spot (Nat.pow 709 6)) q43 1 12 (Mist.Rule.log_pow q8 12)
     have q45 := Tropic.Lin.rzNeg Mist.kit q26 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 709 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 709 6)) 12))) q44
     have q46 := Tropic.spot_intro Mist.kit q26 14 q21 709 rfl rfl
     have q47 := Tropic.spot_intro Mist.kit q26 15 q20 709 rfl rfl
     have q48 := Tropic.spot_intro Mist.kit q26 13 q18 709 rfl rfl
     have q49 := Tropic.Lin.radd Mist.kit q26 q21 (Tropic.Pack.spot (Nat.pow 709 14)) q46 q20 (Tropic.Pack.spot (Nat.pow 709 15)) q47 q18 (Tropic.Pack.spot (Nat.pow 709 13)) q48 (Tropic.Op.subRow Mist.kit q18 q20)
     have q50 := Tropic.Lin.rzNeg Mist.kit q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 709 14)) (Tropic.Pack.spot (Nat.pow 709 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 709 13)))) q49
     have q51 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q26 _ (@Tropic.Lin.radd _ q26 q11 _ (Tropic.spot_intro Mist.kit q26 7 q11 709 rfl rfl) q17 _ q42 q18 _ (@Tropic.spot_intro _ q26 13 q18 709 rfl rfl) rfl) 11) _
       (Tropic.Lin.rzTimes _ _ _ q50 11)
     have q52 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q45 16) _ q51
     have q53 := Tropic.spot_intro Mist.kit q26 16 (Tropic.Op.sub Mist.kit q5 q20) 709 rfl rfl
     have q54 := Tropic.Lin.radd _ _ _ _ q53 _ _ q47 _ _ (Tropic.spot_intro Mist.kit q26 1 q5 709 rfl rfl) (Tropic.Op.subRow Mist.kit q5 q20)
     have q55 := Tropic.spot_intro Mist.kit q26 17 q22 709 rfl rfl
     have q56 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q26 1 q5 709 rfl rfl) _ _ q42 _ _ q55 rfl
     have q57 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q54 11) _ (Tropic.Lin.rzTimes _ _ _ q56 5)
     have q58 := Tropic.spot_intro Mist.kit q26 18 q25 709 rfl rfl
     have q59 := Tropic.spot_intro Mist.kit q26 19 q24 709 rfl rfl
     have q60 := Tropic.Lin.radd Mist.kit q26 q25 (Tropic.Pack.spot (Nat.pow 709 18)) q58 q24 (Tropic.Pack.spot (Nat.pow 709 19)) q59 q22 (Tropic.Pack.spot (Nat.pow 709 17)) q55 (Tropic.Op.subRow Mist.kit q22 q24)
     have q61 := Tropic.Lin.rzNeg Mist.kit q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 709 18)) (Tropic.Pack.spot (Nat.pow 709 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 709 17)))) q60
     have q62 := Tropic.spot_intro Mist.kit q26 20 (Tropic.Op.sub Mist.kit q11 q24) 709 rfl rfl
     have q63 := Tropic.Lin.radd _ _ _ _ q62 _ _ q59 _ _ (Tropic.spot_intro Mist.kit q26 7 q11 709 rfl rfl) (Tropic.Op.subRow Mist.kit q11 q24)
     have q64 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q61 5) _ (Tropic.Lin.rzTimes _ _ _ q63 5)
     have q65 := Tropic.Lin.rzPlus _ _ _ q52 _ (Tropic.Lin.rzPlus _ _ _ q57 _ q64)
     have q66 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q31 _ q41) _ q65
     have q67 := Tropic.spot_intro Mist.kit q26 2 (Tropic.Step.zero Mist.kit) 709 rfl rfl
     have q68 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q69 := Tropic.Lin.ofGood Mist.kit q26 true q7 false (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 709 2)) q67 q68
     have q70 := Tropic.Lin.times Mist.kit q26 true q7 (Tropic.Pack.spot (Nat.pow 709 2)) q69 6
     have q71 := Tropic.Lin.plus Mist.kit q26 true q7 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 709 0)) (Tropic.Pack.spot (Nat.pow 709 1)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 709 2)))) 6) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 709 3)) (Tropic.Pack.spot (Nat.pow 709 0)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 709 4))))) 6) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 709 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 709 6)) 32))) 6))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 709 7)) (Tropic.Pack.spot (Nat.pow 709 5))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 709 8))))) 6) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 709 9)) (Tropic.Pack.spot (Nat.pow 709 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 709 8)))) 6)
       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 709 11)) (Tropic.Pack.spot (Nat.pow 709 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 709 4))))) 6)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 709 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 709 6)) 12)))) 16) (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 709 7)) (Tropic.Pack.spot (Nat.pow 709 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 709 13)))) 11) (Tropic.Pack.times (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 709 14)) (Tropic.Pack.spot (Nat.pow 709 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 709 13))))) 11))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 709 16)) (Tropic.Pack.spot (Nat.pow 709 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 709 1)))) 11) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 709 1)) (Tropic.Pack.spot (Nat.pow 709 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 709 17)))) 5)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 709 18)) (Tropic.Pack.spot (Nat.pow 709 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 709 17))))) 5) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 709 20))
       (Tropic.Pack.spot (Nat.pow 709 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 709 7)))) 5))))) (Tropic.Lin.ofZero _ _ true q7 _ q66) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 709 2)) 6) q70
     have q72 := Tropic.Step.of_zero Mist.kit (Real.log q6) true Real.log_one
     have q73 := Tropic.Lin.times Mist.kit q26 true q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 709 4))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q27 q72) 12
     have q76 := fun (q74 : Tropic.Good Mist.kit false false q10) => have q75 := (Iff.mp (@And.right _ _ (@And.right _ _ (@Model.rho_basic _ w P))) q74 :); (Iff.mp (Iff.refl (¬P = 0)) hn q75 :)
     have q78 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q23)) (Tropic.Op.leSub Mist.kit q10 q23) (@And.right _ _ (@And.right _ _ (@u_local E w P hp)))
     have q84 := fun (q77 : Tropic.Good Mist.kit false false q9) => have q79 := (@Iff.mp (Tropic.Good Mist.kit false false q9) (Tropic.Good Mist.kit false false q8) (Tropic.Step.pow_zero_link Mist.kit q8 q9 31 rfl) q77 :);
       have q80 := (@Iff.mpr (Tropic.Good Mist.kit false false q16) (Tropic.Good Mist.kit false false q8) (Tropic.Step.pow_zero_link Mist.kit q8 q16 11 rfl) q79 :); have q81 := (Tropic.Step.prod_sign _ q2 _ q23 rfl false _ (@And.left _ _
       (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q16 true q80) :); have q82 := (Tropic.Step.sign_zero Mist.kit q10 (@And.left _ _ (@Model.rho_basic _ w P)) (Mist.Rule.bridge_nn q10 q23 true q78 q81) :); have q83 := (Iff.mp
       (@And.right _ _ (@And.right _ _ (@Model.rho_basic _ w P))) q82 :); (Iff.mp (Iff.refl (¬P = 0)) hn q83 :)
     have q85 := Tropic.Step.prod_nz Mist.kit q10 q9 q13 rfl q76 q84
     have q86 := Tropic.Step.of_zero Mist.kit q15 true (Mist.Rule.log_mul _ _ _ rfl q85)
     have q87 := Tropic.Lin.ofGood Mist.kit q26 true q7 true q15 (Tropic.Pack.spot (Nat.pow 709 9)) (Tropic.spot_intro Mist.kit q26 9 q15 709 rfl rfl) q86
     have q88 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 709 9))) q87 6
     have q89 := Tropic.Lin.plus Mist.kit q26 true q7 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 709 4))) 12) q73 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 709 9))) 6) q88
     let q91 : ℝ := Tropic.Op.sub Mist.kit q6 q13
     have q94 := fun (q90 : ¬Tropic.Good Mist.kit true false q91) => have q92 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q91) (Tropic.Op.leSub Mist.kit q6 q13) (Tropic.Step.sign_cover _ _ q90) :);
       (@Iff.mp (q10 * q8 ^ 32 < 1 :) _ (Tropic.Op.ltNot Mist.kit q13 q6) hp q92 :)
     have q96 := Tropic.Step.prod_sign Mist.kit q10 q9 q13 rfl false false (@And.left _ _ (@Model.rho_basic _ w P)) (Tropic.Step.pow_even Mist.kit q8 q9 16 rfl)
     have q98 := fun (q95 : Tropic.Good Mist.kit true true q13) => Tropic.Step.prod_nz Mist.kit q10 q9 q13 rfl q76 q84 (Tropic.Step.sign_zero _ _ q96 q95)
     have q99 := Mist.Rule.bridge_l q6 q13 false (Classical.byContradiction q94) q98
     have q100 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 709 11)) (Tropic.Lin.ofGood _ _ true q7 false _ _ q36 q99) 6
     have q105 := fun (q101 : Tropic.Good Mist.kit false false q16) => have q102 := (Tropic.Step.prod_sign _ q2 _ q23 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q16 true q101) :);
       have q103 := (Tropic.Step.sign_zero Mist.kit q10 (@And.left _ _ (@Model.rho_basic _ w P)) (Mist.Rule.bridge_nn q10 q23 true q78 q102) :); have q104 := (Iff.mp (@And.right _ _ (@And.right _ _ (@Model.rho_basic _ w P))) q103 :);
       (Iff.mp (Iff.refl (¬P = 0)) hn q104 :)
     have q106 := Tropic.Step.prod_nz Mist.kit q10 q16 q19 rfl q76 q105
     have q107 := Tropic.Step.of_zero Mist.kit q21 false (Mist.Rule.log_mul _ _ _ rfl q106)
     have q108 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 709 14)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q46 q107) 11
     have q109 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q19)) (Tropic.Op.leSub Mist.kit q2 q19) (@And.left _ _ (@And.right _ _ (@u_local E w P hp)))
     have q114 := fun (q110 : Tropic.Good Mist.kit true true q2) => have q111 := (Tropic.Step.prod_sign Mist.kit q2 q16 q23 (@Eq.refl ℝ q23) true false q110 (Tropic.Step.pow_even Mist.kit q8 q16 6 rfl) :);
       have q112 := (Tropic.Step.sign_zero Mist.kit q10 (@And.left _ _ (@Model.rho_basic _ w P)) (Mist.Rule.bridge_nn q10 q23 true q78 q111) :); have q113 := (Iff.mp (@And.right _ _ (@And.right _ _ (@Model.rho_basic _ w P))) q112 :);
       (Iff.mp (Iff.refl (¬P = 0)) hn q113 :)
     have q115 := Tropic.Lin.ofGood _ _ true q7 true _ _ q53 (Mist.Rule.bridge_lr q2 q19 false q109 q114)
     have q116 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 709 16))) q115 11
     have q118 := Tropic.Step.inv_good Mist.kit q2 q3 rfl true true
     have q119 := Tropic.Step.inv_good Mist.kit q2 q3 rfl false false
     have q124 := fun (q117 : Tropic.Good Mist.kit false false q2) => have q120 := (Tropic.Step.of_zero Mist.kit q3 true (Iff.mpr q119 q117) :); have q121 := (Tropic.Step.prod_sign Mist.kit q2 q16 q23 (@Eq.refl ℝ q23) true false
       (Iff.mp q118 q120) (Tropic.Step.pow_even Mist.kit q8 q16 6 rfl) :); have q122 := (Tropic.Step.sign_zero Mist.kit q10 (@And.left _ _ (@Model.rho_basic _ w P)) (Mist.Rule.bridge_nn q10 q23 true q78 q121) :); have q123 := (Iff.mp
       (@And.right _ _ (@And.right _ _ (@Model.rho_basic _ w P))) q122 :); (Iff.mp (Iff.refl (¬P = 0)) hn q123 :)
     have q125 := Tropic.Step.prod_nz Mist.kit q2 q16 q23 rfl q124 q105
     have q126 := Tropic.Step.of_zero Mist.kit q25 false (Mist.Rule.log_mul _ _ _ rfl q125)
     have q127 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 709 18)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q58 q126) 5
     have q131 := fun (q128 : Tropic.Good Mist.kit true true q10) => have q129 := (Tropic.Step.sign_zero Mist.kit q10 (@And.left _ _ (@Model.rho_basic _ w P)) q128 :); have q130 := (Iff.mp (@And.right _ _ (@And.right _ _
       (@Model.rho_basic _ w P))) q129 :); (Iff.mp (Iff.refl (¬P = 0)) hn q130 :)
     have q132 := Tropic.Lin.ofGood _ _ true q7 true _ _ q62 (Mist.Rule.bridge_lr q10 q23 false q78 q131)
     have q133 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 709 20))) q132 5
     have q134 := Tropic.Lin.plus _ _ _ _ _ q116 _ (Tropic.Lin.plus _ _ _ _ _ q127 _ q133)
     have q135 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q100 _ q108) _ q134
     have q136 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q71 _ q89) _ q135
     let q138 : ℝ := Tropic.Op.sub Mist.kit q6 q3
     have q145 := fun (q141 : Tropic.Good Mist.kit true true q3) => have q142 := (Tropic.Step.prod_sign Mist.kit q2 q16 q23 (@Eq.refl ℝ q23) true false (Iff.mp q118 q141) (Tropic.Step.pow_even Mist.kit q8 q16 6 rfl) :);
       have q143 := (Tropic.Step.sign_zero Mist.kit q10 (@And.left _ _ (@Model.rho_basic _ w P)) (Mist.Rule.bridge_nn q10 q23 true q78 q142) :); have q144 := (Iff.mp (@And.right _ _ (@And.right _ _ (@Model.rho_basic _ w P))) q143 :);
       (Iff.mp (Iff.refl (¬P = 0)) hn q144 :)
     have q147 := fun (q1 : ¬1 ≤ q2⁻¹) => have q140 := (fun (q137 : Tropic.Good Mist.kit true true q138) => have q139 := (@Iff.mpr (1 ≤ q2⁻¹) (Tropic.Good Mist.kit true true q138) (Tropic.Op.leSub Mist.kit q6 q3) q137 :); (q1 q139 :) :);
       (Tropic.Lin.finish Mist.kit q26 true q7 true (Tropic.Pack.spot (Nat.pow 709 3)) (@Tropic.spot_intro _ _ 3 _ 709 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 709 0)) (Tropic.Pack.spot (Nat.pow 709 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 709 2)))) 6) (Tropic.Pack.plus (Tropic.Pack.times
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 709 3)) (Tropic.Pack.spot (Nat.pow 709 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 709 4))))) 6) (Tropic.Pack.times (Tropic.Pack.plus
          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 709 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 709 6)) 32))) 6))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 709 7)) (Tropic.Pack.spot (Nat.pow 709 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 709 8))))) 6) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 709 9)) (Tropic.Pack.spot (Nat.pow 709 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 709 8)))) 6) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 709 11))
          (Tropic.Pack.spot (Nat.pow 709 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 709 4))))) 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
          (Nat.pow 709 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 709 6)) 12)))) 16) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 709 7)) (Tropic.Pack.spot
          (Nat.pow 709 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 709 13)))) 11) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 709 14)) (Tropic.Pack.spot (Nat.pow 709 15)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 709 13))))) 11))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 709 16)) (Tropic.Pack.spot (Nat.pow 709 15)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 709 1)))) 11) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 709 1)) (Tropic.Pack.spot (Nat.pow 709 12))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 709 17)))) 5)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 709 18)) (Tropic.Pack.spot (Nat.pow 709 19))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 709 17))))) 5) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 709 20)) (Tropic.Pack.spot (Nat.pow 709 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 709 7)))) 5)))))
          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 709 2)) 6)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 709 4))) 12) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 709 9))) 6)))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 709 11)) 6) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 709 14)) 11)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 709 16))) 11) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 709 18)) 5) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 709 20))) 5))))) q136 5 (@Tropic.checked _ q26 _ 709 rfl rfl)
          (Mist.Rule.bridge_s q6 q3 false q140 q145) :)
     exact Classical.byContradiction q147)
  | more n h _ =>
    have hj : (pole E n).Jump P 0 := by
      rw [jump_zero_iff, ← w.v.pos_iff]; exact one_pos.trans_le h
    rw [pole, eval_mul (reg_x hn) hj.reg, map_mul]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := DFunLike.coe (World.v w) (eval (x E) P)
     let q3 := DFunLike.coe (World.v w) (eval (pole E n) P)
     let q4 := q2 * q3
     let q5 := Real.log q2
     let q6 := Real.log q3
     let q7 : ℝ := Tropic.Op.add Mist.kit q5 q6
     let q8 : ℝ := Tropic.Op.mul Mist.kit q2 q3
     let q9 := Real.log q8
     let q10 : ℝ := Tropic.Op.sub Mist.kit q7 q9
     let q11 : ℝ := Tropic.Step.one Mist.kit
     let q12 : ℝ := Tropic.Op.sub Mist.kit (Real.log q11) q9
     let q13 := Geo.slack E w
     let q14 : ℝ := Tropic.Op.pow Mist.kit q13 32
     let q15 := Model.rho E.toModel w P
     let q16 := Real.log q15
     let q17 : ℝ := Tropic.Op.add Mist.kit q16 (Real.log q14)
     let q18 : ℝ := Tropic.Op.mul Mist.kit q15 q14
     let q19 := Real.log q18
     let q20 : ℝ := Tropic.Op.sub Mist.kit q17 q19
     let q21 : ℝ := Tropic.Op.pow Mist.kit q15 2
     let q22 : ℝ := Tropic.Op.add Mist.kit q5 (Real.log q21)
     let q23 : ℝ := Tropic.Op.mul Mist.kit q2 q21
     let q24 := Real.log q23
     let q25 : ℝ := Tropic.Op.sub Mist.kit q22 q24
     let q26 : ℝ := Tropic.Op.pow Mist.kit q13 3
     let q27 : ℝ := Tropic.Op.add Mist.kit q24 (Real.log q26)
     let q28 : ℝ := Tropic.Op.mul Mist.kit q23 q26
     let q29 := Real.log q28
     let q30 : ℝ := Tropic.Op.sub Mist.kit q27 q29
     let q31 : (Tropic.Basis Mist.kit) := { base := 1689, env := Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => q6) fun h => q7))
                                              (Tropic.fork Mist.kit 3 (fun h => q10) (Tropic.fork Mist.kit 4 (fun h => q9) fun h => q12))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q11) (Tropic.fork Mist.kit 7
                                              (fun h => Real.log q14) fun h => Real.log q13)) (Tropic.fork Mist.kit 9 (fun h => q16) (Tropic.fork Mist.kit 10 (fun h => q17) fun h => q20)))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 14
       (Tropic.fork Mist.kit 12 (fun h => q19) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q11) q19) fun h => Real.log q21)) (Tropic.fork Mist.kit 15 (fun h => q22) (Tropic.fork Mist.kit 16 (fun h => q25) fun h =>
       q24))) (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 18 (fun h => Real.log q26) (Tropic.fork Mist.kit 19 (fun h => q27) fun h => q30)) (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 21 (fun h => q29) fun h => Tropic.Op.sub Mist.kit
       (Real.log q11) q29) (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit (Real.log q11) q6) fun h => Tropic.Op.sub Mist.kit q16 (Real.log q11))))) }
     have q32 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q31 0 q5 1689 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q31 1 q6 1689 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q31 2 q7 1689 rfl rfl) (@Eq.refl ℝ q7)
     have q33 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q32) 32
     have q34 := Tropic.spot_intro Mist.kit q31 3 q10 1689 rfl rfl
     have q35 := Tropic.Lin.radd Mist.kit q31 q10 (Tropic.Pack.spot (Nat.pow 1689 3)) q34 q9 (Tropic.Pack.spot (Nat.pow 1689 4)) (Tropic.spot_intro Mist.kit q31 4 q9 1689 rfl rfl) q7 (Tropic.Pack.spot (Nat.pow 1689 2))
       (Tropic.spot_intro Mist.kit q31 2 q7 1689 rfl rfl) (Tropic.Op.subRow Mist.kit q7 q9)
     have q36 := Tropic.Lin.rzTimes Mist.kit q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1689 3)) (Tropic.Pack.spot (Nat.pow 1689 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1689 2)))) q35 32
     have q37 := Tropic.spot_intro Mist.kit q31 5 q12 1689 rfl rfl
     have q38 := Tropic.spot_intro Mist.kit q31 6 (Real.log q11) 1689 rfl rfl
     have q39 := Tropic.Lin.radd _ _ _ _ q37 _ _ (Tropic.spot_intro Mist.kit q31 4 q9 1689 rfl rfl) _ _ q38 (Tropic.Op.subRow Mist.kit (Real.log q11) q9)
     have q40 := Tropic.Lin.rzNeg Mist.kit q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1689 5)) (Tropic.Pack.spot (Nat.pow 1689 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1689 6)))) q39
     have q41 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q40 32) _ (@Tropic.Lin.rzTimes _ q31 _ (@Tropic.Lin.rscale _ q31 _ _ (@Tropic.spot_intro _ q31 7 _ 1689 rfl rfl) _ _ (@Tropic.spot_intro _ q31 8 _ 1689 rfl rfl) 1 32
       (@Mist.Rule.log_pow q13 32)) 3)
     have q42 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q33 _ q36) _ q41
     have q43 := Tropic.spot_intro Mist.kit q31 9 q16 1689 rfl rfl
     have q44 := Tropic.spot_intro Mist.kit q31 7 (Real.log q14) 1689 rfl rfl
     have q45 := Tropic.spot_intro Mist.kit q31 10 q17 1689 rfl rfl
     have q46 := Tropic.Lin.radd _ _ _ _ q43 _ _ q44 _ _ q45 (@Eq.refl ℝ q17)
     have q47 := Tropic.Lin.rzNeg Mist.kit q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1689 9)) (Tropic.Pack.spot (Nat.pow 1689 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1689 10)))) q46
     have q48 := Tropic.spot_intro Mist.kit q31 11 q20 1689 rfl rfl
     have q49 := Tropic.spot_intro Mist.kit q31 12 q19 1689 rfl rfl
     have q50 := Tropic.Lin.radd _ _ _ _ q48 _ _ q49 _ _ q45 (Tropic.Op.subRow Mist.kit q17 q19)
     have q51 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q47 3) _ (Tropic.Lin.rzTimes _ _ _ q50 3)
     have q52 := Tropic.spot_intro Mist.kit q31 13 (Tropic.Op.sub Mist.kit (Real.log q11) q19) 1689 rfl rfl
     have q53 := Tropic.Lin.radd _ _ _ _ q52 _ _ q49 _ _ q38 (Tropic.Op.subRow Mist.kit (Real.log q11) q19)
     have q54 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q53) 3
     have q55 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q31 _ (@Tropic.Lin.rscale _ q31 _ _ (@Tropic.spot_intro _ q31 14 _ 1689 rfl rfl) q16 _ q43 1 2 (@Mist.Rule.log_pow q15 2))) 32
     have q56 := Tropic.Lin.rzPlus _ _ _ q51 _ (Tropic.Lin.rzPlus _ _ _ q54 _ q55)
     have q57 := Tropic.spot_intro Mist.kit q31 16 q25 1689 rfl rfl
     have q58 := Tropic.spot_intro Mist.kit q31 17 q24 1689 rfl rfl
     have q59 := Tropic.spot_intro Mist.kit q31 15 q22 1689 rfl rfl
     have q60 := Tropic.Lin.radd Mist.kit q31 q25 (Tropic.Pack.spot (Nat.pow 1689 16)) q57 q24 (Tropic.Pack.spot (Nat.pow 1689 17)) q58 q22 (Tropic.Pack.spot (Nat.pow 1689 15)) q59 (Tropic.Op.subRow Mist.kit q22 q24)
     have q61 := Tropic.Lin.rzNeg Mist.kit q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1689 16)) (Tropic.Pack.spot (Nat.pow 1689 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1689 15)))) q60
     have q62 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q31 _ (@Tropic.Lin.radd _ q31 q5 _ (Tropic.spot_intro Mist.kit q31 0 q5 1689 rfl rfl) _ _ (@Tropic.spot_intro _ q31 14 _ 1689 rfl rfl) q22 _
       (@Tropic.spot_intro _ q31 15 q22 1689 rfl rfl) rfl) 32) _ (Tropic.Lin.rzTimes _ _ _ q61 32)
     have q63 := Tropic.spot_intro Mist.kit q31 18 (Real.log q26) 1689 rfl rfl
     have q64 := Tropic.spot_intro Mist.kit q31 8 (Real.log q13) 1689 rfl rfl
     have q65 := Tropic.Lin.rscale Mist.kit q31 (Real.log q26) (Tropic.Pack.spot (Nat.pow 1689 18)) q63 (Real.log q13) (Tropic.Pack.spot (Nat.pow 1689 8)) q64 1 3 (Mist.Rule.log_pow q13 3)
     have q66 := Tropic.Lin.rzNeg Mist.kit q31 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1689 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1689 8)) 3))) q65
     have q67 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q66 32) _ (@Tropic.Lin.rzTimes _ q31 _ (@Tropic.Lin.radd _ q31 q24 _ q58 _ _ q63 q27 _ (@Tropic.spot_intro _ q31 19 q27 1689 rfl rfl) rfl) 32)
     have q68 := Tropic.spot_intro Mist.kit q31 20 q30 1689 rfl rfl
     have q69 := Tropic.spot_intro Mist.kit q31 21 q29 1689 rfl rfl
     have q70 := Tropic.spot_intro Mist.kit q31 19 q27 1689 rfl rfl
     have q71 := Tropic.Lin.radd Mist.kit q31 q30 (Tropic.Pack.spot (Nat.pow 1689 20)) q68 q29 (Tropic.Pack.spot (Nat.pow 1689 21)) q69 q27 (Tropic.Pack.spot (Nat.pow 1689 19)) q70 (Tropic.Op.subRow Mist.kit q27 q29)
     have q72 := Tropic.Lin.rzNeg Mist.kit q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1689 20)) (Tropic.Pack.spot (Nat.pow 1689 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1689 19)))) q71
     have q73 := Tropic.spot_intro Mist.kit q31 22 (Tropic.Op.sub Mist.kit (Real.log q11) q29) 1689 rfl rfl
     have q74 := Tropic.Lin.radd _ _ _ _ q73 _ _ q69 _ _ q38 (Tropic.Op.subRow Mist.kit (Real.log q11) q29)
     have q75 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q72 32) _ (Tropic.Lin.rzTimes _ _ _ q74 32)
     have q76 := Tropic.spot_intro Mist.kit q31 23 (Tropic.Op.sub Mist.kit (Real.log q11) q6) 1689 rfl rfl
     have q77 := Tropic.Lin.radd _ _ _ _ q76 _ _ (Tropic.spot_intro Mist.kit q31 1 q6 1689 rfl rfl) _ _ q38 (Tropic.Op.subRow Mist.kit (Real.log q11) q6)
     have q78 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q31 24 _ 1689 rfl rfl) _ _ q38 _ _ q43 (Tropic.Op.subRow Mist.kit q16 (Real.log q11))
     have q79 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q77 32) _ (Tropic.Lin.rzTimes _ _ _ q78 61)
     have q80 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q62 _ q67) _ (Tropic.Lin.rzPlus _ _ _ q75 _ q79)
     have q81 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q42 _ q56) _ q80
     let q84 : ℝ := Tropic.Op.sub Mist.kit q11 q18
     let q86 := q15 * q13 ^ 32
     have q88 := fun (q83 : Tropic.Good Mist.kit true true q84) => have q85 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q84) (Tropic.Op.leSub Mist.kit q11 q18) q83 :); (@Iff.mp (q86 < 1) _ (Tropic.Op.ltNot Mist.kit q18 q11) hp q85 :)
     have q89 := Tropic.Step.prod_sign Mist.kit q15 q14 q18 rfl false false (@And.left _ _ (@Model.rho_basic _ w P)) (Tropic.Step.pow_even Mist.kit q13 q14 16 rfl)
     have q93 := @Iff.mp (q15 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q15 q11)) (Tropic.Op.leSub Mist.kit q15 q11) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w P)))
     have q95 := fun (q92 : ¬Tropic.Good Mist.kit true false q11) => Mist.Rule.bridge_np q15 q11 true q93 q92 (@And.left _ _ (@Model.rho_basic _ w P))
     have q96 := @Iff.mp (1 ≤ q13) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q13)) (Tropic.Op.leSub Mist.kit q11 q13) (And.left (Geo.slack_basic E w))
     have q98 := fun (q91 : ¬Tropic.Good Mist.kit true false q13) => Mist.Rule.bridge_np q11 q13 true q96 q91 (Classical.byContradiction q95)
     have q99 := Iff.mpr (Tropic.Step.pow_odd Mist.kit q13 q26 1 rfl false) (Classical.byContradiction q98)
     have q100 := @Iff.mp (1 ≤ q2 * q15 ^ 2 * q13 ^ 3 :) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q28)) (Tropic.Op.leSub Mist.kit q11 q28) (x_lower hn hp)
     have q102 := fun (q82 : Tropic.Good Mist.kit false false q2) => have q90 := (Tropic.Step.prod_sign Mist.kit q2 q21 q23 (@Eq.refl ℝ q23) true false (Tropic.Step.of_zero Mist.kit q2 true q82)
       (Tropic.Step.pow_even Mist.kit q15 q21 1 rfl) :); have q101 := (Mist.Rule.bridge_nn q11 q28 true q100 (Tropic.Step.prod_sign _ _ _ _ rfl true _ q90 q99) :); (Mist.Rule.bridge_pn q11 q18 false q88 q89 q101 :)
     have q104 := @Iff.mp (1 ≤ q3) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q3)) (Tropic.Op.leSub Mist.kit q11 q3) h
     have q106 := fun (q103 : Tropic.Good Mist.kit false false q3) => have q105 := (Mist.Rule.bridge_nn q11 q3 true q104 (Tropic.Step.of_zero Mist.kit q3 true q103) :); (Mist.Rule.bridge_pn q11 q18 false q88 q89 q105 :)
     have q107 := Tropic.Step.prod_nz Mist.kit q2 q3 q8 rfl q102 q106
     have q108 := Tropic.Step.of_zero Mist.kit q10 true (Mist.Rule.log_mul _ _ _ rfl q107)
     have q109 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1689 3))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q34 q108) 32
     have q110 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q81) _ q109
     have q111 := Tropic.Step.of_zero Mist.kit (Real.log q11) true Real.log_one
     have q112 := Tropic.Lin.times Mist.kit q31 true q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1689 6))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q38 q111) 32
     have q118 := fun (q113 : Tropic.Good Mist.kit false false q15) => have q114 := (@Iff.mpr (Tropic.Good Mist.kit false false q21) (Tropic.Good Mist.kit false false q15) (Tropic.Step.pow_zero_link Mist.kit q15 q21 1 rfl) q113 :);
       have q115 := (Tropic.Step.prod_sign _ q2 _ q23 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q21 true q114) :); have q116 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q115 q99 :);
       (Mist.Rule.bridge_pn q11 q18 false q88 q89 (Mist.Rule.bridge_nn q11 q28 true q100 q116) :)
     have q120 := Tropic.Step.prod_sign Mist.kit q2 q21 q23 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.pow_even Mist.kit q15 q21 1 rfl)
     have q121 := Tropic.Step.pow_zero_link Mist.kit q13 q14 31 rfl
     have q126 := fun (q119 : Tropic.Good Mist.kit false false q14) => have q122 := (@Iff.mp (Tropic.Good Mist.kit false false q14) (Tropic.Good Mist.kit false false q13) q121 q119 :); have q123 := (Iff.mpr
       (Tropic.Step.pow_odd Mist.kit q13 q26 1 rfl true) (Tropic.Step.of_zero Mist.kit q13 true q122) :); have q124 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q120 q123 :);
       (Mist.Rule.bridge_pn q11 q18 false q88 q89 (Mist.Rule.bridge_nn q11 q28 true q100 q124) :)
     have q127 := Tropic.Step.prod_nz Mist.kit q15 q14 q18 rfl q118 q126
     have q128 := Tropic.Step.of_zero Mist.kit q20 true (Mist.Rule.log_mul _ _ _ rfl q127)
     have q129 := Tropic.Lin.ofGood Mist.kit q31 true q12 true q20 (Tropic.Pack.spot (Nat.pow 1689 11)) q48 q128
     have q130 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1689 11))) q129 3
     have q134 := fun (q131 : ¬Tropic.Good Mist.kit true false q84) => have q132 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q84) (Tropic.Op.leSub Mist.kit q11 q18) (Tropic.Step.sign_cover _ _ q131) :);
       (@Iff.mp (q86 < 1) _ (Tropic.Op.ltNot Mist.kit q18 q11) hp q132 :)
     have q137 := fun (q135 : Tropic.Good Mist.kit true true q18) => Tropic.Step.prod_nz Mist.kit q15 q14 q18 rfl q118 q126 (Tropic.Step.sign_zero _ _ q89 q135)
     have q138 := Mist.Rule.bridge_l q11 q18 false (Classical.byContradiction q134) q137
     have q139 := Tropic.Lin.ofGood _ _ true q12 false _ _ q52 q138
     have q140 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 1689 13)) q139 3
     have q141 := Tropic.Lin.plus Mist.kit q31 true q12 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1689 6))) 32) q112 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1689 11))) 3)
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1689 13)) 3)) (Tropic.Lin.plus _ _ _ _ _ q130 _ q140)
     have q146 := fun (q142 : Tropic.Good Mist.kit false false q21) => have q143 := (Tropic.Step.prod_sign _ q2 _ q23 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q21 true q142) :);
       have q144 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q143 q99 :); (Mist.Rule.bridge_pn q11 q18 false q88 q89 (Mist.Rule.bridge_nn q11 q28 true q100 q144) :)
     have q147 := Tropic.Step.prod_nz Mist.kit q2 q21 q23 rfl q102 q146
     have q148 := Tropic.Step.of_zero Mist.kit q25 false (Mist.Rule.log_mul _ _ _ rfl q147)
     have q149 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 1689 16)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q57 q148) 32
     have q155 := fun (q150 : Tropic.Good Mist.kit false false q26) => have q151 := (@Iff.mp (Tropic.Good Mist.kit false false q26) (Tropic.Good Mist.kit false false q13) (Tropic.Step.pow_zero_link Mist.kit q13 q26 2 rfl) q150 :);
       have q152 := (Iff.mpr (Tropic.Step.pow_odd Mist.kit q13 q26 1 rfl true) (Tropic.Step.of_zero Mist.kit q13 true q151) :); have q153 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q120 q152 :);
       (Mist.Rule.bridge_pn q11 q18 false q88 q89 (Mist.Rule.bridge_nn q11 q28 true q100 q153) :)
     have q156 := Tropic.Step.prod_nz Mist.kit q23 q26 q28 (@Eq.refl ℝ q28) q147 q155
     have q157 := Tropic.Step.of_zero Mist.kit q30 false (Mist.Rule.log_mul _ _ _ rfl q156)
     have q158 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 1689 20)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q68 q157) 32
     have q159 := Mist.Rule.bridge_lr q11 q28 false q100 (Mist.Rule.bridge_pn q11 q18 false q88 q89)
     have q160 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1689 22))) (Tropic.Lin.ofGood _ _ true q12 true _ _ q73 q159) 32
     have q161 := Mist.Rule.bridge_lr q11 q3 false q104 (Mist.Rule.bridge_pn q11 q18 false q88 q89)
     have q162 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1689 23))) (Tropic.Lin.ofGood _ _ true q12 true _ _ q76 q161) 32
     have q166 := fun (q163 : Tropic.Good Mist.kit true true q15) => have q164 := (Tropic.Step.prod_sign Mist.kit q15 q14 q18 (@Eq.refl ℝ q18) true false q163 (Tropic.Step.pow_even Mist.kit q13 q14 16 rfl) :);
       (Tropic.Step.prod_nz Mist.kit q15 q14 q18 rfl q118 q126 (Tropic.Step.sign_zero _ _ q89 q164) :)
     have q167 := Tropic.spot_intro Mist.kit q31 24 (Tropic.Op.sub Mist.kit q16 (Real.log q11)) 1689 rfl rfl
     have q168 := Tropic.Lin.ofGood _ _ true q12 true _ _ q167 (Mist.Rule.bridge_lr q15 q11 false q93 q166)
     have q169 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1689 24))) q168 61
     have q170 := Tropic.Lin.plus Mist.kit q31 true q12 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1689 23))) 32) q162 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1689 24))) 61) q169
     have q171 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q149 _ q158) _ (Tropic.Lin.plus _ _ _ _ _ q160 _ q170)
     have q172 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q110 _ q141) _ q171
     let q174 : ℝ := Tropic.Op.sub Mist.kit q11 q8
     have q178 := Tropic.Step.prod_sign Mist.kit q2 q3 q8 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
     have q180 := fun (q177 : Tropic.Good Mist.kit true true q8) => Tropic.Step.prod_nz Mist.kit q2 q3 q8 rfl q102 q106 (Tropic.Step.sign_zero _ _ q178 q177)
     have q182 := fun (q1 : ¬1 ≤ q4) => have q176 := (fun (q173 : Tropic.Good Mist.kit true true q174) => have q175 := (@Iff.mpr (1 ≤ q4) (Tropic.Good Mist.kit true true q174) (Tropic.Op.leSub Mist.kit q11 q8) q173 :); (q1 q175 :) :);
       (Tropic.Lin.finish Mist.kit q31 true q12 true (Tropic.Pack.spot (Nat.pow 1689 5)) (@Tropic.spot_intro _ _ 5 _ 1689 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1689 0)) (Tropic.Pack.spot (Nat.pow 1689 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1689 2))))) 32)
          (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1689 3)) (Tropic.Pack.spot (Nat.pow 1689 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1689 2)))) 32)) (Tropic.Pack.plus (Tropic.Pack.times
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1689 5)) (Tropic.Pack.spot (Nat.pow 1689 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1689 6))))) 32) (Tropic.Pack.times (Tropic.Pack.plus
          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1689 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1689 8)) 32))) 3))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1689 9)) (Tropic.Pack.spot (Nat.pow 1689 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1689 10))))) 3) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 1689 11)) (Tropic.Pack.spot (Nat.pow 1689 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1689 10)))) 3)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 1689 13)) (Tropic.Pack.spot (Nat.pow 1689 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1689 6))))) 3) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
          (Nat.pow 1689 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1689 9)) 2)))) 32)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 1689 0)) (Tropic.Pack.spot (Nat.pow 1689 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1689 15)))) 32) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 1689 16)) (Tropic.Pack.spot (Nat.pow 1689 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1689 15))))) 32)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
          (Nat.pow 1689 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1689 8)) 3)))) 32) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1689 17)) (Tropic.Pack.spot
          (Nat.pow 1689 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1689 19)))) 32))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1689 20))
          (Tropic.Pack.spot (Nat.pow 1689 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1689 19))))) 32) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1689 22)) (Tropic.Pack.spot (Nat.pow 1689 21)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1689 6)))) 32)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1689 23)) (Tropic.Pack.spot (Nat.pow 1689 1))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 1689 6)))) 32) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1689 24)) (Tropic.Pack.spot (Nat.pow 1689 6))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 1689 9)))) 61))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1689 3))) 32)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1689 6))) 32) (Tropic.Pack.plus
          (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1689 11))) 3) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1689 13)) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
          (Nat.pow 1689 16)) 32) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1689 20)) 32)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1689 22))) 32) (Tropic.Pack.plus (Tropic.Pack.times
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1689 23))) 32) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1689 24))) 61))))) q172 31 (@Tropic.checked _ q31 _ 1689 rfl rfl)
          (Mist.Rule.bridge_s q11 q8 false q176 q180) :)
     exact Classical.byContradiction q182)

variable {D : Disk E w}

lemma peel_ratio (h : D.Tiny) (h0 : D.center = 0) (n) :
    ∃ k, D.Holds k (E.slack w ^ 27) ∧ k * pole E n = u E * pole E (n+1) := by
  rcases pole_ratio E n with e|e
  · refine ⟨1, ⟨fun _ => reg_one _, fun _ => by rw [eval_one]; (set_option backward.isDefEq.respectTransparency false in
                                                                let q2 := DFunLike.coe (World.v w) 1
                                                                let q3 := Geo.slack E w
                                                                let q4 : ℝ := Tropic.Op.pow Mist.kit q3 27
                                                                let q5 := Real.log q4
                                                                let q6 := Real.log q2
                                                                let q7 : ℝ := Tropic.Op.sub Mist.kit q6 q5
                                                                let q8 : ℝ := Tropic.Step.one Mist.kit
                                                                let q9 : (Tropic.Basis Mist.kit) := { base := 169, env := Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h =>
                                                                                                        q7)) (Tropic.fork Mist.kit 3 (fun h => q6) (Tropic.fork Mist.kit 4 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q8)
                                                                  (Real.log q3))) }
                                                                have q10 := Tropic.spot_intro Mist.kit q9 1 (Real.log q3) 169 rfl rfl
                                                                have q11 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro Mist.kit q9 0 q5 169 rfl rfl) _ _ q10 _ _ (Mist.Rule.log_pow q3 27)
                                                                have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q9 2 q7 169 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q9 0 q5 169 rfl rfl) _ _
                                                                  (Tropic.spot_intro Mist.kit q9 3 q6 169 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q5)
                                                                have q13 := Tropic.Lin.rzNeg Mist.kit q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 169 2)) (Tropic.Pack.spot (Nat.pow 169 0))) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 169 3)))) q12
                                                                have q14 := Tropic.spot_intro Mist.kit q9 4 (Real.log q8) 169 rfl rfl
                                                                have q15 := Mist.Rule.eq_log _ q8 (@Mist.Abs.one ℂ Complex.instField (World.v w))
                                                                have q16 := Tropic.Lin.req Mist.kit q9 q6 (Tropic.Pack.spot (Nat.pow 169 3)) (Tropic.spot_intro Mist.kit q9 3 q6 169 rfl rfl) (Real.log q8) (Tropic.Pack.spot
                                                                  (Nat.pow 169 4)) q14 q15
                                                                have q17 := Tropic.Lin.rzNeg Mist.kit q9 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 169 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 169 4)))) q16
                                                                have q18 := Tropic.Op.subRow Mist.kit (Real.log q8) (Real.log q3)
                                                                have q19 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q9 5 _ 169 rfl rfl) _ _ q10 _ _ q14 q18
                                                                have q20 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzTimes _ _ _ q19 27)
                                                                have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q11 _ q13) _ q20
                                                                have q22 := Tropic.Step.of_zero Mist.kit (Real.log q8) false Real.log_one
                                                                have q23 := Tropic.Lin.times Mist.kit q9 true q7 (Tropic.Pack.spot (Nat.pow 169 4)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q14 q22) 26
                                                                let q26 : ℝ := Tropic.Op.sub Mist.kit q2 q4
                                                                have q30 := @Iff.mp (1 ≤ q3) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q3)) (Tropic.Op.leSub Mist.kit q8 q3) (And.left (Geo.slack_basic E w))
                                                                have q31 := Mist.Rule.eq_sign _ q8 false (@Mist.Abs.one ℂ Complex.instField (World.v w))
                                                                have q32 := @Iff.mp (Tropic.Good Mist.kit true false q2) (Tropic.Good Mist.kit true false q8) q31 (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
                                                                have q33 := fun (q29 : ¬Tropic.Good Mist.kit true false q3) => Mist.Rule.bridge_np q8 q3 true q30 q29 q32
                                                                have q34 := Iff.mpr (Tropic.Step.pow_odd Mist.kit q3 q4 13 rfl false) (Classical.byContradiction q33)
                                                                have q37 := Tropic.spot_intro Mist.kit q9 5 (Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q3)) 169 rfl rfl
                                                                have q43 := Mist.Rule.eq_sign _ q8 true (@Mist.Abs.one ℂ Complex.instField (World.v w))
                                                                have q48 := fun (q1 : (¬q2 ≤ q3 ^ 27 :)) => have q28 := (fun (q25 : Tropic.Good Mist.kit true true q26) => have q27 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q26)
                                                                  (Tropic.Op.leSub Mist.kit q2 q4) q25 :); (q1 q27 :) :); have q36 := (fun (q24 : Tropic.Good Mist.kit true true q8) => Mist.Rule.bridge_pn q2 q4 false q28 q34 (@Iff.mpr _ _
                                                                  (@Mist.Rule.eq_sign q2 q8 _ (@Mist.Abs.one ℂ Complex.instField (World.v w))) q24) :); have q38 := (Tropic.Lin.ofGood _ _ true q7 true _ _ q37
                                                                  (Mist.Rule.bridge_lr q8 q3 false q30 q36) :); have q39 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 169 5))) q38 27 :);
                                                                  have q40 := (Tropic.Lin.plus Mist.kit q9 true q7 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 169 4)) 26) q23 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 169 5))) 27) q39 :); have q41 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q21) _ q40 :); have q46 := (fun
                                                                  (q42 : Tropic.Good Mist.kit true true q4) => have q44 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q3 q4 13 rfl true) q42 :); have q45 := (@Iff.mpr
                                                                  (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q8) q43 (Mist.Rule.bridge_nn q8 q3 true q30 q44) :); (Mist.Rule.bridge_pn q2 q4 false q28 q34 q45 :) :);
                                                                  (Tropic.Lin.finish Mist.kit q9 true q7 true (Tropic.Pack.spot (Nat.pow 169 2)) (@Tropic.spot_intro _ _ 2 _ 169 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 169 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 169 1)) 27))) (Tropic.Pack.swap
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 169 2)) (Tropic.Pack.spot (Nat.pow 169 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 169 3))))))
                                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 169 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 169 4))))) (Tropic.Pack.times
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 169 5)) (Tropic.Pack.spot (Nat.pow 169 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 169 4)))) 27)))
                                                                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 169 4)) 26) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 169 5))) 27))) q41 0
                                                                     (@Tropic.checked _ q9 _ 169 rfl rfl) (Mist.Rule.bridge_s q2 q4 false q28 q46) :)
                                                                exact Classical.byContradiction q48)⟩, ?_⟩
    rw [e, ← mul_assoc, mul_inv_cancel₀ (jump_u E).ne]
  refine ⟨x E * u E ^ 2, ?_, by rw [e]; ring⟩
  have ht (P) (hp : P ∈ D) : E.rho w P * E.slack w ^ 32 < 1 := by
    simpa [h0] using h.lt hp
  apply D.holds_of_shell
  · intro P hp
    rcases eq_or_ne P 0 with rfl|hne
    · exact ((jump_x E).mul ((jump_u E).pow 2)).van
    · exact (reg_x hne).times ((u_local (ht P hp)).1.power 2)
  filter_upwards [D.near, D.avoid 0] with P hp hne
  obtain ⟨hu,hu',_⟩ := u_local (ht P hp)
  rw [eval_mul (reg_x hne) (hu.power 2), eval_pow]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := eval (u E) P ^ 2
   let q3 := DFunLike.coe (World.v w) (eval (x E) P * q2)
   let q4 := Geo.slack E w
   let q5 : ℝ := Tropic.Op.pow Mist.kit q4 27
   let q6 := Real.log q5
   let q7 := Real.log q3
   let q8 : ℝ := Tropic.Op.sub Mist.kit q7 q6
   let q9 : ℝ := Tropic.Op.pow Mist.kit q4 12
   let q10 := Model.rho E.toModel w P
   let q11 : ℝ := Tropic.Op.add Mist.kit (Real.log q10) (Real.log q9)
   let q12 : ℝ := Tropic.Op.mul Mist.kit q10 q9
   let q13 := Real.log q12
   let q14 : ℝ := Tropic.Op.sub Mist.kit q11 q13
   let q15 := DFunLike.coe (World.v w) (eval (u E) P)
   let q16 := Real.log q15
   let q17 : ℝ := Tropic.Op.pow Mist.kit q10 2
   let q18 := DFunLike.coe (World.v w) (eval (x E) P)
   let q19 := Real.log q18
   let q20 : ℝ := Tropic.Op.mul Mist.kit q18 q17
   let q21 := Real.log q20
   let q22 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q19 (Real.log q17)) q21
   let q23 : ℝ := Tropic.Op.pow Mist.kit q4 3
   let q24 := Real.log q23
   let q25 := DFunLike.coe (World.v w) q2
   let q26 := Real.log q25
   let q27 : ℝ := Tropic.Op.add Mist.kit q19 q26
   let q28 : ℝ := Tropic.Op.mul Mist.kit q18 q25
   let q29 : ℝ := Tropic.Op.sub Mist.kit q27 (Real.log q28)
   let q30 : ℝ := Tropic.Op.pow Mist.kit q15 2
   let q31 : (Tropic.Basis Mist.kit) := { base := 113, env := Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q6) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h => q8)
                                            (Tropic.fork Mist.kit 3 (fun h => q7) fun h => Real.log q9))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log q10) (Tropic.fork Mist.kit 6 (fun h => q11) fun h => q14))
                                            (Tropic.fork Mist.kit 8 (fun h => q13) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit q16 q13) fun h => q16)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 11
     (fun h => Real.log q17) (Tropic.fork Mist.kit 12 (fun h => q19) fun h => Tropic.Op.add Mist.kit q19 (Real.log q17))) (Tropic.fork Mist.kit 14 (fun h => q22) (Tropic.fork Mist.kit 15 (fun h => q21) fun h => q24)))
     (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit q21 q24) (Tropic.fork Mist.kit 18 (fun h => q26) fun h => q27)) (Tropic.fork Mist.kit 20 (fun h => q29) (Tropic.fork Mist.kit 21 (fun h => Real.log q28)
     fun h => Real.log q30)))) }
   have q32 := Tropic.spot_intro Mist.kit q31 1 (Real.log q4) 113 rfl rfl
   have q33 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro Mist.kit q31 0 q6 113 rfl rfl) _ _ q32 _ _ (Mist.Rule.log_pow q4 27)
   have q34 := Tropic.Lin.radd Mist.kit q31 q8 (Tropic.Pack.spot (Nat.pow 113 2)) (Tropic.spot_intro Mist.kit q31 2 q8 113 rfl rfl) q6 (Tropic.Pack.spot (Nat.pow 113 0)) (Tropic.spot_intro Mist.kit q31 0 q6 113 rfl rfl) q7 (Tropic.Pack.spot
     (Nat.pow 113 3)) (Tropic.spot_intro Mist.kit q31 3 q7 113 rfl rfl) (Tropic.Op.subRow Mist.kit q7 q6)
   have q35 := Tropic.Lin.rzNeg Mist.kit q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 2)) (Tropic.Pack.spot (Nat.pow 113 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 3)))) q34
   have q36 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q31 _ (@Tropic.Lin.rscale _ q31 _ _ (@Tropic.spot_intro _ q31 4 _ 113 rfl rfl) _ _ q32 1 12 (@Mist.Rule.log_pow q4 12))) 2
   have q37 := Tropic.Lin.rzPlus _ _ _ q36 _ (@Tropic.Lin.rzTimes _ q31 _ (@Tropic.Lin.radd _ q31 _ _ (@Tropic.spot_intro _ q31 5 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ q31 4 _ 113 rfl rfl) q11 _
     (@Tropic.spot_intro _ q31 6 q11 113 rfl rfl) rfl) 2)
   have q38 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q33 _ q35) _ q37
   have q39 := Tropic.Lin.radd Mist.kit q31 q14 (Tropic.Pack.spot (Nat.pow 113 7)) (Tropic.spot_intro Mist.kit q31 7 q14 113 rfl rfl) q13 (Tropic.Pack.spot (Nat.pow 113 8)) (Tropic.spot_intro Mist.kit q31 8 q13 113 rfl rfl) q11
     (Tropic.Pack.spot (Nat.pow 113 6)) (Tropic.spot_intro Mist.kit q31 6 q11 113 rfl rfl) (Tropic.Op.subRow Mist.kit q11 q13)
   have q40 := Tropic.Lin.rzNeg Mist.kit q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 7)) (Tropic.Pack.spot (Nat.pow 113 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 6)))) q39
   have q41 := Tropic.spot_intro Mist.kit q31 10 q16 113 rfl rfl
   have q42 := Tropic.spot_intro Mist.kit q31 9 (Tropic.Op.sub Mist.kit q16 q13) 113 rfl rfl
   have q43 := Tropic.Lin.radd _ _ _ _ q42 _ _ (Tropic.spot_intro Mist.kit q31 8 q13 113 rfl rfl) _ _ q41 (Tropic.Op.subRow Mist.kit q16 q13)
   have q44 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q40 2) _ (Tropic.Lin.rzTimes _ _ _ q43 2)
   have q45 := Tropic.spot_intro Mist.kit q31 11 (Real.log q17) 113 rfl rfl
   have q46 := Tropic.spot_intro Mist.kit q31 5 (Real.log q10) 113 rfl rfl
   have q47 := Tropic.Lin.rscale Mist.kit q31 (Real.log q17) (Tropic.Pack.spot (Nat.pow 113 11)) q45 (Real.log q10) (Tropic.Pack.spot (Nat.pow 113 5)) q46 1 2 (Mist.Rule.log_pow q10 2)
   have q48 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q31 q19 _ (@Tropic.spot_intro _ q31 12 q19 113 rfl rfl) _ _ q45 _ _ (@Tropic.spot_intro _ q31 13 _ 113 rfl rfl) rfl)
   have q49 := Tropic.Lin.rzPlus _ _ _ q44 _ (Tropic.Lin.rzPlus _ _ _ q47 _ q48)
   have q50 := Tropic.spot_intro Mist.kit q31 14 q22 113 rfl rfl
   have q51 := Tropic.spot_intro Mist.kit q31 15 q21 113 rfl rfl
   have q52 := Tropic.spot_intro Mist.kit q31 13 (Tropic.Op.add Mist.kit q19 (Real.log q17)) 113 rfl rfl
   have q53 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q19 (Real.log q17)) q21
   have q54 := Tropic.spot_intro Mist.kit q31 16 q24 113 rfl rfl
   have q55 := Tropic.Lin.rscale _ _ _ _ q54 _ _ q32 _ _ (Mist.Rule.log_pow q4 3)
   have q56 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q50 _ _ q51 _ _ q52 q53) _ (Tropic.Lin.rzNeg _ _ _ q55)
   have q57 := Tropic.spot_intro Mist.kit q31 12 q19 113 rfl rfl
   have q58 := Tropic.spot_intro Mist.kit q31 18 q26 113 rfl rfl
   have q59 := Tropic.spot_intro Mist.kit q31 19 q27 113 rfl rfl
   have q60 := Tropic.Lin.radd _ _ _ _ q57 _ _ q58 _ _ q59 (@Eq.refl ℝ q27)
   have q61 := Tropic.spot_intro Mist.kit q31 17 (Tropic.Op.sub Mist.kit q21 q24) 113 rfl rfl
   have q62 := Tropic.Lin.radd _ _ _ _ q61 _ _ q54 _ _ q51 (Tropic.Op.subRow Mist.kit q21 q24)
   have q63 := Tropic.Lin.rzPlus _ _ _ q56 _ (Tropic.Lin.rzPlus _ _ _ q62 _ q60)
   have q64 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q31 q7 _ (Tropic.spot_intro Mist.kit q31 3 q7 113 rfl rfl) _ _ (@Tropic.spot_intro _ q31 21 _ 113 rfl rfl) (@Mist.Rule.eq_log q3 q28 (@Mist.Abs.mul _ _ _ _ q2)))
   have q65 := Tropic.spot_intro Mist.kit q31 20 q29 113 rfl rfl
   have q66 := Tropic.spot_intro Mist.kit q31 21 (Real.log q28) 113 rfl rfl
   have q67 := Tropic.Lin.radd _ _ _ _ q65 _ _ q66 _ _ q59 (Tropic.Op.subRow Mist.kit q27 (Real.log q28))
   have q68 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q67) _ q64
   have q69 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q31 q26 _ q58 _ _ (@Tropic.spot_intro _ q31 22 _ 113 rfl rfl) (@Mist.Rule.eq_log q25 q30 (@Mist.Abs.pow _ _ _ _ _)))
   have q70 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q31 _ (@Tropic.Lin.rscale _ q31 _ _ (@Tropic.spot_intro _ q31 22 _ 113 rfl rfl) q16 _ q41 1 2 (@Mist.Rule.log_pow q15 2))) _ q69
   have q71 := Tropic.Lin.rzPlus _ _ _ q63 _ (Tropic.Lin.rzPlus _ _ _ q68 _ q70)
   have q72 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q38 _ q49) _ q71
   let q75 : ℝ := Tropic.Op.sub Mist.kit q3 q5
   let q80 : ℝ := Tropic.Step.one Mist.kit
   have q81 := @Iff.mp (q10 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q80)) (Tropic.Op.leSub Mist.kit q10 q80) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w P)))
   have q83 := fun (q79 : ¬Tropic.Good Mist.kit true false q80) => Mist.Rule.bridge_np q10 q80 true q81 q79 (@And.left _ _ (@Model.rho_basic _ w P))
   have q84 := @Iff.mp (1 ≤ q4) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q80 q4)) (Tropic.Op.leSub Mist.kit q80 q4) (And.left (Geo.slack_basic E w))
   have q86 := fun (q78 : ¬Tropic.Good Mist.kit true false q4) => Mist.Rule.bridge_np q80 q4 true q84 q78 (Classical.byContradiction q83)
   have q87 := Iff.mpr (Tropic.Step.pow_odd Mist.kit q4 q5 13 rfl false) (Classical.byContradiction q86)
   have q88 := @Mist.Abs.mul ℂ Complex.instField (World.v w) (eval (x E) P) q2
   have q89 := @Mist.Abs.pow ℂ Complex.instField (World.v w) (eval (u E) P) 2
   have q91 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q15 q12)) (Tropic.Op.leSub Mist.kit q15 q12) hu'
   have q121 := @Iff.mpr (Tropic.Good Mist.kit true false q25) (Tropic.Good Mist.kit true false q30) (Mist.Rule.eq_sign _ _ false q89) (Tropic.Step.pow_even Mist.kit q15 q30 1 rfl)
   have q138 := Tropic.Step.prod_sign Mist.kit q18 q17 q20 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.pow_even Mist.kit q10 q17 1 rfl)
   have q141 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q20 q23)) (Tropic.Op.leSub Mist.kit q20 q23) (x_upper E w P)
   have q163 := fun (q1 : (¬q3 ≤ q4 ^ 27 :)) => have q77 := (fun (q74 : Tropic.Good Mist.kit true true q75) => have q76 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q75) (Tropic.Op.leSub Mist.kit q3 q5) q74 :); (q1 q76 :) :);
     have q97 := (fun (q73 : Tropic.Good Mist.kit false false q10) => have q90 := (Tropic.Step.prod_sign Mist.kit q10 q9 q12 (@Eq.refl ℝ q12) true false (Tropic.Step.of_zero Mist.kit q10 true q73)
     (Tropic.Step.pow_even Mist.kit q4 q9 6 rfl) :); have q92 := (Tropic.Step.sign_zero Mist.kit q15 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Mist.Rule.bridge_nn q15 q12 true q91 q90) :); have q93 := (@Iff.mpr
     (Tropic.Good Mist.kit false false q30) (Tropic.Good Mist.kit false false q15) (Tropic.Step.pow_zero_link Mist.kit q15 q30 1 rfl) q92 :); have q94 := (@Iff.mpr (Tropic.Good Mist.kit true true q25) (Tropic.Good Mist.kit true true q30)
     (Mist.Rule.eq_sign _ _ true q89) (Tropic.Step.of_zero Mist.kit q30 true q93) :); have q95 := (Tropic.Step.prod_sign _ q18 _ q28 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q94 :); have q96 := (@Iff.mpr
     (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q28) (Mist.Rule.eq_sign _ _ true q88) q95 :); (Mist.Rule.bridge_pn q3 q5 false q77 q87 q96 :) :); have q105 := (fun (q98 : Tropic.Good Mist.kit false false q9) =>
     have q99 := (Tropic.Step.prod_sign Mist.kit q10 q9 q12 (@Eq.refl ℝ q12) false true (And.left (Model.rho_basic E.toModel w P)) (Tropic.Step.of_zero Mist.kit q9 true q98) :); have q100 := (Tropic.Step.sign_zero Mist.kit q15
     (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Mist.Rule.bridge_nn q15 q12 true q91 q99) :); have q101 := (@Iff.mpr (Tropic.Good Mist.kit false false q30) (Tropic.Good Mist.kit false false q15)
     (Tropic.Step.pow_zero_link Mist.kit q15 q30 1 rfl) q100 :); have q102 := (@Iff.mpr (Tropic.Good Mist.kit true true q25) (Tropic.Good Mist.kit true true q30) (Mist.Rule.eq_sign _ _ true q89)
     (Tropic.Step.of_zero Mist.kit q30 true q101) :); have q103 := (Tropic.Step.prod_sign _ q18 _ q28 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q102 :); have q104 := (@Iff.mpr (Tropic.Good Mist.kit true true q3)
     (Tropic.Good Mist.kit true true q28) (Mist.Rule.eq_sign _ _ true q88) q103 :); (Mist.Rule.bridge_pn q3 q5 false q77 q87 q104 :) :); have q106 := (Tropic.Step.prod_nz Mist.kit q10 q9 q12 rfl q97 q105 :);
     have q107 := (Tropic.Step.of_zero Mist.kit q14 false (Mist.Rule.log_mul _ _ _ rfl q106) :); have q108 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro Mist.kit q31 7 q14 113 rfl rfl) q107 :);
     have q109 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 113 7)) q108 2 :); have q116 := (fun (q110 : Tropic.Good Mist.kit true true q15) => have q111 := (Tropic.Step.sign_zero Mist.kit q15 (@And.left _ _
     (@Mist.Abs.basic _ _ _ _)) q110 :); have q112 := (@Iff.mpr (Tropic.Good Mist.kit false false q30) (Tropic.Good Mist.kit false false q15) (Tropic.Step.pow_zero_link Mist.kit q15 q30 1 rfl) q111 :); have q113 := (@Iff.mpr
     (Tropic.Good Mist.kit true true q25) (Tropic.Good Mist.kit true true q30) (Mist.Rule.eq_sign _ _ true q89) (Tropic.Step.of_zero Mist.kit q30 true q112) :); have q114 := (Tropic.Step.prod_sign _ q18 _ q28 rfl false _ (@And.left _ _
     (@Mist.Abs.basic _ _ _ _)) q113 :); have q115 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q28) (Mist.Rule.eq_sign _ _ true q88) q114 :); (Mist.Rule.bridge_pn q3 q5 false q77 q87 q115 :) :);
     have q117 := (Tropic.Lin.ofGood _ _ true q8 true _ _ q42 (Mist.Rule.bridge_lr q15 q12 false q91 q116) :); have q118 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 9))) q117 2 :);
     have q119 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q72) _ (Tropic.Lin.plus _ _ _ _ _ q109 _ q118) :); have q124 := (fun (q120 : Tropic.Good Mist.kit false false q18) =>
     have q122 := (Tropic.Step.prod_sign _ _ _ q28 (@Eq.refl ℝ q28) _ _ (Tropic.Step.of_zero Mist.kit q18 true q120) q121 :); have q123 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q28)
     (Mist.Rule.eq_sign _ _ true q88) q122 :); (Mist.Rule.bridge_pn q3 q5 false q77 q87 q123 :) :); have q133 := (fun (q125 : Tropic.Good Mist.kit false false q17) => have q126 := (@Iff.mp (Tropic.Good Mist.kit false false q17)
     (Tropic.Good Mist.kit false false q10) (Tropic.Step.pow_zero_link Mist.kit q10 q17 1 rfl) q125 :); have q127 := (Tropic.Step.prod_sign Mist.kit q10 q9 q12 (@Eq.refl ℝ q12) true false (Tropic.Step.of_zero Mist.kit q10 true q126)
     (Tropic.Step.pow_even Mist.kit q4 q9 6 rfl) :); have q128 := (Tropic.Step.sign_zero Mist.kit q15 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Mist.Rule.bridge_nn q15 q12 true q91 q127) :); have q129 := (@Iff.mpr
     (Tropic.Good Mist.kit false false q30) (Tropic.Good Mist.kit false false q15) (Tropic.Step.pow_zero_link Mist.kit q15 q30 1 rfl) q128 :); have q130 := (@Iff.mpr (Tropic.Good Mist.kit true true q25) (Tropic.Good Mist.kit true true q30)
     (Mist.Rule.eq_sign _ _ true q89) (Tropic.Step.of_zero Mist.kit q30 true q129) :); have q131 := (Tropic.Step.prod_sign _ q18 _ q28 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q130 :); have q132 := (@Iff.mpr
     (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q28) (Mist.Rule.eq_sign _ _ true q88) q131 :); (Mist.Rule.bridge_pn q3 q5 false q77 q87 q132 :) :);
     have q134 := (Tropic.Step.prod_nz Mist.kit q18 q17 q20 rfl q124 q133 :); have q135 := (Tropic.Step.of_zero Mist.kit q22 true (Mist.Rule.log_mul _ _ _ rfl q134) :); have q136 := (Tropic.Lin.ofGood Mist.kit q31 true q8 true q22
     (Tropic.Pack.spot (Nat.pow 113 14)) q50 q135 :); have q140 := (fun (q137 : Tropic.Good Mist.kit true true q20) => Tropic.Step.prod_nz Mist.kit q18 q17 q20 rfl q124 q133 (Tropic.Step.sign_zero _ _ q138 q137) :);
     have q142 := (Tropic.Lin.ofGood _ _ true q8 true _ _ q61 (Mist.Rule.bridge_lr q20 q23 false q141 q140) :); have q146 := (fun (q143 : Tropic.Good Mist.kit false false q25) => have q144 := (Tropic.Step.prod_sign _ q18 _ q28 rfl false _
     (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q25 true q143) :); have q145 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q28) (Mist.Rule.eq_sign _ _ true q88) q144 :);
     (Mist.Rule.bridge_pn q3 q5 false q77 q87 q145 :) :); have q147 := (Tropic.Step.prod_nz Mist.kit q18 q25 q28 rfl q124 q146 :); have q148 := (Tropic.Step.of_zero Mist.kit q29 false (Mist.Rule.log_mul _ _ _ rfl q147) :);
     have q149 := (Tropic.Lin.ofGood Mist.kit q31 true q8 false q29 (Tropic.Pack.spot (Nat.pow 113 20)) q65 q148 :); have q150 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 17))) q142 (Tropic.Pack.spot
     (Nat.pow 113 20)) q149 :); have q151 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 14))) q136 _ q150 :); have q161 := (fun (q152 : Tropic.Good Mist.kit true true q5) => have q153 := (@Iff.mp
     (Tropic.Good Mist.kit false false q5) (Tropic.Good Mist.kit false false q4) (Tropic.Step.pow_zero_link Mist.kit q4 q5 26 rfl) (Tropic.Step.sign_zero _ _ q87 q152) :); have q154 := (@Iff.mpr (Tropic.Good Mist.kit false false q9)
     (Tropic.Good Mist.kit false false q4) (Tropic.Step.pow_zero_link Mist.kit q4 q9 11 rfl) q153 :); have q155 := (Tropic.Step.prod_sign Mist.kit q10 q9 q12 (@Eq.refl ℝ q12) false true (And.left (Model.rho_basic E.toModel w P))
     (Tropic.Step.of_zero Mist.kit q9 true q154) :); have q156 := (Tropic.Step.sign_zero Mist.kit q15 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Mist.Rule.bridge_nn q15 q12 true q91 q155) :); have q157 := (@Iff.mpr
     (Tropic.Good Mist.kit false false q30) (Tropic.Good Mist.kit false false q15) (Tropic.Step.pow_zero_link Mist.kit q15 q30 1 rfl) q156 :); have q158 := (@Iff.mpr (Tropic.Good Mist.kit true true q25) (Tropic.Good Mist.kit true true q30)
     (Mist.Rule.eq_sign _ _ true q89) (Tropic.Step.of_zero Mist.kit q30 true q157) :); have q159 := (Tropic.Step.prod_sign _ q18 _ q28 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q158 :); have q160 := (@Iff.mpr
     (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q28) (Mist.Rule.eq_sign _ _ true q88) q159 :); (Mist.Rule.bridge_pn q3 q5 false q77 q87 q160 :) :);
     (Tropic.Lin.finish Mist.kit q31 true q8 true (Tropic.Pack.spot (Nat.pow 113 2)) (@Tropic.spot_intro _ _ 2 _ 113 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 1)) 27))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 113 2)) (Tropic.Pack.spot (Nat.pow 113 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 3)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 113 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 1)) 12)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 5)) (Tropic.Pack.spot (Nat.pow 113 4)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 6)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 7)) (Tropic.Pack.spot
        (Nat.pow 113 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 6))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 9)) (Tropic.Pack.spot (Nat.pow 113 8))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 113 10)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 5)) 2))) (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 12)) (Tropic.Pack.spot (Nat.pow 113 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 13)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 14)) (Tropic.Pack.spot (Nat.pow 113 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 113 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 1)) 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 17)) (Tropic.Pack.spot
        (Nat.pow 113 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 12)) (Tropic.Pack.spot (Nat.pow 113 18))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 113 19)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 20)) (Tropic.Pack.spot (Nat.pow 113 21))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 113 19))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 21)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 113 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 10)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 18)) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 113 22))))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 7)) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 9))) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 113 14))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 17))) (Tropic.Pack.spot (Nat.pow 113 20))))) (Tropic.Lin.plus _ _ _ _ _ q119 _ q151) 0 (@Tropic.checked _ q31 _ 113 rfl rfl)
        (Mist.Rule.bridge_s q3 q5 false q77 q161) :)
   exact Classical.byContradiction q163)

lemma peel (h : D.Tiny) (h0 : D.center = 0) (hne : P ≠ 0) {B : ℝ} {j : ℕ}
    (hj : 0 < j) (hp : f.Van P (-1))
    (hf : ∀ Q, Q ≠ 0 → Q ≠ P → f.Reg Q)
    (hg : D.Holds g B) (hfg : (f - g * pole E j).Reg 0) :
    w.v (coeff f P) ≤ B * (E.slack w ^ 40 / D.r) ^ j := by
  have hz : (0 : Pt) ∈ D := h0 ▸ D.mem
  induction j, hj using Nat.le_induction generalizing f g B with
  | base =>
    have hv : (g * pole E 1).Van 0 (-1) :=
      (hg.reg hz).mul_right (jump_pole E 1).van
    have hv' : f.Van 0 (-1) := by simpa using (hfg.mono (show (-1:ℤ) ≤ 0 by decide)).add hv
    have hs : f.Fits (atom 0 + atom P) := by
      intro Q
      rcases eq_or_ne Q 0 with rfl|hq
      · simpa [hne.symm] using hv'
      rcases eq_or_ne Q P with rfl|hq'
      · simpa [hq] using hp
      · simpa [hq, hq'] using hf Q hq hq'
    rw [coeff_opposite hs, coeff_eq hv hfg, coeff, param_zero, pole,
      inv_mul_cancel_right₀ (jump_u E).ne, pow_one]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := DFunLike.coe (World.v w) (-eval g 0)
     let q3 := Geo.slack E w
     let q4 : ℝ := Tropic.Op.pow Mist.kit q3 40
     let q5 : ℝ := Tropic.Op.inv Mist.kit D.r
     let q6 : ℝ := Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)
     let q7 : ℝ := Tropic.Op.div Mist.kit q4 D.r
     let q8 := Real.log q7
     let q9 : ℝ := Tropic.Op.sub Mist.kit q6 q8
     let q10 : ℝ := Tropic.Op.add Mist.kit (Real.log B) q8
     let q11 : ℝ := Tropic.Op.mul Mist.kit B q7
     let q12 := Real.log q11
     let q13 : ℝ := Tropic.Op.sub Mist.kit q10 q12
     let q14 := Real.log q2
     let q15 : ℝ := Tropic.Op.sub Mist.kit q14 q12
     let q16 : ℝ := Tropic.Step.one Mist.kit
     let q17 := DFunLike.coe (World.v w) (eval g 0)
     let q18 := Real.log q17
     let q19 : (Tropic.Basis Mist.kit) := { base := 273, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                              Real.log q5) fun h => Real.log D.r)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Step.zero Mist.kit) fun h => q6) (Tropic.fork Mist.kit 6 (fun h => q9)
                                              (Tropic.fork Mist.kit 7 (fun h => q8) fun h => Real.log B)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q10) fun h => q13) (Tropic.fork Mist.kit 11
       (fun h => q12) (Tropic.fork Mist.kit 12 (fun h => q15) fun h => q14))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log D.r) (Real.log q16)) fun h => Real.log q16) (Tropic.fork Mist.kit 16
       (fun h => Tropic.Op.sub Mist.kit q18 (Real.log B)) (Tropic.fork Mist.kit 17 (fun h => q18) fun h => Tropic.Op.sub Mist.kit (Real.log q16) (Real.log q3))))) }
     have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q19 6 q9 273 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q19 7 q8 273 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q19 5 q6 273 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q8)
     have q21 := Tropic.spot_intro Mist.kit q19 8 (Real.log B) 273 rfl rfl
     have q22 := Tropic.Lin.radd _ _ _ _ q21 _ _ (Tropic.spot_intro Mist.kit q19 7 q8 273 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q19 9 q10 273 rfl rfl) rfl
     have q23 := Tropic.Lin.rzNeg Mist.kit q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 273 8)) (Tropic.Pack.spot (Nat.pow 273 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 273 9)))) q22
     have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 273 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 273 rfl rfl) _ _ (@Tropic.spot_intro _ _ 5 _ 273 rfl rfl) rfl)) _
       (Tropic.Lin.rzPlus _ _ _ q20 _ q23)
     have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 273 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 273 rfl rfl) 1 40 (@Mist.Rule.log_pow q3 40)) _
       (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 2 _ 273 rfl rfl) _ _ (@Tropic.spot_intro _ _ 3 _ 273 rfl rfl) _ _ (@Tropic.spot_intro _ _ 4 _ 273 rfl rfl) (@Mist.Rule.log_inv _))) _ q24
     have q26 := Tropic.spot_intro Mist.kit q19 10 q13 273 rfl rfl
     have q27 := Tropic.spot_intro Mist.kit q19 11 q12 273 rfl rfl
     have q28 := Tropic.Lin.radd Mist.kit q19 q13 (Tropic.Pack.spot (Nat.pow 273 10)) q26 q12 (Tropic.Pack.spot (Nat.pow 273 11)) q27 q10 (Tropic.Pack.spot (Nat.pow 273 9)) (Tropic.spot_intro Mist.kit q19 9 q10 273 rfl rfl)
       (Tropic.Op.subRow Mist.kit q10 q12)
     have q29 := Tropic.spot_intro Mist.kit q19 12 q15 273 rfl rfl
     have q30 := Tropic.spot_intro Mist.kit q19 13 q14 273 rfl rfl
     have q31 := Tropic.Lin.radd Mist.kit q19 q15 (Tropic.Pack.spot (Nat.pow 273 12)) q29 q12 (Tropic.Pack.spot (Nat.pow 273 11)) q27 q14 (Tropic.Pack.spot (Nat.pow 273 13)) q30 (Tropic.Op.subRow Mist.kit q14 q12)
     have q32 := Tropic.Lin.rzNeg Mist.kit q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 273 12)) (Tropic.Pack.spot (Nat.pow 273 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 273 13)))) q31
     have q33 := Tropic.spot_intro Mist.kit q19 15 (Real.log q16) 273 rfl rfl
     have q34 := Tropic.spot_intro Mist.kit q19 3 (Real.log D.r) 273 rfl rfl
     have q35 := Tropic.Op.subRow Mist.kit (Real.log D.r) (Real.log q16)
     have q36 := Tropic.spot_intro Mist.kit q19 14 (Tropic.Op.sub Mist.kit (Real.log D.r) (Real.log q16)) 273 rfl rfl
     have q37 := Tropic.Lin.rzPlus _ _ _ q32 _ (Tropic.Lin.radd _ _ _ _ q36 _ _ q33 _ _ q34 q35)
     have q38 := Tropic.Lin.rzPlus Mist.kit q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 273 10)) (Tropic.Pack.spot (Nat.pow 273 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 273 9)))) q28 (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 273 12)) (Tropic.Pack.spot (Nat.pow 273 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 273 13))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 273 14)) (Tropic.Pack.spot (Nat.pow 273 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 273 3))))) q37
     have q39 := Tropic.spot_intro Mist.kit q19 17 q18 273 rfl rfl
     have q40 := @Mist.Abs.neg ℂ Complex.instField (World.v w) (eval g 0)
     have q41 := Tropic.Lin.req _ _ _ _ q30 _ _ q39 (Mist.Rule.eq_log _ _ q40)
     have q42 := Tropic.spot_intro Mist.kit q19 1 (Real.log q3) 273 rfl rfl
     have q43 := Tropic.Op.subRow Mist.kit (Real.log q16) (Real.log q3)
     have q44 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q19 18 _ 273 rfl rfl) _ _ q42 _ _ q33 q43
     have q45 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q41) _ (Tropic.Lin.rzTimes _ _ _ q44 40)
     have q46 := Tropic.spot_intro Mist.kit q19 16 (Tropic.Op.sub Mist.kit q18 (Real.log B)) 273 rfl rfl
     have q47 := Tropic.Lin.radd _ _ _ _ q46 _ _ q21 _ _ q39 (Tropic.Op.subRow Mist.kit q18 (Real.log B))
     have q48 := Tropic.Lin.rzPlus _ _ _ q38 _ (Tropic.Lin.rzPlus _ _ _ q47 _ q45)
     have q49 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q48)
     have q50 := Tropic.spot_intro Mist.kit q19 4 (Tropic.Step.zero Mist.kit) 273 rfl rfl
     have q51 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q52 := Tropic.Lin.ofGood Mist.kit q19 true q15 false (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 273 4)) q50 q51
     have q53 := Tropic.Lin.plus Mist.kit q19 true q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 273 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 273 1)) 40))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 273 2)) (Tropic.Pack.spot (Nat.pow 273 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 273 4))))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 273 0)) (Tropic.Pack.spot (Nat.pow 273 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 273 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 273 6)) (Tropic.Pack.spot (Nat.pow 273 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 273 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 273 8)) (Tropic.Pack.spot
       (Nat.pow 273 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 273 9)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 273 10)) (Tropic.Pack.spot (Nat.pow 273 11)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 273 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 273 12)) (Tropic.Pack.spot (Nat.pow 273 11))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 273 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 273 14)) (Tropic.Pack.spot (Nat.pow 273 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 273 3)))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 273 16)) (Tropic.Pack.spot (Nat.pow 273 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 273 17)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 273 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 273 17))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 273 18)) (Tropic.Pack.spot (Nat.pow 273 1)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 273 15)))) 40))))) q49 (Tropic.Pack.spot (Nat.pow 273 4)) q52
     have q55 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) D.r
     have q57 := @Iff.mp (1 ≤ q3) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q16 q3)) (Tropic.Op.leSub Mist.kit q16 q3) (And.left (Geo.slack_basic E w))
     have q59 := @Iff.mp (D.r ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit D.r q16)) (Tropic.Op.leSub Mist.kit D.r q16) (@Disk.le_one E w D)
     have q61 := fun (q54 : Tropic.Good Mist.kit false false q4) => have q56 := (@Iff.mp (Tropic.Good Mist.kit false false q4) (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q4 39 rfl) q54 :);
       have q58 := (Mist.Rule.bridge_nn q16 q3 true q57 (Tropic.Step.of_zero Mist.kit q3 true q56) :); (@Iff.mp (0 < D.r) (¬Tropic.Good Mist.kit true true D.r) q55 (@Disk.pos E w D) (Mist.Rule.bridge_nn D.r q16 true q59 q58) :)
     have q63 := Tropic.Step.inv_good Mist.kit D.r q5 rfl true true
     have q66 := fun (q62 : Tropic.Good Mist.kit false false q5) => have q64 := (Iff.mp q63 (Tropic.Step.of_zero Mist.kit q5 true q62) :); (@Iff.mp (0 < D.r) (¬Tropic.Good Mist.kit true true D.r) q55 (@Disk.pos E w D) q64 :)
     have q67 := Tropic.Step.prod_nz Mist.kit q4 q5 q7 (Tropic.Op.divRow Mist.kit q4 D.r) q61 q66
     have q68 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q4 D.r) q67
     have q69 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro Mist.kit q19 6 q9 273 rfl rfl) (Tropic.Step.of_zero Mist.kit q9 true q68)
     let q72 : ℝ := Tropic.Op.sub Mist.kit q2 q11
     have q76 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q17 B)) (Tropic.Op.leSub Mist.kit q17 B) (Disk.Holds.le hg hz)
     have q77 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (eval g 0)
     have q79 := fun (q75 : ¬Tropic.Good Mist.kit true false B) => Mist.Rule.bridge_np q17 B true q76 q75 (And.left q77)
     have q82 := fun (q80 : ¬Tropic.Good Mist.kit true false q5) => @Iff.mp (0 < D.r) (¬Tropic.Good Mist.kit true true D.r) q55 (@Disk.pos E w D) (Iff.mp q63 (Tropic.Step.sign_cover _ _ q80))
     have q83 := Tropic.Step.prod_sign Mist.kit q4 q5 q7 (Tropic.Op.divRow Mist.kit q4 D.r) false false (Tropic.Step.pow_even Mist.kit q3 q4 20 rfl) (Classical.byContradiction q82)
     have q84 := Tropic.Step.prod_sign _ _ _ q11 rfl _ false (Classical.byContradiction q79) q83
     have q91 := Tropic.Step.of_zero Mist.kit (Real.log q16) false Real.log_one
     have q92 := Tropic.Lin.times Mist.kit q19 true q15 (Tropic.Pack.spot (Nat.pow 273 15)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q33 q91) 39
     have q93 := @Iff.mp (0 < D.r) (¬Tropic.Good Mist.kit true true D.r) q55 (@Disk.pos E w D)
     have q94 := Tropic.Lin.ofGood _ _ true q15 true _ _ q36 (Mist.Rule.bridge_lr D.r q16 false q59 q93)
     have q95 := Tropic.Lin.plus _ _ _ _ _ q92 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 273 14))) q94
     have q102 := fun (q100 : Tropic.Good Mist.kit true true q16) => @Iff.mp (0 < D.r) (¬Tropic.Good Mist.kit true true D.r) q55 (@Disk.pos E w D) (Mist.Rule.bridge_nn D.r q16 true q59 q100)
     have q103 := Tropic.spot_intro Mist.kit q19 18 (Tropic.Op.sub Mist.kit (Real.log q16) (Real.log q3)) 273 rfl rfl
     have q104 := Tropic.Lin.ofGood _ _ true q15 true _ _ q103 (Mist.Rule.bridge_lr q16 q3 false q57 q102)
     have q105 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 273 18))) q104 40
     have q112 := fun (q1 : (¬q2 ≤ B * (q3 ^ 40 / D.r) :)) => have q74 := (fun (q71 : Tropic.Good Mist.kit true true q72) => have q73 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q72) (Tropic.Op.leSub Mist.kit q2 q11) q71 :);
       (q1 q73 :) :); have q87 := (fun (q70 : Tropic.Good Mist.kit false false B) => have q85 := (Mist.Rule.bridge_nn q17 B true q76 (Tropic.Step.of_zero Mist.kit B true q70) :); have q86 := (@Iff.mpr (Tropic.Good Mist.kit true true q2)
       (Tropic.Good Mist.kit true true q17) (Mist.Rule.eq_sign _ _ true q40) q85 :); (Mist.Rule.bridge_pn q2 q11 false q74 q84 q86 :) :); have q88 := (Tropic.Step.prod_nz Mist.kit B q7 q11 (@Eq.refl ℝ q11) q87 q67 :);
       have q89 := (Tropic.Step.of_zero Mist.kit q13 true (Mist.Rule.log_mul _ _ _ rfl q88) :); have q90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 273 6))) q69 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 273 10))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q26 q89) :); have q98 := (fun (q96 : Tropic.Good Mist.kit true true q17) => Mist.Rule.bridge_pn q2 q11 false q74 q84 (@Iff.mpr _ _ (Mist.Rule.eq_sign _ _ true q40) q96) :);
       have q99 := (Tropic.Lin.ofGood _ _ true q15 true _ _ q46 (Mist.Rule.bridge_lr q17 B false q76 q98) :); have q106 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 273 16))) q99 _ q105 :);
       have q107 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q53 _ q90) _ (Tropic.Lin.plus _ _ _ _ _ q95 _ q106) :); have q110 := (fun (q108 : Tropic.Good Mist.kit true true q11) => Tropic.Step.prod_nz Mist.kit B q7 q11
       (@Eq.refl ℝ q11) q87 q67 (Tropic.Step.sign_zero _ _ q84 q108) :); (Tropic.Lin.finish Mist.kit q19 true q15 true (Tropic.Pack.spot (Nat.pow 273 12)) (@Tropic.spot_intro _ _ 12 _ 273 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 273 0)) 1) (Tropic.Pack.swap
                                                                            (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 273 1)) 40))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 273 2)) (Tropic.Pack.spot
                                                                            (Nat.pow 273 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 273 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                            (Nat.pow 273 0)) (Tropic.Pack.spot (Nat.pow 273 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 273 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.spot (Nat.pow 273 6)) (Tropic.Pack.spot (Nat.pow 273 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 273 5)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 273 8)) (Tropic.Pack.spot (Nat.pow 273 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 273 9))))))))
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 273 10)) (Tropic.Pack.spot (Nat.pow 273 11))) (Tropic.Pack.swap
                                                                            (Tropic.Pack.spot (Nat.pow 273 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 273 12)) (Tropic.Pack.spot
                                                                            (Nat.pow 273 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 273 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 273 14))
                                                                            (Tropic.Pack.spot (Nat.pow 273 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 273 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.spot (Nat.pow 273 16)) (Tropic.Pack.spot (Nat.pow 273 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 273 17)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 273 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 273 17))))) (Tropic.Pack.times (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 273 18)) (Tropic.Pack.spot (Nat.pow 273 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 273 15)))) 40)))))
                                                                            (Tropic.Pack.spot (Nat.pow 273 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 273 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 273 10)))))
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 273 15)) 39) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 273 14))))
                                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 273 16))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 273 18))) 40)))) q107 0
                                                                            (@Tropic.checked _ q19 _ 273 rfl rfl) (Mist.Rule.bridge_s q2 q11 false q74 q110) :)
     exact Classical.byContradiction q112)
  | succ j hj ih =>
    obtain ⟨k,hk,he⟩ := peel_ratio h h0 j
    let L := Chart.std E 0
    have hl : D.Price L (E.slack w ^ 13 / D.r) := by
      have := h.price
      rw [h0] at this
      exact this
    have hg' := (hl.tail hg).mul hk
    let a := constant (g.eval 0) * pole E (j+1)
    have ha Q (hq : Q ≠ 0) : a.Reg Q :=
      (reg_constant ..).times (reg_pole E (by omega) hq)
    have hfg' : (f-a - L.tail g * k * pole E j).Reg 0 := by
      have e : L.tail g * u E = g - constant (g.eval 0) := by
        simpa [L] using L.tail_eq g
      rw [mul_assoc, he, ← mul_assoc, e, sub_mul]
      change (f-a-(g * pole E (j+1)-a)).Reg 0
      simpa
    have hp' := hp.sub ((ha P hne).mono (by decide))
    rw [coeff_eq hp' (by simpa using ha P hne), pow_succ', ← mul_assoc]
    have := ih hp' (fun Q hq hq' => (hf Q hq hq').sub (ha Q hq)) hg' hfg'
    rwa [show B * (E.slack w ^ 13 / D.r) * E.slack w ^ 27 =
      B * (E.slack w ^ 40 / D.r) by ring] at this

end OAI.NumberTheory.ShaFiniteness.Jets.FF
