-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Jets.Mount
public import OAI.NumberTheory.ShaFiniteness.Gauge.Proof
public import OAI.NumberTheory.ShaFiniteness.Op.Division

/- Modified from ShaFiniteness.Jets.PShift; see also credits in ShaFiniteness. -/

/-!
# Probe translation in the operator algebra

Truncate its tail outside the band using the powers of p from
`translate_small`. Compare this decay to the power scale of `DivAt`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Jets.WorkshopV
open OAI.NumberTheory.RankCircuits NSA Pas Growth

variable {u : ParamV} {D : ActDataV u} {s : ℝ}
    (W : WorkshopV D s)

def shiftMat (D : ActDataV u) (s : ℝ) :
    HMatrix (ProbeV u D.n s) (ProbeV u D.n s) D.K :=
  Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (Fin (upDy (Nat.cast (delta% ρ.2) * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast (delta% ρ.2) * (s * ParamV.L u ^ 2)))) ↥D.K) (fun ρ => translate (Nat.cast D.arena.p.val) (upDy
    (Nat.cast (delta% ρ.2) * (s * ParamV.L u ^ 2)))) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (delta% D.toSpectator.2)) (HMatrix (ProbeV u D.n s) (ProbeV u D.n s) ↥D.K) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q4 := D.n
       let q10 := ProbeV u q4 s
       have q14 := @ActDataV.nf u D
       have q15 := @ActDataV.gal u D
       have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ q6 :);
         have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ParamV.k u q4 s) _ (fun i => upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_readType _
         (fun ρ => Fin ρ.2) _ _ q8 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => Fin (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2))) :) (@Transfer.Prog.models_empty q1) q9 :);
         have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => Fin (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2))) :) q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ =>
         Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q12 :); have q16 := (Transfer.Prog.fits _ ((fun ρ => Matrix (Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K : ((_ : PUnit.{1}) × ℕ → Type)) :)
         ((fun ρ => translate (Nat.cast D.arena.p.val) (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2))) : ((ρ : (_ : PUnit.{1}) × ℕ) → Matrix (Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) (Fin (upDy
         (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K :)) :) _ (HMatrix q10 q10 ↥D.K) _ q5 q13 :); (Transfer.doneBase q1 _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :)
       exact Transfer.doneClose _ _ q19))

def shift : D.script.R :=
  mount D.script W.probe (shiftMat D s)

include W in
/-- Band decay meets the desired divisibility threshold. -/
lemma decay (t : ℕˢ) (ht : band D.n s ≤ t) :
    (@Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℝ) (fun ρ => (Nat.cast D.arena.p.val)⁻¹ ^ (delta% (delta% ρ.1).2) ≤ Real.exp (-(delta% ρ.2))) (@Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fixed ℝ)
      (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty t) (@qLog D.n D.arena.p (@HMul.hMul ℝ ℝ ℝ _ (@HMul.hMul ℝ ℝ ℝ _ (@OfNat.ofNat ℝ (nat_lit 10) (@instOfNatAtLeastTwo ℝ (nat_lit 10) _ (by
        (set_option backward.isDefEq.respectTransparency false in
         exact @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8))))) s) (ParamV.P u))))) := by
  have hs := W.pos
  have hn : 0 < (D.n : ℝˢ) := by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 : (Hy ℝ) := hnatCast D.n
                                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                  have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (Tropic.Step.two q4) q2 (Tropic.Step.one q4)) (@Iff.refl _) (Spectator.large D.toSpectator)
                                  have q8 := fun (q5 : Tropic.Good q4 true true q2) => have q6 := (Tropic.Step.sign_zero q4 q2 (trop_hnatCast D.n) q5 :); (Tropic.Step.cmp_z _ _ _ _ q7 q6 :)
                                  have q9 := @Iff.mpr (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q2) q8
                                  exact Classical.byContradiction (fun (q1 : ¬0 < q2) => q1 q9))
  have h₁ : qLog D.n D.arena.p (10*s*u.P) / D.n < std (20*s*u.P) := by
    have h := ((qLog_hasSt D.large D.arena.p (10*s*u.P)).lt (HasSt.of_std (20*s*u.P))).mp
      (by nlinarith [mul_pos hs u.P_pos])
    exact lt_of_not_ge (fun he => h (.of_le he))
  rw [div_lt_iff₀ hn] at h₁
  (suffices q0 : ∀ (capture : ℝ), ∀ (x12 : ℕ), (@LT.lt ℝ Real.partialOrder.toLT capture (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ Real.instField.toDivisionRing.toMonoidWithZero.toMulOneClass.toMul) (20 * s * ParamV.P u)
     (Nat.cast x12))) → ∀ (t : ℕ), ⌈Nat.cast (nat_lit 20) * s * Nat.cast x12⌉₊ ≤ t → (Nat.cast D.arena.p.val)⁻¹ ^ t ≤ Real.exp (-capture) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := D.n
      have q5 := @ActDataV.nf u D
      have q6 := @ActDataV.gal u D
      have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
      have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
      let q11 := std (20 * s * ParamV.P u)
      let q12 : (Hy ℝ) := hnatCast q4
      have q13 := @instMulHy._proof_1 ℝ Real.instField.toDivisionRing.toMonoidWithZero.toMulOneClass.toMul q11 q12
      let q25 := 20 * std s * q12
      have q26 := @instMulHy._proof_1 ℝ Real.instMul (20 * std s) q12
      have q51 := fun (q1 : ShelfModel.Stage) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q11 _ (fun i => 20 * s * ParamV.P u) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (20 * s * ParamV.P u)) :);
        have q49 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 (qLog q4 D.arena.p (10 * s * ParamV.P u)) q2) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (qLog q4 D.arena.p (10 * s * ParamV.P u)) _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q47 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 q4 q8) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q8 (@Transfer.Prog.models_empty q1) q9 :);
        have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q12 _ (fun i => Nat.cast (q8 i)) q14 q16 :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q11 * q12) _ (fun i => 20 * s * ParamV.P u * Nat.cast (q8 i)) q18 (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q17) :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 < ρ.2) _ _ q19 :); have q46 := (fun (q21 : Reidx q1) (q22 : ∀ (i : ShelfModel.Sample), q2 (q21.run i) < 20 * s * ParamV.P u * Nat.cast (q8 (q21.run i))) => have q27 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul 20 (std s)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q21.stage) (@Transfer.tr_std _ ℝ _))
        (@Transfer.tr_std _ ℝ s)) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (20 * std s) _ (fun i => Nat.cast 20 * s) (@Transfer.Prog.models_empty q21.stage) q27 :); have q29 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ q12 _ (fun i => Nat.cast (q8 (q21.run i))) q28 (@Transfer.Prog.rep_read _ _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
        (@Transfer.Prog.models_empty q21.stage) (@Rep.reidx q1 _ _ _ q8 q9 q21))) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q25 _ (fun i => Nat.cast 20 * s * Nat.cast (q8 (q21.run i)))
        (@Transfer.Prog.models_empty q21.stage) (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q29) :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (hnceil._proof_1 q25) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        (band q4 s) _ (fun i => ⌈Nat.cast 20 * s * Nat.cast (q8 (q21.run i))⌉₊) (@Transfer.Prog.models_empty q21.stage) q31 :); have q44 := (fun (q23 : ShelfModel.Sample → ℕ) (q24 : Rep q21.stage t q23) =>
        have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q23 q32 q24 :); have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q33 :); have q43 := (fun (q35 : Reidx q21.stage)
        (q36 : ∀ (i : ShelfModel.Sample), ⌈Nat.cast 20 * s * Nat.cast (q8 (q21.run (q35.run i)))⌉₊ ≤ q23 (q35.run i)) => have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q23 (q35.run i))
        (@Transfer.Prog.models_empty q35.stage) (Rep.reidx q24 q35) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (qLog q4 D.arena.p (10 * s * ParamV.P u)) _ (fun i => q2 (q21.run (q35.run i))) q37
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q21) q35) :); have q39 := (Transfer.Prog.tr_readProp _ (fun ρ => (Nat.cast D.arena.p.val)⁻¹ ^ ρ.1.2 ≤ Real.exp (-ρ.2)) _ _ q38 :); have q41 := (fun (q40 : ShelfModel.Sample) => q0 _ _
        (q22 (q35.run q40)) _ (q36 q40) :); (Transfer.doneBase q35.stage _ (Transfer.finish _ _ q39 q41) :) :); (Transfer.dischargeProof _ _ _ ht _ q34 q43 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q21.stage Type ℕ) q44 :) :); (Transfer.dischargeProof _ _ _ h₁ _ q20 q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q47 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q49 :)
      exact Transfer.doneClose _ _ q51); clear t ht h₁; intro capture capture h₁ t ht)
  have ht' : 20 * s * _ ≤ (t : ℝ) := Nat.ceil_le.mp ht
  have hp := D.arena.p.property.pos
  rw [Real.exp_neg, inv_pow, ← Real.exp_log (show 0 < (D.arena.p.val : ℝ)^t by positivity),
    Real.log_pow]
  apply inv_anti₀ (Real.exp_pos _)
  rw [Real.exp_le_exp]
  refine le_trans h₁.le (le_trans (le_of_eq ?_) (mul_le_mul ht' D.arena.p_large u.P_pos.le
    (Nat.cast_nonneg _)))
  ring

lemma shift_good : W.shift.Good D.n := by
  let c := Real.log (D.arena.p.val * 2)
  have hp : 1 ≤ D.arena.p.val * (2:ℝ) := by
    have : 1 < (D.arena.p.val : ℝ) := by exact_mod_cast D.arena.p.property.one_lt
    linarith
  refine (W.gauge.good_of W.shift (c := c) (Real.log_nonneg hp) ?_ ?_ mount_pure).1
  · change Op.Bdd (mount D.script W.probe _) (std c * u.k D.n s)
    rw [mount_apply, Op.inflate_bdd]
    (suffices q0 : ∀ (capture : ℕ) (i j : Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) (g : Gate) (v : Arch (ActDataV.script D).K), ‖DFunLike.coe v (DFunLike.coe (Matrix.map (translate (Nat.cast D.arena.p.val) (upDy
       (Nat.cast capture * (s * ParamV.L u ^ 2)))) (MonoidAlgebra.single 1) i j).coeff g)‖ ≤ Real.exp (c * Nat.cast (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := D.n
        let q7 := ParamV.k u q4 s
        let q10 := ProbeV u q4 s
        have q12 := @Op.ofMatrix._proof_1 q10 ((ActDataV.script D).K) Gate ((ActDataV.script D).field) Gate.instGroup (shiftMat D s)
        have q24 := @ActDataV.nf u D
        have q25 := @ActDataV.gal u D
        have q29 := fun (q13 : ShelfModel.Stage) => have q27 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q13 q4 q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q14
          (@Transfer.Prog.models_empty q13) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q14 (@Transfer.Prog.models_empty q13) q15 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4
          (s * ParamV.L u ^ 2)) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => upDy (Nat.cast (q14 i) * (s * ParamV.L u ^ 2))) (@Transfer.Prog.models_empty q13) q18 :);
          have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => Fin (upDy (Nat.cast (q14 i) * (s * ParamV.L u ^ 2))))
          (@Transfer.Prog.models_empty q13) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => Fin (upDy (Nat.cast (q14 i) * (s * ParamV.L u ^ 2)))) q21 q20 :);
          have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q22 :); have q26 := (@Transfer.Prog.fits q13 ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) (Fin (upDy
          (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K) (fun ρ => translate (Nat.cast D.arena.p.val) (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4)
          (HMatrix q10 q10 ↥D.K) (fun i => ⟨PUnit.unit, q14 i⟩) q16 q23 :); (Transfer.doneBase q13 _ q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 Type ℕ) q27 :)
        let q32 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q10
        let q34 := opObj q10 (ActDataV.script D).K Gate
        let q35 : (Op q10 (ActDataV.script D).K Gate) := Op.ofMatrix (shiftMat D s)
        let q37 : (Hy ℝ) := hnatCast q7
        let q42 := std c * q37
        have q49 := fun (q1 : ShelfModel.Stage) => have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std c) _ (fun i => c) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ c) :); have q47 := (fun
          (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4
          (s * ParamV.L u ^ 2)) _ q5 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2))) (@Transfer.Prog.models_empty q1) q6 :);
          have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => Fin (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2))))
          (@Transfer.Prog.models_empty q1) q9 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q29) _ q30 :); have q33 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (ActDataV.script D).K) (HMatrix q10 q10 (ActDataV.script D).K) q32 (shiftMat D s) (fun i =>
          ⟨PUnit.unit, Fin (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2)))⟩) (fun i => translate (Nat.cast D.arena.p.val) (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2)))) q11 q31 :); have q36 := (@Transfer.Prog.models_push q1
          ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra (ActDataV.script D).K Gate)) q34 q32 q35 (fun i => ⟨PUnit.unit, Fin (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2)))⟩) (fun i => Matrix.map (translate
          (Nat.cast D.arena.p.val) (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2)))) (MonoidAlgebra.single 1)) q11 (Transfer.Prog.rep_read _ _ _ _ _ q12 _ q33) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast q7) _ q8 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q37 _ (fun i => Nat.cast (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2)))) q38 q39 :);
          have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul (std c) q37) _ q40 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q42 _ (fun i => c * Nat.cast (upDy (Nat.cast
          (q2 i) * (s * ParamV.L u ^ 2)))) q36 q41 :); have q44 := (@Transfer.Prog.tr_readProp q1 ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra (ActDataV.script D).K Gate)) × ℝ) (fun ρ => ∀ (i j : ρ.1.1.2) (g : Gate)
          (v : Arch (ActDataV.script D).K), ‖DFunLike.coe v (DFunLike.coe (ρ.1.2 i j).coeff g)‖ ≤ Real.exp ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra (ActDataV.script D).K Gate)) (fun ρ => ℝ)
          (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra (ActDataV.script D).K Gate)) q34 q32 q35) q42) (fun i => ⟨⟨⟨PUnit.unit, Fin (upDy (Nat.cast
          (q2 i) * (s * ParamV.L u ^ 2)))⟩, Matrix.map (translate (Nat.cast D.arena.p.val) (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2)))) (MonoidAlgebra.single 1)⟩, c * Nat.cast (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2)))⟩) q43 :);
          have q46 := (Transfer.finish (Op.Bdd q35 q42) _ q44 (fun (q45 : ShelfModel.Sample) => q0 (q2 q45)) :); (Transfer.doneBase q1 _ q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q47 :)
        exact Transfer.doneClose _ _ q49); intro capture)
    intro i j g v
    classical
    rw [Matrix.map_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split
    · refine (translate_arch v _ i j).trans (le_of_eq ?_)
      rw [mul_comm c, Real.exp_nat_mul]
      unfold c
      rw [Real.exp_log (one_pos.trans_le hp)]
    · simp [Real.exp_nonneg]
  · rw [shift, mount_apply, Op.inflate_integral]
    (suffices q0 : ∀ (capture : ℕ) (i j : Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) (g : Gate), IsIntegral ℤ (A := (ActDataV.script D).K) (DFunLike.coe (F := Gate →₀ (ActDataV.script D).K) (β := fun
       (x : Gate) => (ActDataV.script D).K) (MonoidAlgebra.coeff (Matrix.map (translate (Nat.cast (D.arena.p.val (p := fun (p : ℕ) => Nat.Prime p))) (upDy (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))))
       (MonoidAlgebra.single (OfNat.ofNat (nat_lit 1))) i j)) g : (ActDataV.script D).K) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := D.n
        let q9 := ProbeV u q4 s
        have q11 := @Op.ofMatrix._proof_1 q9 ((ActDataV.script D).K) Gate ((ActDataV.script D).field) Gate.instGroup (shiftMat D s)
        have q23 := @ActDataV.nf u D
        have q24 := @ActDataV.gal u D
        have q28 := fun (q12 : ShelfModel.Stage) => have q26 := (fun (q13 : ShelfModel.Sample → ℕ) (q14 : Rep q12 q4 q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q13
          (@Transfer.Prog.models_empty q12) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q13 (@Transfer.Prog.models_empty q12) q14 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4
          (s * ParamV.L u ^ 2)) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ParamV.k u q4 s) _ (fun i => upDy (Nat.cast (q13 i) * (s * ParamV.L u ^ 2))) (@Transfer.Prog.models_empty q12) q17 :);
          have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q9 _ (fun i => Fin (upDy (Nat.cast (q13 i) * (s * ParamV.L u ^ 2))))
          (@Transfer.Prog.models_empty q12) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q9 _ (fun i => Fin (upDy (Nat.cast (q13 i) * (s * ParamV.L u ^ 2)))) q20 q19 :);
          have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q21 :); have q25 := (@Transfer.Prog.fits q12 ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) (Fin (upDy
          (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K) (fun ρ => translate (Nat.cast D.arena.p.val) (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4)
          (HMatrix q9 q9 ↥D.K) (fun i => ⟨PUnit.unit, q13 i⟩) q15 q22 :); (Transfer.doneBase q12 _ q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type ℕ) q26 :)
        let q31 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q9
        have q39 := fun (q1 : ShelfModel.Stage) => have q37 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2)) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ParamV.k u q4 s) _ (fun i => upDy (Nat.cast
          (q2 i) * (s * ParamV.L u ^ 2))) (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ q9 _ (fun i => Fin (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2)))) (@Transfer.Prog.models_empty q1) q8 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q28) _ q29 :); have q32 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2
          (ActDataV.script D).K) (HMatrix q9 q9 (ActDataV.script D).K) q31 (shiftMat D s) (fun i => ⟨PUnit.unit, Fin (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2)))⟩) (fun i => translate (Nat.cast D.arena.p.val) (upDy (Nat.cast
          (q2 i) * (s * ParamV.L u ^ 2)))) q10 q30 :); have q33 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra (ActDataV.script D).K Gate)) (opObj q9 (ActDataV.script D).K Gate) q31
          (Op.ofMatrix (shiftMat D s)) (fun i => ⟨PUnit.unit, Fin (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2)))⟩) (fun i => Matrix.map (translate (Nat.cast D.arena.p.val) (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2))))
          (MonoidAlgebra.single 1)) q10 (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q32) :); have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2) (g : Gate), IsIntegral ℤ (DFunLike.coe (ρ.2 i j).coeff g)) _ _ q33 :);
          have q36 := (Transfer.finish (Op.Integral (G := Gate) (Op.ofMatrix (shiftMat D s))) _ q34 (fun (q35 : ShelfModel.Sample) => q0 (q2 q35)) :); (Transfer.doneBase q1 _ q36 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q37 :)
        exact Transfer.doneClose _ _ q39); intro capture)
    intro i j g
    classical
    rw [Matrix.map_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split
    · exact translate_integral (isIntegral_natCast _) i j
    · exact isIntegral_zero

variable (v : FinEmb D.K D.arena.p)

lemma shift_robust : Robust v W.shift := by
  apply mount_robust
  (suffices q0 : ∀ (capture : ℕ), IsUnit (M := Matrix (Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) (Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) (ActDataV.script D).K)
     (translate (Nat.cast (D.arena.p.val (p := fun (p : ℕ) => Nat.Prime p))) (upDy (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ∧ LocalBoth (ι := Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat
     (nat_lit 2))))) v (translate (Nat.cast (D.arena.p.val (p := fun (p : ℕ) => Nat.Prime p))) (upDy (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := D.n
      let q7 := ParamV.k u q4 s
      let q10 := ProbeV u q4 s
      have q27 := @ActDataV.nf u D
      have q28 := @ActDataV.gal u D
      have q32 := fun (q16 : ShelfModel.Stage) => have q30 := (fun (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q16 q4 q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q17 (@Transfer.Prog.models_empty q16) q18 :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q17 (@Transfer.Prog.models_empty q16) q18 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2)) _ q20 :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => upDy (Nat.cast (q17 i) * (s * ParamV.L u ^ 2))) (@Transfer.Prog.models_empty q16) q21 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => Fin (upDy (Nat.cast (q17 i) * (s * ParamV.L u ^ 2)))) (@Transfer.Prog.models_empty q16) q23 :);
        have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => Fin (upDy (Nat.cast (q17 i) * (s * ParamV.L u ^ 2)))) q24 q23 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q25 :); have q29 := (@Transfer.Prog.fits q16 ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K) (fun ρ =>
        translate (Nat.cast D.arena.p.val) (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4) (HMatrix q10 q10 ↥D.K) (fun i => ⟨PUnit.unit, q17 i⟩) q19 q26 :);
        (Transfer.doneBase q16 _ q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type ℕ) q30 :)
      have q41 := fun (q1 : ShelfModel.Stage) => have q39 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2)) _ q5 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2)))
        (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => Fin (upDy (Nat.cast
        (q2 i) * (s * ParamV.L u ^ 2)))) (@Transfer.Prog.models_empty q1) q9 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 q7) _ q8 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2)
        (FintObj q10) _ idxFin _ (fun i => inferInstance) q11 q12 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_2 q7) _ q8 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2)
        (DecEqObj q10) _ idxDec _ (fun i => inferInstance) q13 q14 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q32) _ q33 :); have q35 := (@Transfer.Prog.models_push q1 ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × DecidableEq ρ.1.2) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (ActDataV.script D).K) (HMatrix q10 q10
        (ActDataV.script D).K) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) (fun ρ => DecidableEq ρ.1.2) (DecEqObj q10) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Fintype ρ.2) (FintObj q10)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q10) idxFin) idxDec) (shiftMat D s) (fun i => ⟨⟨⟨PUnit.unit, Fin (upDy (Nat.cast
        (q2 i) * (s * ParamV.L u ^ 2)))⟩, inferInstance⟩, inferInstance⟩) (fun i => translate (Nat.cast D.arena.p.val) (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2)))) q15 q34 :); have q36 := (Transfer.Prog.tr_readProp _ (fun
        (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × DecidableEq ρ.1.2) × Matrix ρ.1.1.2 ρ.1.1.2 (ActDataV.script D).K) => @And (@IsUnit (Matrix ρ.1.1.1.2 ρ.1.1.1.2 (ActDataV.script D).K) (@Semiring.toMonoid
        (Matrix ρ.1.1.1.2 ρ.1.1.1.2 (ActDataV.script D).K) (@Matrix.semiring ρ.1.1.1.2 ((ActDataV.script D).K) _ ρ.1.1.2 ρ.1.2)) ρ.2) (@LocalBoth D.arena.p ((ActDataV.script D).K) _ ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 v ρ.2)) _ _ q35 :);
        have q38 := (Transfer.finish _ _ q36 (fun (q37 : ShelfModel.Sample) => q0 (q2 q37)) :); (Transfer.doneBase q1 _ q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q39 :)
      exact Transfer.doneClose _ _ q41); intro capture)
  refine ⟨translate_unit .., fun i j => finEmb_norm_le_one v
    ⟨_, translate_integral (isIntegral_natCast _) i j⟩, ?_⟩
  intro i j
  have e (x : D.K) (k) : Ring.inverse (translate x k) = translate (-x) k := by
    apply (translate_unit x k).mul_left_cancel
    rw [Ring.mul_inverse_cancel _ (translate_unit ..), translate_inverse]
  rw [e]
  exact finEmb_norm_le_one v ⟨_, translate_integral (isIntegral_natCast _).neg i j⟩

include W in
lemma divAt_decay {X : D.script.R}
    (h : ∀ i j g, X.coeff i j g ≠ 0 → ∃ t : ℕˢ, band D.n s ≤ t ∧
      Op.vn v (X.coeff i j g) ≤ (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => (Nat.cast D.arena.p.val)⁻¹ ^ (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty t) (fixed ℝ) (by
                                    (set_option backward.isDefEq.respectTransparency false in
                                     have q5 := @ActDataV.nf u D
                                     have q6 := @ActDataV.gal u D
                                     have q10 := fun (q1 : ShelfModel.Stage) => have q8 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q2
                                       (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.fits _ (fun ρ => ℝ) ((fun ρ => (Nat.cast D.arena.p.val)⁻¹ ^ ρ.2 : ((_ : PUnit.{1}) × ℕ → ℝ)) :) _ (fixed ℝ) _ q4
                                       (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q7 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q8 :)
                                     exact Transfer.doneClose _ _ q10)))) :
    X.DivAt D.n v (10*s*u.P) := by
  refine Op.divAt_iff.mpr (fun i j g => ?_)
  by_cases hz : X.coeff i j g = 0
  · rw [hz]
    (suffices q0 : ∀ (capture : ℝ), ‖DFunLike.coe v 0‖ ≤ Real.exp (-capture) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q4 := @ActDataV.nf u D
        have q5 := @ActDataV.gal u D
        let q6 := D.arena.p
        have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
        let q8 := qLog D.n q6 (10 * s * ParamV.P u)
        have q9 := @IntermediateField.instSubfieldClass ℚ ℂ Rat.instField Complex.instField DivisionRing.toRatAlgebra
        have q10 := @SubringClass.toSubsemiringClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q9)
        have q11 := @SubsemiringClass.toAddSubmonoidClass _ _ _ _ q10
        have q12 := @AddSubmonoidClass.toZeroMemClass _ _ _ _ q11
        have q13 := @Op.vn._proof_1 ↥D.K (IntermediateField.toField D.K) q6 v 0
        have q15 := primeFact q6
        have q16 := FinEmb._proof_1 q6
        have q17 := FinEmb._proof_2 q6
        have q18 := FinEmb._proof_3 q6
        let q20 := -q8
        have q31 := fun (q1 : ShelfModel.Stage) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ↥D.K) (fixed ↥D.K) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ((ActDataV.script D).K) 0) :);
          have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Op.vn v 0) _ (fun i => ‖DFunLike.coe v 0‖) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q14) :); have q29 := (fun
          (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 q8 q2) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q8 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instNegHy._proof_1 ℝ Real.instNeg q8) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q20 _ (fun i => -q2 i) (@Transfer.Prog.models_empty q1) q22 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _
          (hexp._proof_1 q20) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hexp q20) _ (fun i => Real.exp (-q2 i)) q19 q24 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q25 :);
          have q28 := (Transfer.finish _ _ q26 (fun (q27 : ShelfModel.Sample) => q0 (q2 q27)) :); (Transfer.doneBase q1 _ q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q29 :)
        exact Transfer.doneClose _ _ q31); intro capture)
    simp [Real.exp_nonneg]
  obtain ⟨t,ht,ht'⟩ := h i j g hz
  have hd := W.decay t ht
  (suffices q0 : ∀ (capture : Type), ∀ {x17 : @Matrix capture capture (@MonoidAlgebra ((ActDataV.script D).K) Gate (@DivisionSemiring.toSemiring ((ActDataV.script D).K) (@Semifield.toDivisionSemiring ((ActDataV.script D).K)
     (@Field.toSemifield ((ActDataV.script D).K) ((ActDataV.script D).field)))))}, ∀ (x18 : capture), ∀ (x19 : capture), ∀ (x20 : Gate), ∀ (x21 : ℕ), (@LE.le ℝ _ (@norm (Cp D.arena.p) _ (@DFunLike.coe (FinEmb (↥D.K) D.arena.p) ↥D.K
     (fun x => Cp D.arena.p) _ v (DFunLike.coe (x17 x18 x19).coeff x20))) ((Nat.cast D.arena.p.val)⁻¹ ^ x21)) → ∀ (x23 : ℝ), ((Nat.cast D.arena.p.val)⁻¹ ^ x21 ≤ Real.exp (-x23)) → @LE.le ℝ _ (@norm (Cp D.arena.p) _ (@DFunLike.coe (FinEmb
     (↥D.K) D.arena.p) ↥D.K (fun x => Cp D.arena.p) _ v (@DFunLike.coe (@Finsupp Gate ↥D.K instMulZeroClassOfSemiring.toZero) Gate (fun x => ↥D.K) _ (@MonoidAlgebra.coeff ↥D.K Gate _ (x17 x18 x19)) x20))) (Real.exp (-x23)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := (ActDataV.script D).S
      let q11 := opObj q4 (ActDataV.script D).K Gate
      have q22 := @ActDataV.nf u D
      have q23 := @ActDataV.gal u D
      let q24 := D.arena.p
      have q25 := @Op.vn._proof_1 ↥D.K (IntermediateField.toField D.K) q24 v (Op.coeff X i j g)
      have q26 := @Op.coeff._proof_1 q4 ((ActDataV.script D).K) Gate ((ActDataV.script D).field) X i j g
      let q33 := fixed ℝ
      have q34 := primeFact q24
      have q35 := FinEmb._proof_1 q24
      have q36 := FinEmb._proof_2 q24
      have q37 := FinEmb._proof_3 q24
      have q46 := fun (q39 : ShelfModel.Stage) => have q44 := (fun (q40 : ShelfModel.Sample → ℕ) (q41 : Rep q39 t q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q40 (@Transfer.Prog.models_empty q39) q41 :);
        have q43 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => (Nat.cast q24.val)⁻¹ ^ ρ.2) _ q33 _ q42 (@Transfer.tr_std q39 Type ℝ) :); (Transfer.doneBase q39 _ q43 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 Type ℕ) q44 :)
      have q49 := Transfer.doneClose _ _ q46
      have q56 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
      let q57 := qLog D.n q24 (10 * s * ParamV.P u)
      have q63 := @Op.vn._proof_1 ↥D.K (IntermediateField.toField D.K) q24 v (Op.coeff X i j g)
      have q64 := @Op.coeff._proof_1 q4 ↥D.K Gate (IntermediateField.toField D.K) X i j g
      let q73 := -q57
      have q98 := fun (q1 : ShelfModel.Stage) => have q96 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ q2 q5 q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra
        (ActDataV.script D).K Gate)) _ _ q6 :); have q95 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run i)) (q2 (q8.run i)) (MonoidAlgebra (ActDataV.script D).K Gate)) (q10 : Rep q8.stage X q9) =>
        have q93 := (fun (q12 : Reidx q8.stage) (q13 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run i))) (q14 : Rep q12.stage i q13) => have q91 := (fun (q15 : Reidx q12.stage) (q16 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run
        (q15.run i)))) (q17 : Rep q15.stage j q16) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q8.run (q12.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q8) q12) q15) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra (ActDataV.script D).K Gate)) q11 _ X _ (fun i => q9 (q12.run (q15.run i))) q27 (@Rep.reidx _ q11 _ X _
        (@Rep.reidx _ q11 _ X q9 q10 q12) q15) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q4 _ i _ (fun i => q13 (q15.run i)) q28 (Rep.reidx q14 q15) :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) q4 _ j _ q16 q29 q17 :); have q89 := (fun (q18 : ShelfModel.Sample → Gate) (q19 : Rep q15.stage g q18) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Gate) (fixed Gate) _ g _ q18 q30 q19 :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => ↥D.K) (fixed ↥D.K) _ (Op.coeff X i j g) _ (fun i => DFunLike.coe (q9 (q12.run (q15.run i)) (q13 (q15.run i)) (q16 i)).coeff (q18 i)) (@Transfer.Prog.models_empty q15.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q31) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ (Op.vn v (Op.coeff X i j g)) _ (fun i => ‖DFunLike.coe v (DFunLike.coe (q9 (q12.run (q15.run i)) (q13 (q15.run i))
        (q16 i)).coeff (q18 i))‖) (@Transfer.Prog.models_empty q15.stage) (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q32) :); have q87 := (fun (q20 : ShelfModel.Sample → ℕ) (q21 : Rep q15.stage t q20) =>
        have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q20 (@Transfer.Prog.models_empty q15.stage) q21 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q46) _ q47 :);
        have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => (Nat.cast q24.val)⁻¹ ^ ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
        (fixed ℕ) Transfer.Prog.empty t) q33 q49) _ (fun i => (Nat.cast q24.val)⁻¹ ^ q20 i) q38 q48 :); have q51 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q50 :); have q86 := (fun (q52 : Reidx q15.stage)
        (q53 : ∀ (i : ShelfModel.Sample), ‖DFunLike.coe v (DFunLike.coe (q9 (q12.run (q15.run (q52.run i))) (q13 (q15.run (q52.run i))) (q16 (q52.run i))).coeff (q18 (q52.run i)))‖ ≤ (Nat.cast q24.val)⁻¹ ^ q20 (q52.run i)) =>
        have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q20 (q52.run i)) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx q21 q52) :); have q84 := (fun (q54 : ShelfModel.Sample → ℝ)
        (q55 : Rep q52.stage q57 q54) => have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ q57 _ q54 q58 q55 :); have q60 := (Transfer.Prog.tr_readProp _ (fun ρ => (Nat.cast q24.val)⁻¹ ^ ρ.1.2 ≤ Real.exp (-ρ.2)) _ _ q59 :);
        have q83 := (fun (q61 : Reidx q52.stage) (q62 : ∀ (i : ShelfModel.Sample), (Nat.cast q24.val)⁻¹ ^ q20 (q52.run (q61.run i)) ≤ Real.exp (-q54 (q61.run i))) => have q65 := (Rep.reidx (@Rep.reidx _ q11 _ X _ (@Rep.reidx _ q11 _ X _
        (@Rep.reidx _ q11 _ X q9 q10 q12) q15) q52) q61 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q8.run (q12.run (q15.run (q52.run (q61.run i))))))
        (@Transfer.Prog.models_empty q61.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q12) q15) q52) q61) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra
        (↥D.K) Gate)) (opObj q4 (↥D.K) Gate) _ X _ (fun i => q9 (q12.run (q15.run (q52.run (q61.run i))))) q66 q65 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q4 _ i _ (fun i => q13 (q15.run (q52.run (q61.run i)))) q67
        (@Rep.reidx _ q4 _ i _ (@Rep.reidx _ q4 _ i _ (Rep.reidx q14 q15) q52) q61) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q4 _ j _ (fun i => q16 (q52.run (q61.run i))) q68 (@Rep.reidx _ q4 _ j _
        (@Rep.reidx _ q4 _ j q16 q17 q52) q61) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Gate) (fixed Gate) _ g _ (fun i => q18 (q52.run (q61.run i))) q69 (Rep.reidx (Rep.reidx q19 q52) q61) :);
        have q71 := (Transfer.Prog.models_push _ (fun ρ => ↥D.K) (fixed ↥D.K) _ (Op.coeff X i j g) _ (fun i => DFunLike.coe (q9 (q12.run (q15.run (q52.run (q61.run i)))) (q13 (q15.run (q52.run (q61.run i)))) (q16 (q52.run
        (q61.run i)))).coeff (q18 (q52.run (q61.run i)))) (@Transfer.Prog.models_empty q61.stage) (Transfer.Prog.rep_read _ _ _ _ _ q64 _ q70) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ (Op.vn v (Op.coeff X i j g)) _
        (fun i => ‖DFunLike.coe v (DFunLike.coe (q9 (q12.run (q15.run (q52.run (q61.run i)))) (q13 (q15.run (q52.run (q61.run i)))) (q16 (q52.run (q61.run i)))).coeff (q18 (q52.run (q61.run i))))‖) (@Transfer.Prog.models_empty q61.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q63 _ q71) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ q57 _ (fun i => q54 (q61.run i)) (@Transfer.Prog.models_empty q61.stage) (Rep.reidx q55 q61) :);
        have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℝ Real.instNeg q57) _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ q73 _ (fun i => -q54 (q61.run i))
        (@Transfer.Prog.models_empty q61.stage) q75 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q73) _ q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ (hexp q73) _ (fun i => Real.exp (-q54
        (q61.run i))) q72 q77 :); have q79 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q78 :); have q81 := (fun (q80 : ShelfModel.Sample) => q0 _ _ _ _ _ (q53 (q61.run q80)) _ (q62 q80) :); (Transfer.doneBase q61.stage _
        (Transfer.finish _ _ q79 q81) :) :); (Transfer.dischargeProof _ _ _ hd _ q60 q83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52.stage Type ℝ) q84 :) :); (Transfer.dischargeProof _ _ _ ht' _ q51 q86 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type ℕ) q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type Gate) q89 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx
        (Rep.reidx q3 q8) q12) q91 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q8) q93 :) :); (Transfer.discharge _ _ q11 _ _ q7 q95 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q96 :)
      exact Transfer.doneClose _ _ q98); clear X h i j g hz t ht ht' hd; intro capture X i j g t ht' capture hd)
  exact ht'.trans hd

private def narrowMat (D : ActDataV u) (s : ℝ) :
    HMatrix (ProbeV u D.n s) (ProbeV u D.n s) D.K :=
  Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (Fin (upDy (Nat.cast (delta% ρ.2) * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast (delta% ρ.2) * (s * ParamV.L u ^ 2)))) ↥D.K) (fun ρ => DFunLike.coe Matrix.of fun i j =>
    if i.val ≤ j.val + ⌈Nat.cast 20 * s * Nat.cast (delta% ρ.2)⌉₊ then translate (Nat.cast D.arena.p.val) (upDy (Nat.cast (delta% ρ.2) * (s * ParamV.L u ^ 2))) i j else 0) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
    (fixed ℕ) Transfer.Prog.empty (delta% D.toSpectator.2)) (HMatrix (ProbeV u D.n s) (ProbeV u D.n s) ↥D.K) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q4 := D.n
       let q10 := ProbeV u q4 s
       have q14 := @ActDataV.nf u D
       have q15 := @ActDataV.gal u D
       have q16 := @IntermediateField.instSubfieldClass ℚ ℂ Rat.instField Complex.instField DivisionRing.toRatAlgebra
       have q17 := @SubringClass.toSubsemiringClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q16)
       have q18 := @SubsemiringClass.toAddSubmonoidClass _ _ _ _ q17
       have q19 := @AddSubmonoidClass.toZeroMemClass _ _ _ _ q18
       have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ q6 :);
         have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ParamV.k u q4 s) _ (fun i => upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_readType _
         (fun ρ => Fin ρ.2) _ _ q8 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => Fin (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2))) :) (@Transfer.Prog.models_empty q1) q9 :);
         have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => Fin (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2))) :) q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ =>
         Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q12 :); have q20 := (Transfer.Prog.fits _ ((fun ρ => Matrix (Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K : ((_ : PUnit.{1}) × ℕ → Type)) :)
         ((fun ρ => DFunLike.coe Matrix.of fun i j => if i.val ≤ j.val + ⌈Nat.cast 20 * s * Nat.cast ρ.2⌉₊ then translate (Nat.cast D.arena.p.val) (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2))) i j else 0 : ((ρ : (_ : PUnit.{1}) × ℕ) → Matrix
         (Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K :)) :) _ (HMatrix q10 q10 ↥D.K) _ q5 q13 :); (Transfer.doneBase q1 _ q20 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q21 :)
       exact Transfer.doneClose _ _ q23))

set_option maxHeartbeats 4000000 in
private lemma shift_narrow :
    (W.shift - mount D.script W.probe (narrowMat D s)).DivAt D.n v (10*s*u.P) := by
  rw [shift, ← map_sub]
  refine W.divAt_decay v (fun i j g h => ?_)
  have he := mount_coeff h
  rw [he] at h ⊢
  generalize W.probe i = a, W.probe j = b at *
  (suffices q0 : ∀ (capture : ℕ), ∀ (x14 : Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))), ∀ (x15 : Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))), (@Not (@Eq ((ActDataV.script D).K) (@HSub.hSub (Matrix (Fin (upDy
     (Nat.cast capture * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) (ActDataV.script D).K) (Matrix (Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) (Fin (upDy
     (Nat.cast capture * (s * ParamV.L u ^ 2)))) (ActDataV.script D).K) (Matrix (Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) (ActDataV.script D).K) (@instHSub (Matrix (Fin
     (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) (ActDataV.script D).K) (@Matrix.sub (Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) (Fin (upDy
     (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ActDataV.script D).K) (@SubNegMonoid.toSub ((ActDataV.script D).K) (@AddGroup.toSubNegMonoid ((ActDataV.script D).K) (@AddCommGroup.toAddGroup ((ActDataV.script D).K) _))))) (translate
     (Nat.cast D.arena.p.val) (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) (@DFunLike.coe ((Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2))) → Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2))) → ↥D.K) ≃ Matrix (Fin (upDy
     (Nat.cast capture * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ↥D.K) (Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2))) → Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2))) → ↥D.K) (fun x =>
     Matrix (Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ↥D.K) _ Matrix.of (fun (x16 : Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) => fun (x17 : Fin (upDy
     (Nat.cast capture * (s * ParamV.L u ^ 2)))) => @ite ↥D.K (x16.val ≤ x17.val + ⌈Nat.cast (nat_lit 20) * s * Nat.cast capture⌉₊) _ (translate (Nat.cast D.arena.p.val) (upDy (Nat.cast capture * (s * ParamV.L u ^ 2))) x16 x17)
     (@OfNat.ofNat ↥D.K (nat_lit 0) (@Zero.toOfNat0 ↥D.K (@ZeroMemClass.zero Amb ℂ _ _ narrowMat._proof_1 D.K))))) x14 x15) 0)) → @Exists ℕ (fun (t : ℕ) => @And (⌈Nat.cast (nat_lit 20) * s * Nat.cast capture⌉₊ ≤ t) (@LE.le ℝ _ (@norm
     (Cp D.arena.p) _ (@DFunLike.coe (FinEmb (↥D.K) D.arena.p) ↥D.K (fun x => Cp D.arena.p) _ v (@HSub.hSub (Matrix (Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2))))
     (ActDataV.script D).K) (Matrix (Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) (ActDataV.script D).K) (Matrix (Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) (Fin
     (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) (ActDataV.script D).K) (@instHSub (Matrix (Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) (ActDataV.script D).K)
     (@Matrix.sub (Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ActDataV.script D).K) (@SubNegMonoid.toSub ((ActDataV.script D).K) (@AddGroup.toSubNegMonoid
     ((ActDataV.script D).K) (@AddCommGroup.toAddGroup ((ActDataV.script D).K) _))))) (translate (Nat.cast D.arena.p.val) (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) (@DFunLike.coe ((Fin (upDy
     (Nat.cast capture * (s * ParamV.L u ^ 2))) → Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2))) → ↥D.K) ≃ Matrix (Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ↥D.K) (Fin
     (upDy (Nat.cast capture * (s * ParamV.L u ^ 2))) → Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2))) → ↥D.K) (fun x => Matrix (Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) (Fin (upDy
     (Nat.cast capture * (s * ParamV.L u ^ 2)))) ↥D.K) _ Matrix.of (fun (x18 : Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) => fun (x19 : Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) => @ite ↥D.K
     (x18.val ≤ x19.val + ⌈Nat.cast (nat_lit 20) * s * Nat.cast capture⌉₊) _ (translate (Nat.cast D.arena.p.val) (upDy (Nat.cast capture * (s * ParamV.L u ^ 2))) x18 x19) (@OfNat.ofNat ↥D.K (nat_lit 0) (@Zero.toOfNat0 ↥D.K
     (@ZeroMemClass.zero Amb ℂ _ _ narrowMat._proof_1 D.K))))) x14 x15))) ((Nat.cast D.arena.p.val)⁻¹ ^ t))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := D.n
      let q7 := ParamV.k u q4 s
      let q13 := ProbeV u q4 s
      let q19 := HMatrix q13 q13 (ActDataV.script D).K
      let q20 := narrowMat D s
      let q21 := shiftMat D s - q20
      have q22 := @HMatrix.entry._proof_1 q13 q13 ((ActDataV.script D).K) q21 a b
      let q27 := GermKit.U.standard Type
      have q30 := @HMatrix.instSubEl._proof_1 q13 q13 ((ActDataV.script D).K) ((IntermediateField.toField D.K).toDivisionRing.toAddCommGroup.toSub) (shiftMat D s) q20
      have q42 := @ActDataV.nf u D
      have q43 := @ActDataV.gal u D
      let q44 := D.arena.p
      let q45 := HMatrix q13 q13 ↥D.K
      have q49 := fun (q31 : ShelfModel.Stage) => have q47 := (fun (q32 : ShelfModel.Sample → ℕ) (q33 : Rep q31 q4 q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q32 (@Transfer.Prog.models_empty q31) q33 :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q32 (@Transfer.Prog.models_empty q31) q33 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ q35 :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => upDy (Nat.cast (q32 i) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q31) q36 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ q13 _ (fun i => Fin (upDy (Nat.cast (q32 i) * (s * ParamV.L u ^ 2))) :) (@Transfer.Prog.models_empty q31) q38 :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ q13 _ (fun i => Fin (upDy (Nat.cast (q32 i) * (s * ParamV.L u ^ 2))) :) q39 q38 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q40 :); have q46 := (Transfer.Prog.fits _ ((fun ρ => Matrix (Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K : ((_ : PUnit.{1}) × ℕ → Type)) :)
        ((fun ρ => translate (Nat.cast q44.val) (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2))) : ((ρ : (_ : PUnit.{1}) × ℕ) → Matrix (Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) (Fin (upDy
        (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K :)) :) _ q45 _ q34 q41 :); (Transfer.doneBase q31 _ q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q47 :)
      have q64 := @IntermediateField.instSubfieldClass ℚ ℂ Rat.instField Complex.instField DivisionRing.toRatAlgebra
      have q65 := @SubringClass.toSubsemiringClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q64)
      have q66 := @SubsemiringClass.toAddSubmonoidClass _ _ _ _ q65
      have q67 := @AddSubmonoidClass.toZeroMemClass _ _ _ _ q66
      have q71 := fun (q53 : ShelfModel.Stage) => have q69 := (fun (q54 : ShelfModel.Sample → ℕ) (q55 : Rep q53 q4 q54) => have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q54 (@Transfer.Prog.models_empty q53) q55 :);
        have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q54 (@Transfer.Prog.models_empty q53) q55 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ q57 :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => upDy (Nat.cast (q54 i) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q53) q58 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ q13 _ (fun i => Fin (upDy (Nat.cast (q54 i) * (s * ParamV.L u ^ 2))) :) (@Transfer.Prog.models_empty q53) q60 :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ q13 _ (fun i => Fin (upDy (Nat.cast (q54 i) * (s * ParamV.L u ^ 2))) :) q61 q60 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q62 :); have q68 := (Transfer.Prog.fits _ ((fun ρ => Matrix (Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K : ((_ : PUnit.{1}) × ℕ → Type)) :)
        ((fun ρ => DFunLike.coe Matrix.of fun i j => if i.val ≤ j.val + ⌈Nat.cast 20 * s * Nat.cast ρ.2⌉₊ then translate (Nat.cast q44.val) (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2))) i j else 0 : ((ρ : (_ : PUnit.{1}) × ℕ) → Matrix (Fin
        (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K :)) :) _ q45 _ q56 q63 :); (Transfer.doneBase q53 _ q68 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q53 Type ℕ) q69 :)
      let q78 := HMatrix.entry q21 a b
      let q86 : (Hy ℝ) := hnatCast q4
      let q87 := 20 * std s * q86
      have q88 := @instMulHy._proof_1 ℝ Real.instMul (20 * std s) q86
      have q98 := @Op.vn._proof_1 ↥D.K (IntermediateField.toField D.K) q44 v q78
      have q112 := primeFact q44
      have q113 := FinEmb._proof_1 q44
      have q114 := FinEmb._proof_2 q44
      have q115 := FinEmb._proof_3 q44
      have q141 := fun (q1 : ShelfModel.Stage) => have q139 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ q5 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2)) :)
        (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q138 := (fun (q10 : Reidx q1) (q11 : ((i : ShelfModel.Sample) → Fin (upDy (Nat.cast (q2
        (q10.run i)) * (s * ParamV.L u ^ 2))) :)) (q12 : Rep q10.stage a q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => upDy (Nat.cast (q2 (q10.run i)) * (s * ParamV.L u ^ 2)) :)
        (@Transfer.Prog.models_empty q10.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q10.stage)
        (@Rep.reidx q1 _ _ _ q2 q3 q10))) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :); have q137 := (fun (q16 : Reidx q10.stage) (q17 : ((i : ShelfModel.Sample) → Fin (upDy (Nat.cast (q2 (q10.run
        (q16.run i))) * (s * ParamV.L u ^ 2))) :)) (q18 : Rep q16.stage b q17) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q10.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx
        (Rep.reidx q3 q10) q16) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => upDy (Nat.cast (q2
        (q10.run (q16.run i))) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q16.stage) q24 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q25 :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q27 _ q13 _ (fun i => Fin (upDy (Nat.cast (q2 (q10.run (q16.run i))) * (s * ParamV.L u ^ 2))) :) (@Transfer.Prog.models_empty q16.stage) q26 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ q13 _ (fun i =>
        Fin (upDy (Nat.cast (q2 (q10.run (q16.run i))) * (s * ParamV.L u ^ 2))) :) q28 q26 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ (fun i => q2 (q10.run (q16.run i)))
        (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q10) q16) :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q49) _ q50 :); have q52 := (@Transfer.Prog.models_push q16.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q27 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q27 Transfer.Prog.empty q13) q13) (shiftMat D s) ((fun i => ⟨⟨PUnit.unit, Fin (upDy (Nat.cast (q2 (q10.run (q16.run i))) * (s * ParamV.L u ^ 2)))⟩, Fin (upDy (Nat.cast (q2 (q10.run
        (q16.run i))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) ((fun i => translate (Nat.cast q44.val) (upDy (Nat.cast (q2 (q10.run
        (q16.run i))) * (s * ParamV.L u ^ 2))) : ((i : ShelfModel.Sample) → Matrix (Fin (upDy (Nat.cast (q2 (q10.run (q16.run i))) * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast (q2 (q10.run
        (q16.run i))) * (s * ParamV.L u ^ 2)))) ↥D.K :)) :) q29 q51 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q71) _ q50 :); have q73 := (@Transfer.Prog.models_push q16.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 (ActDataV.script D).K) q19 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2
        (ActDataV.script D).K) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q27 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q27 Transfer.Prog.empty q13) q13) (shiftMat D s)) q20 ((fun i => ⟨⟨⟨PUnit.unit, Fin (upDy
        (Nat.cast (q2 (q10.run (q16.run i))) * (s * ParamV.L u ^ 2)))⟩, Fin (upDy (Nat.cast (q2 (q10.run (q16.run i))) * (s * ParamV.L u ^ 2)))⟩, translate (Nat.cast q44.val) (upDy (Nat.cast (q2 (q10.run
        (q16.run i))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K)) :) ((fun i => DFunLike.coe Matrix.of fun i_1 j =>
        if i_1.val ≤ j.val + ⌈Nat.cast 20 * s * Nat.cast (q2 (q10.run (q16.run i)))⌉₊ then translate (Nat.cast q44.val) (upDy (Nat.cast (q2 (q10.run (q16.run i))) * (s * ParamV.L u ^ 2))) i_1 j else 0 : ((i : ShelfModel.Sample) → Matrix
        (Fin (upDy (Nat.cast (q2 (q10.run (q16.run i))) * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast (q2 (q10.run (q16.run i))) * (s * ParamV.L u ^ 2)))) ↥D.K :)) :) q52 q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) q19 _ q21 _ ((fun i => translate (Nat.cast q44.val) (upDy (Nat.cast (q2 (q10.run (q16.run i))) * (s * ParamV.L u ^ 2))) - DFunLike.coe Matrix.of fun i_1 j =>
        if i_1.val ≤ j.val + ⌈Nat.cast 20 * s * Nat.cast (q2 (q10.run (q16.run i)))⌉₊ then translate (Nat.cast q44.val) (upDy (Nat.cast (q2 (q10.run (q16.run i))) * (s * ParamV.L u ^ 2))) i_1 j else 0 : ((i : ShelfModel.Sample) → Matrix
        (Fin (upDy (Nat.cast (q2 (q10.run (q16.run i))) * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast (q2 (q10.run (q16.run i))) * (s * ParamV.L u ^ 2)))) (ActDataV.script D).K :)) :) q29 (Transfer.Prog.rep_read _ _ _ _ _ q30 _ q73) :);
        have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q13 _ a _ (fun i => q11 (q16.run i)) q74 (@Rep.reidx _ q13 _ a q11 q12 q16) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q13 _ b _ q17 q75 q18 :);
        have q77 := (@Transfer.tr_std q16.stage ((ActDataV.script D).K) 0 :); have q79 := (Transfer.tr_eq _ _ q78 _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q76) q77 :); have q135 := (fun (q80 : Reidx q16.stage)
        (q81 : (∀ (x66 : ShelfModel.Sample), @Not (@Eq ((ActDataV.script D).K) (@HSub.hSub (Matrix (Fin (upDy (Nat.cast (q2 (q10.run (q16.run (q80.run x66)))) * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast (q2 (q10.run (q16.run
        (q80.run x66)))) * (s * ParamV.L u ^ 2)))) (ActDataV.script D).K) (Matrix (Fin (upDy (Nat.cast (q2 (q10.run (q16.run (q80.run x66)))) * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast (q2 (q10.run (q16.run
        (q80.run x66)))) * (s * ParamV.L u ^ 2)))) (ActDataV.script D).K) (Matrix (Fin (upDy (Nat.cast (q2 (q10.run (q16.run (q80.run x66)))) * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast (q2 (q10.run (q16.run
        (q80.run x66)))) * (s * ParamV.L u ^ 2)))) (ActDataV.script D).K) _ (translate (Nat.cast q44.val) (upDy (Nat.cast (q2 (q10.run (q16.run (q80.run x66)))) * (s * ParamV.L u ^ 2)))) (DFunLike.coe Matrix.of fun i j =>
        if i.val ≤ j.val + ⌈Nat.cast 20 * s * Nat.cast (q2 (q10.run (q16.run (q80.run x66))))⌉₊ then translate (Nat.cast q44.val) (upDy (Nat.cast (q2 (q10.run (q16.run (q80.run x66)))) * (s * ParamV.L u ^ 2))) i j else 0) (q11 (q16.run
        (q80.run x66))) (q17 (q80.run x66))) 0) :)) => have q130 := (fun (q82 : Obj.El (fixed ℕ)) (q83 : Reidx q80.stage) (q84 : ShelfModel.Sample → ℕ) (q85 : Rep q83.stage q82 q84) => have q89 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul 20 (std s)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q83.stage) (@Transfer.tr_std _ ℝ _))
        (@Transfer.tr_std _ ℝ s)) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (20 * std s) _ (fun i => Nat.cast 20 * s) (@Transfer.Prog.models_empty q83.stage) q89 :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q83.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx
        (Rep.reidx q3 q10) q16) q80) q83)) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q86 _ (fun i => Nat.cast (q2 (q10.run (q16.run (q80.run (q83.run i)))))) q90 q91 :); have q93 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ q87 _ (fun i => Nat.cast 20 * s * Nat.cast (q2 (q10.run (q16.run (q80.run (q83.run i)))))) (@Transfer.Prog.models_empty q83.stage) (Transfer.Prog.rep_read _ _ _ _ _ q88 _ q92) :);
        have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (hnceil._proof_1 q87) _ q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (band q4 s) _ (fun i => ⌈Nat.cast 20 * s * Nat.cast (q2 (q10.run (q16.run (q80.run
        (q83.run i)))))⌉₊) (@Transfer.Prog.models_empty q83.stage) q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q82 _ q84 q95 q85 :); have q97 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q96 :);
        have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q83.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (Rep.reidx (Rep.reidx q3 q10) q16) q80) q83)) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => upDy (Nat.cast (q2 (q10.run (q16.run (q80.run (q83.run i))))) * (s * ParamV.L u ^ 2)) :)
        (@Transfer.Prog.models_empty q83.stage) q99 :); have q101 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ q13 _ (fun i => Fin (upDy (Nat.cast (q2
        (q10.run (q16.run (q80.run (q83.run i))))) * (s * ParamV.L u ^ 2))) :) (@Transfer.Prog.models_empty q83.stage) q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ q13 _ (fun i => Fin (upDy (Nat.cast (q2 (q10.run
        (q16.run (q80.run (q83.run i))))) * (s * ParamV.L u ^ 2))) :) q102 q101 :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q49) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q83.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q10) q16) q80) q83)) :); have q105 := (@Transfer.Prog.models_push q83.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q27 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q27 Transfer.Prog.empty q13) q13) (shiftMat D s) ((fun i => ⟨⟨PUnit.unit, Fin
        (upDy (Nat.cast (q2 (q10.run (q16.run (q80.run (q83.run i))))) * (s * ParamV.L u ^ 2)))⟩, Fin (upDy (Nat.cast (q2 (q10.run (q16.run (q80.run
        (q83.run i))))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) ((fun i => translate (Nat.cast q44.val) (upDy (Nat.cast (q2 (q10.run (q16.run (q80.run
        (q83.run i))))) * (s * ParamV.L u ^ 2))) : ((i : ShelfModel.Sample) → Matrix (Fin (upDy (Nat.cast (q2 (q10.run (q16.run (q80.run (q83.run i))))) * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast (q2 (q10.run (q16.run (q80.run
        (q83.run i))))) * (s * ParamV.L u ^ 2)))) ↥D.K :)) :) q103 q104 :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q71) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q83.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q10) q16) q80) q83)) :); have q107 := (@Transfer.Prog.models_push q83.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 (ActDataV.script D).K) q19 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2
        (ActDataV.script D).K) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q27 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q27 Transfer.Prog.empty q13) q13) (shiftMat D s)) q20 ((fun i => ⟨⟨⟨PUnit.unit, Fin (upDy
        (Nat.cast (q2 (q10.run (q16.run (q80.run (q83.run i))))) * (s * ParamV.L u ^ 2)))⟩, Fin (upDy (Nat.cast (q2 (q10.run (q16.run (q80.run (q83.run i))))) * (s * ParamV.L u ^ 2)))⟩, translate (Nat.cast q44.val) (upDy (Nat.cast (q2
        (q10.run (q16.run (q80.run (q83.run i))))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K)) :) ((fun i => DFunLike.coe Matrix.of fun i_1 j =>
        if i_1.val ≤ j.val + ⌈Nat.cast 20 * s * Nat.cast (q2 (q10.run (q16.run (q80.run (q83.run i)))))⌉₊ then translate (Nat.cast q44.val) (upDy (Nat.cast (q2 (q10.run (q16.run (q80.run
        (q83.run i))))) * (s * ParamV.L u ^ 2))) i_1 j else 0 : ((i : ShelfModel.Sample) → Matrix (Fin (upDy (Nat.cast (q2 (q10.run (q16.run (q80.run (q83.run i))))) * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast (q2 (q10.run (q16.run
        (q80.run (q83.run i))))) * (s * ParamV.L u ^ 2)))) ↥D.K :)) :) q105 q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) q19 _ q21 _ ((fun i => translate (Nat.cast q44.val) (upDy
        (Nat.cast (q2 (q10.run (q16.run (q80.run (q83.run i))))) * (s * ParamV.L u ^ 2))) - DFunLike.coe Matrix.of fun i_1 j => if i_1.val ≤ j.val + ⌈Nat.cast 20 * s * Nat.cast (q2 (q10.run (q16.run (q80.run (q83.run i)))))⌉₊ then translate
        (Nat.cast q44.val) (upDy (Nat.cast (q2 (q10.run (q16.run (q80.run (q83.run i))))) * (s * ParamV.L u ^ 2))) i_1 j else 0 : ((i : ShelfModel.Sample) → Matrix (Fin (upDy (Nat.cast (q2 (q10.run (q16.run (q80.run
        (q83.run i))))) * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast (q2 (q10.run (q16.run (q80.run (q83.run i))))) * (s * ParamV.L u ^ 2)))) (ActDataV.script D).K :)) :) q103 (Transfer.Prog.rep_read _ _ _ _ _ q30 _ q107) :);
        have q109 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q13 _ a _ (fun i => q11 (q16.run (q80.run (q83.run i)))) q108 (@Rep.reidx _ q13 _ a _ (@Rep.reidx _ q13 _ a _ (@Rep.reidx _ q13 _ a q11 q12 q16) q80) q83) :);
        have q110 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q13 _ b _ (fun i => q17 (q80.run (q83.run i))) q109 (@Rep.reidx _ q13 _ b _ (@Rep.reidx _ q13 _ b q17 q18 q80) q83) :); have q111 := (Transfer.Prog.models_push _ (fun ρ =>
        ↥D.K) (fixed ↥D.K) _ q78 _ (fun (x96 : ShelfModel.Sample) => @HSub.hSub (Matrix (Fin (upDy (Nat.cast (q2 (q10.run (q16.run (q80.run (q83.run x96))))) * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast (q2 (q10.run (q16.run (q80.run
        (q83.run x96))))) * (s * ParamV.L u ^ 2)))) (ActDataV.script D).K) (Matrix (Fin (upDy (Nat.cast (q2 (q10.run (q16.run (q80.run (q83.run x96))))) * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast (q2 (q10.run (q16.run (q80.run
        (q83.run x96))))) * (s * ParamV.L u ^ 2)))) (ActDataV.script D).K) (Matrix (Fin (upDy (Nat.cast (q2 (q10.run (q16.run (q80.run (q83.run x96))))) * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast (q2 (q10.run (q16.run (q80.run
        (q83.run x96))))) * (s * ParamV.L u ^ 2)))) (ActDataV.script D).K) _ (translate (Nat.cast q44.val) (upDy (Nat.cast (q2 (q10.run (q16.run (q80.run (q83.run x96))))) * (s * ParamV.L u ^ 2)))) (DFunLike.coe Matrix.of fun i j =>
        if i.val ≤ j.val + ⌈Nat.cast 20 * s * Nat.cast (q2 (q10.run (q16.run (q80.run (q83.run x96)))))⌉₊ then translate (Nat.cast q44.val) (upDy (Nat.cast (q2 (q10.run (q16.run (q80.run
        (q83.run x96))))) * (s * ParamV.L u ^ 2))) i j else 0) (q11 (q16.run (q80.run (q83.run x96)))) (q17 (q80.run (q83.run x96))) :) (@Transfer.Prog.models_empty q83.stage) (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q110) :);
        have q116 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Op.vn v q78) _ (fun (x101 : ShelfModel.Sample) => @norm (Cp q44) _ (@DFunLike.coe (FinEmb (↥D.K) q44) ↥D.K (fun x => Cp q44) _ v (@HSub.hSub (Matrix (Fin (upDy
        (Nat.cast (q2 (q10.run (q16.run (q80.run (q83.run x101))))) * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast (q2 (q10.run (q16.run (q80.run (q83.run x101))))) * (s * ParamV.L u ^ 2)))) (ActDataV.script D).K) (Matrix (Fin (upDy
        (Nat.cast (q2 (q10.run (q16.run (q80.run (q83.run x101))))) * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast (q2 (q10.run (q16.run (q80.run (q83.run x101))))) * (s * ParamV.L u ^ 2)))) (ActDataV.script D).K) (Matrix (Fin (upDy
        (Nat.cast (q2 (q10.run (q16.run (q80.run (q83.run x101))))) * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast (q2 (q10.run (q16.run (q80.run (q83.run x101))))) * (s * ParamV.L u ^ 2)))) (ActDataV.script D).K) _ (translate
        (Nat.cast q44.val) (upDy (Nat.cast (q2 (q10.run (q16.run (q80.run (q83.run x101))))) * (s * ParamV.L u ^ 2)))) (DFunLike.coe Matrix.of fun i j => if i.val ≤ j.val + ⌈Nat.cast 20 * s * Nat.cast (q2 (q10.run (q16.run (q80.run
        (q83.run x101)))))⌉₊ then translate (Nat.cast q44.val) (upDy (Nat.cast (q2 (q10.run (q16.run (q80.run (q83.run x101))))) * (s * ParamV.L u ^ 2))) i j else 0) (q11 (q16.run (q80.run (q83.run x101)))) (q17 (q80.run
        (q83.run x101))))) :) (@Transfer.Prog.models_empty q83.stage) (Transfer.Prog.rep_read _ _ _ _ _ q98 _ q111) :); have q124 := (fun (q117 : ShelfModel.Stage) => have q122 := (fun (q118 : ShelfModel.Sample → ℕ)
        (q119 : Rep q117 q82 q118) => have q120 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q82 _ q118 (@Transfer.Prog.models_empty q117) q119 :); have q121 := (Transfer.Prog.fits _ (fun ρ => ℝ) ((fun ρ =>
        (Nat.cast q44.val)⁻¹ ^ ρ.2 : ((_ : PUnit.{1}) × ℕ → ℝ)) :) _ (fixed ℝ) _ q120 (@Transfer.tr_std q117 Type ℝ) :); (Transfer.doneBase q117 _ q121 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q117 Type ℕ) q122 :) :);
        have q125 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q82 _ q84 (@Transfer.Prog.models_empty q83.stage) q85 :); have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q124) _ q125 :);
        have q127 := (Transfer.doneClose _ _ q124 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => (Nat.cast q44.val)⁻¹ ^ ρ.2)
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q82) (fixed ℝ) q127 :) _ ((fun i => (Nat.cast q44.val)⁻¹ ^ q84 i : (ShelfModel.Sample → ℝ)) :) q116 q126 :); have q129 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q128 :); (Transfer.tr_and _ _ _ _ q97 q129 :) :); have q131 := (Transfer.tr_ex _ _ (fun t => band q4 s ≤ t ∧ Op.vn v q78 ≤ Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ =>
        (Nat.cast q44.val)⁻¹ ^ ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty t) (fixed ℝ) (Transfer.doneClose (Transfer.charge ShelfModel.Stage.first (fixed ℕ) t) (Transfer.Prog.Fits ((_ : PUnit.{1}) × ℕ)
        (fun ρ => ℝ) (fun ρ => (Nat.cast q44.val)⁻¹ ^ ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty t) (fixed ℝ)) fun j => Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits
        ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => (Nat.cast q44.val)⁻¹ ^ ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty t) (fixed ℝ)) (fixed ℕ) t ℕ (Transfer.tr_std Type ℕ) fun y h => Transfer.doneBase j
        (Transfer.Prog.Fits ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => (Nat.cast q44.val)⁻¹ ^ ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty t) (fixed ℝ)) (Transfer.Prog.fits ((_ : PUnit.{1}) × ℕ) (fun ρ =>
        ℝ) (fun ρ => (Nat.cast q44.val)⁻¹ ^ ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty t) (fixed ℝ) (fun i => ⟨PUnit.unit, y i⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => ℕ)
        (fixed ℕ) Transfer.Prog.empty t (fun i => PUnit.unit) y Transfer.Prog.models_empty h) (Transfer.tr_std Type ℝ))) :) (fun (x76 : ShelfModel.Sample) => fun (t : ℕ) => @And (⌈Nat.cast 20 * s * Nat.cast (q2 (q10.run (q16.run
        (q80.run x76))))⌉₊ ≤ t) (@LE.le ℝ _ (@norm (Cp q44) _ (@DFunLike.coe (FinEmb (↥D.K) q44) ↥D.K (fun x => Cp q44) _ v (@HSub.hSub (Matrix (Fin (upDy (Nat.cast (q2 (q10.run (q16.run (q80.run x76)))) * (s * ParamV.L u ^ 2)))) (Fin (upDy
        (Nat.cast (q2 (q10.run (q16.run (q80.run x76)))) * (s * ParamV.L u ^ 2)))) (ActDataV.script D).K) (Matrix (Fin (upDy (Nat.cast (q2 (q10.run (q16.run (q80.run x76)))) * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast (q2 (q10.run
        (q16.run (q80.run x76)))) * (s * ParamV.L u ^ 2)))) (ActDataV.script D).K) (Matrix (Fin (upDy (Nat.cast (q2 (q10.run (q16.run (q80.run x76)))) * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast (q2 (q10.run (q16.run
        (q80.run x76)))) * (s * ParamV.L u ^ 2)))) (ActDataV.script D).K) _ (translate (Nat.cast q44.val) (upDy (Nat.cast (q2 (q10.run (q16.run (q80.run x76)))) * (s * ParamV.L u ^ 2)))) (DFunLike.coe Matrix.of fun i j =>
        if i.val ≤ j.val + ⌈Nat.cast 20 * s * Nat.cast (q2 (q10.run (q16.run (q80.run x76))))⌉₊ then translate (Nat.cast q44.val) (upDy (Nat.cast (q2 (q10.run (q16.run (q80.run x76)))) * (s * ParamV.L u ^ 2))) i j else 0) (q11 (q16.run
        (q80.run x76))) (q17 (q80.run x76))))) ((Nat.cast q44.val)⁻¹ ^ t)) :) (@Transfer.tr_std q80.stage Type ℕ) q130 :); have q133 := (fun (q132 : ShelfModel.Sample) => q0 _ _ _ (q81 q132) :); (Transfer.doneBase q80.stage _
        (Transfer.finish _ _ q131 q133) :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not _ _ q79) q135 :) :); (Transfer.discharge _ _ q13 _ _ q15 q137 :) :); (Transfer.discharge _ _ q13 _ _ q9 q138 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q139 :)
      exact Transfer.doneClose _ _ q141); clear a b h he; intro capture a b h)
  simp only [Matrix.sub_apply, Matrix.of_apply] at h ⊢
  split_ifs at h ⊢
  · exact (h (sub_self _)).elim
  · rw [sub_zero]
    exact ⟨_, by omega, translate_small v a b⟩

set_option maxHeartbeats 4000000 in
lemma shift_translate : TranslateV W v W.shift := by
  have ph : W.shift.Pure := mount_pure
  obtain ⟨hu,ha⟩ := W.shift_robust v
  refine ⟨⟨⟨_, rfl⟩,ph,W.shift_good.rat,hu⟩,ph.inverse,ha,_,?_,mount_pure,
    W.shift_narrow v,fun x y g h => ?_⟩
  · have ht := (W.shift_narrow v).integralAt (mul_nonneg
      (mul_nonneg (by norm_num) W.pos.le) u.P_pos.le)
    exact ⟨mount_pure.supp, by simpa using ha.1.integral.sub ht⟩
  · rw [mount_coeff h] at h
    generalize W.probe x = a, W.probe y = b at h ⊢
    (suffices q0 : ∀ (capture : ℕ) (a b : Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))), ¬DFunLike.coe (F := (Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))) → Fin (upDy
       (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))) → ↥D.K) ≃ Matrix (Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) (Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat
       (nat_lit 2))))) ↥D.K) (β := fun (x : Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))) → Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))) → ↥D.K) => Matrix (Fin (upDy
       (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) (Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ↥D.K) Matrix.of (fun (i j : Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat
       (nat_lit 2))))) => if i.val ≤ j.val + ⌈Nat.cast (nat_lit 20) * s * Nat.cast capture⌉₊ then translate (Nat.cast (D.arena.p.val (p := fun (p : ℕ) => Nat.Prime p))) (upDy (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat
       (nat_lit 2)))) i j else OfNat.ofNat (nat_lit 0)) a b = OfNat.ofNat (nat_lit 0) → a.val ≤ b.val + ⌈Nat.cast (nat_lit 20) * s * Nat.cast capture⌉₊ from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := D.n
        let q7 := ParamV.k u q4 s
        let q13 := ProbeV u q4 s
        have q19 := @HMatrix.entry._proof_1 q13 q13 ((ActDataV.script D).K) (narrowMat D s) a b
        have q37 := @ActDataV.nf u D
        have q38 := @ActDataV.gal u D
        have q39 := @IntermediateField.instSubfieldClass ℚ ℂ Rat.instField Complex.instField DivisionRing.toRatAlgebra
        have q40 := @SubringClass.toSubsemiringClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q39)
        have q41 := @SubsemiringClass.toAddSubmonoidClass _ _ _ _ q40
        have q42 := @AddSubmonoidClass.toZeroMemClass _ _ _ _ q41
        have q46 := fun (q26 : ShelfModel.Stage) => have q44 := (fun (q27 : ShelfModel.Sample → ℕ) (q28 : Rep q26 q4 q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q27
          (@Transfer.Prog.models_empty q26) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q27 (@Transfer.Prog.models_empty q26) q28 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4
          (s * ParamV.L u ^ 2 :)) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => upDy (Nat.cast (q27 i) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q26) q31 :);
          have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q13 _ (fun i => Fin (upDy (Nat.cast (q27 i) * (s * ParamV.L u ^ 2))) :)
          (@Transfer.Prog.models_empty q26) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q13 _ (fun i => Fin (upDy (Nat.cast (q27 i) * (s * ParamV.L u ^ 2))) :) q34 q33 :);
          have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q35 :); have q43 := (Transfer.Prog.fits _ ((fun ρ => Matrix (Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) (Fin (upDy
          (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K : ((_ : PUnit.{1}) × ℕ → Type)) :) ((fun ρ => DFunLike.coe Matrix.of fun i j => if i.val ≤ j.val + ⌈Nat.cast 20 * s * Nat.cast ρ.2⌉₊ then translate (Nat.cast D.arena.p.val) (upDy
          (Nat.cast ρ.2 * (s * ParamV.L u ^ 2))) i j else 0 : ((ρ : (_ : PUnit.{1}) × ℕ) → Matrix (Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K :)) :) _
          (HMatrix q13 q13 ↥D.K) _ q29 q36 :); (Transfer.doneBase q26 _ q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type ℕ) q44 :)
        let q60 := band q4 s
        let q63 : (Hy ℝ) := hnatCast q4
        let q64 := 20 * std s * q63
        have q65 := @instMulHy._proof_1 ℝ Real.instMul (20 * std s) q63
        have q86 := fun (q1 : ShelfModel.Stage) => have q84 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ q5 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2)) :)
          (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q83 := (fun (q10 : Reidx q1) (q11 : ((i : ShelfModel.Sample) → Fin (upDy (Nat.cast (q2
          (q10.run i)) * (s * ParamV.L u ^ 2))) :)) (q12 : Rep q10.stage a q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => upDy (Nat.cast (q2 (q10.run i)) * (s * ParamV.L u ^ 2)) :)
          (@Transfer.Prog.models_empty q10.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q10.stage)
          (@Rep.reidx q1 _ _ _ q2 q3 q10))) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :); have q82 := (fun (q16 : Reidx q10.stage) (q17 : ((i : ShelfModel.Sample) → Fin (upDy (Nat.cast (q2 (q10.run
          (q16.run i))) * (s * ParamV.L u ^ 2))) :)) (q18 : Rep q16.stage b q17) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q10.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage)
          (Rep.reidx (Rep.reidx q3 q10) q16) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => upDy
          (Nat.cast (q2 (q10.run (q16.run i))) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q16.stage) q21 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _
          (fun ρ => Type) (GermKit.U.standard Type) _ q13 _ (fun i => Fin (upDy (Nat.cast (q2 (q10.run (q16.run i))) * (s * ParamV.L u ^ 2))) :) (@Transfer.Prog.models_empty q16.stage) q23 :); have q25 := (Transfer.Prog.models_push _
          (fun ρ => Type) (GermKit.U.standard Type) _ q13 _ (fun i => Fin (upDy (Nat.cast (q2 (q10.run (q16.run i))) * (s * ParamV.L u ^ 2))) :) q24 q23 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ (fun i =>
          q2 (q10.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q10) q16) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q46) _ q47 :);
          have q49 := (@Transfer.Prog.models_push q16.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) (HMatrix q13 q13 (ActDataV.script D).K) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
          (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q13) q13) (narrowMat D s) ((fun i => ⟨⟨PUnit.unit, Fin (upDy (Nat.cast (q2 (q10.run
          (q16.run i))) * (s * ParamV.L u ^ 2)))⟩, Fin (upDy (Nat.cast (q2 (q10.run (q16.run i))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) ((fun i => DFunLike.coe Matrix.of fun i_1 j =>
          if i_1.val ≤ j.val + ⌈Nat.cast 20 * s * Nat.cast (q2 (q10.run (q16.run i)))⌉₊ then translate (Nat.cast D.arena.p.val) (upDy (Nat.cast (q2 (q10.run
          (q16.run i))) * (s * ParamV.L u ^ 2))) i_1 j else 0 : ((i : ShelfModel.Sample) → Matrix (Fin (upDy (Nat.cast (q2 (q10.run (q16.run i))) * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast (q2 (q10.run
          (q16.run i))) * (s * ParamV.L u ^ 2)))) ↥D.K :)) :) q25 q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q13 _ a _ (fun i => q11 (q16.run i)) q49 (@Rep.reidx _ q13 _ a q11 q12 q16) :);
          have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q13 _ b _ q17 q50 q18 :); have q52 := (@Transfer.tr_std q16.stage ((ActDataV.script D).K) 0 :); have q53 := (Transfer.tr_eq _ _ (HMatrix.entry (narrowMat D s) a b) _ _ _
          (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q51) q52 :); have q80 := (fun (q54 : Reidx q16.stage) (q55 : (∀ (i : ShelfModel.Sample), ¬DFunLike.coe (F := (Fin (upDy (Nat.cast (q2 (q10.run (q16.run
          (q54.run i)))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))) → Fin (upDy (Nat.cast (q2 (q10.run (q16.run (q54.run i)))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))) → ↥D.K) ≃ Matrix (Fin (upDy (Nat.cast (q2 (q10.run (q16.run
          (q54.run i)))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) (Fin (upDy (Nat.cast (q2 (q10.run (q16.run (q54.run i)))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ↥D.K) (β := fun (x : Fin (upDy (Nat.cast (q2 (q10.run
          (q16.run (q54.run i)))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))) → Fin (upDy (Nat.cast (q2 (q10.run (q16.run (q54.run i)))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))) → ↥D.K) => Matrix (Fin (upDy (Nat.cast (q2 (q10.run
          (q16.run (q54.run i)))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) (Fin (upDy (Nat.cast (q2 (q10.run (q16.run (q54.run i)))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ↥D.K) Matrix.of (fun (i_1 j : Fin (upDy (Nat.cast
          (q2 (q10.run (q16.run (q54.run i)))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) => if i_1.val ≤ j.val + ⌈Nat.cast (nat_lit 20) * s * Nat.cast (q2 (q10.run (q16.run (q54.run i))))⌉₊ then translate (Nat.cast (D.arena.p.val
          (p := fun (p : ℕ) => Nat.Prime p))) (upDy (Nat.cast (q2 (q10.run (q16.run (q54.run i)))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))) i_1 j else OfNat.ofNat (nat_lit 0)) (q11 (q16.run (q54.run i))) (q17
          (q54.run i)) = OfNat.ofNat (nat_lit 0) :)) => have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => upDy (Nat.cast (q2 (q10.run (q16.run (q54.run i)))) * (s * ParamV.L u ^ 2)) :)
          (@Transfer.Prog.models_empty q54.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q54.stage)
          (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q10) q16) q54))) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q7) _ a _ (fun i => q11 (q16.run (q54.run i))) q56 (@Rep.reidx _ q13 _ a _
          (@Rep.reidx _ q13 _ a q11 q12 q16) q54) :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q7 a) _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval a) _ (fun i => (q11 (q16.run
          (q54.run i))).val) (@Transfer.Prog.models_empty q54.stage) q58 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q7 b) _ (@Transfer.Prog.models_push _ _ _ _ _ b _ _ q56 (@Rep.reidx _ q13 _ b q17 q18 q54)) :);
          have q62 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval b) _ (fun i => (q17 (q54.run i)).val) (@Transfer.Prog.models_empty q54.stage) q61 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instMulHy._proof_1 ℝ Real.instMul 20 (std s)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q54.stage) (@Transfer.tr_std _ ℝ _))
          (@Transfer.tr_std _ ℝ s)) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (20 * std s) _ (fun i => Nat.cast 20 * s) (@Transfer.Prog.models_empty q54.stage) q66 :); have q68 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q10.run (q16.run (q54.run i)))) (@Transfer.Prog.models_empty q54.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q16) q54) :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q63 _ (fun i => Nat.cast (q2 (q10.run (q16.run (q54.run i))))) q67 q69 :);
          have q71 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q64 _ (fun i => Nat.cast 20 * s * Nat.cast (q2 (q10.run (q16.run (q54.run i))))) (@Transfer.Prog.models_empty q54.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q65 _ q70) :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (hnceil._proof_1 q64) _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q60 _ (fun i =>
          ⌈Nat.cast 20 * s * Nat.cast (q2 (q10.run (q16.run (q54.run i))))⌉₊) q62 q72 :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval b) q60) _ q73 :); have q75 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ (hval b + q60) _ (fun i => (q17 (q54.run i)).val + ⌈Nat.cast 20 * s * Nat.cast (q2 (q10.run (q16.run (q54.run i))))⌉₊) q59 q74 :); have q76 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q75 :); have q78 := (fun (q77 : ShelfModel.Sample) => q0 _ _ _ (q55 q77) :); (Transfer.doneBase q54.stage _ (Transfer.finish _ _ q76 q78) :) :); (Transfer.dischargeProof _ _ _ h _
          (Transfer.tr_not _ _ q53) q80 :) :); (Transfer.discharge _ _ q13 _ _ q15 q82 :) :); (Transfer.discharge _ _ q13 _ _ q9 q83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q84 :)
        exact Transfer.doneClose _ _ q86); clear a b h; intro capture a b h)
    exact of_not_not (fun e => h (by rw [Matrix.of_apply, if_neg e]))

end OAI.NumberTheory.ShaFiniteness.Jets.WorkshopV
