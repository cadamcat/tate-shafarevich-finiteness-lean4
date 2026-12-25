-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Band
public import OAI.NumberTheory.EllipticRank.XTR.Taylor

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

open _root_.OAI.NumberTheory.RankCircuits.Normal

def cdf (s x : ℝˢ) := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => curve (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fixed ℝ)
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty s) x) (fixed ℝ) (by
                          (set_option backward.isDefEq.respectTransparency false in
                           have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 s q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ s _ q2
                             (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 x q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q4 q6 q5 :);
                             have q8 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => curve ρ.1.2 ρ.2) _ (fixed ℝ) _ q7 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _
                             (@Transfer.tr_std q1 Type ℝ) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q11 :)
                           exact Transfer.doneClose _ _ q13))
theorem cdf_unit (s x) : 0 ≤ cdf s x ∧ cdf s x ≤ 1 := by
  (suffices q0 : ∀ (s x : ℝ), 0 ≤ curve s x ∧ curve s x ≤ 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q19 := fun (q7 : ShelfModel.Stage) => have q17 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q7 s q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ s _ q8 (@Transfer.Prog.models_empty q7) q9 :);
        have q15 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q7 x q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q10 q12 q11 :); have q14 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => curve ρ.1.2 ρ.2) _
        (fixed ℝ) _ q13 (@Transfer.tr_std q7 Type ℝ) :); (Transfer.doneBase q7 _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type ℝ) q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type ℝ) q17 :)
      have q35 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q33 := (fun (q2 : ShelfModel.Sample → ℝ)
        (q3 : Rep q1 s q2) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ s _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q31 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 x q4) =>
        have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q4 q20 q5 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q19) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ (cdf s x) _ (fun i => curve (q2 i) (q4 i)) q6 q22 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (cdf s x) _ (fun i =>
        curve (q2 i) (q4 i)) (@Transfer.Prog.models_empty q1) q22 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q25 (@Transfer.tr_std q1 ℝ 1) :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q26 :); have q29 := (fun (q28 : ShelfModel.Sample) => q0 (q2 q28) (q4 q28) :); have q30 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q24 q27) q29 :); (Transfer.doneBase q1 _ q30 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q33 :)
      exact Transfer.doneClose _ _ q35); clear s x; intro s x); exact curve_bounds ..

/-- Scalar Taylor with clipped square in second order.
Within cutoff, the cubic error fits the slack; outside, use
peeled second moment. -/
private theorem shifted {s t : ℝˢ} (hs : δ⁻¹ ≤ s)
    (small : accuracy.Mod (J*t^2)) (x y : ℝˢ) :
    |htail s (x+t*y)^2 - htail s x^2 - 2*t*y*howe s x -
        cdf s x * (t^2 * Deck.square y)| ≤
      t^2 * (δ⁻¹ + 8 * peel clip y ^2) := by
  have pos : 0 < s := by (set_option backward.isDefEq.respectTransparency false in
                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                          have q6 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 δ⁻¹ s) (Tropic.fork q4 1 (fun h => s) fun h => δ⁻¹) }) 1 s 7 rfl rfl
                          have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 δ⁻¹ s) (Tropic.fork q4 1 (fun h => s) fun h => δ⁻¹) }) 0 (Tropic.Op.sub q4 δ⁻¹ s) 7 rfl rfl
                          have q9 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 δ⁻¹ s)) (Tropic.Op.leSub q4 (δ⁻¹) s) hs
                          have q10 := Tropic.Lin.ofGood q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 δ⁻¹ s) (Tropic.fork q4 1 (fun h => s) fun h => δ⁻¹) }) true (δ⁻¹) true (Tropic.Op.sub q4 δ⁻¹ s) (Tropic.Pack.spot
                            (Nat.pow 7 0)) q8 q9
                          have q12 := Tropic.Lin.radd _ _ _ _ q8 _ _ q6 _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) (Tropic.Op.subRow q4 (δ⁻¹) s)
                          have q13 := Tropic.Lin.ofZero q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 δ⁻¹ s) (Tropic.fork q4 1 (fun h => s) fun h => δ⁻¹) }) true (δ⁻¹) (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) q12
                          have q15 := Tropic.Op.ltNot q4 (Tropic.Step.zero q4) (Q 503500000)
                          have q17 := fun (q14 : Tropic.Good q4 true true δ⁻¹) => @Iff.mp (0 < Q 503500000) (¬Tropic.Good q4 true true (Q 503500000)) q15 (@And.left _ _ (@Q_large _)) (@Iff.mp _ _ (@Tropic.Step.inv_good q4 _ _ rfl _ _) q14)
                          have q19 := fun (q1 : ¬0 < s) => have q5 := (fun (q2 : ¬Tropic.Good q4 true true s) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ s) q2) :); have q7 := (Tropic.Lin.ofGood q4
                            ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 δ⁻¹ s) (Tropic.fork q4 1 (fun h => s) fun h => δ⁻¹) }) true (δ⁻¹) true s (Tropic.Pack.spot (Nat.pow 7 1)) q6 (Classical.byContradiction q5) :);
                            have q11 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q10 :);
                            (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 δ⁻¹ s) (Tropic.fork q4 1 (fun h => s) fun h => δ⁻¹) }) true (δ⁻¹) true (Tropic.Pack.spot (Nat.pow 7 2))
                               (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q11) 0
                               (@Tropic.checked q4 _ _ 7 rfl rfl) q17 :)
                          exact Classical.byContradiction q19)
  have e :
      |htail s (x+t*y)^2 - htail s x^2 - 2*t*y*howe s x -
          cdf s x * (t^2*y^2)| ≤
        min 1 (2*|t*y|/s) * (t^2*y^2) := by
    rw [←mul_pow,mul_assoc 2]; (suffices q0 : ∀ {x8 : ℝ}, (0 < x8) → ∀ (x10 : ℝ), ∀ {x11 : ℝ}, ∀ (x12 : ℝ), @LE.le ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (@HSub.hSub ℝ ℝ ℝ _ (@HSub.hSub ℝ ℝ ℝ _ (tail x8
                                  (x10 + x11 * x12) ^ 2 - tail x8 x10 ^ 2) (@HMul.hMul ℝ ℝ ℝ _ (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ Real.commRing.toMonoidWithZero.toMulOneClass.toMul) (Nat.cast (nat_lit 2)) (@HMul.hMul ℝ ℝ ℝ
                                  (@instHMul ℝ Real.commRing.toMonoidWithZero.toMulOneClass.toMul) x11 x12)) (owe x8 x10))) (@HMul.hMul ℝ ℝ ℝ _ (curve x8 x10) (@HPow.hPow ℝ ℕ ℝ (@instHPow ℝ ℕ (@NPow.toPow ℝ Real.instCommMonoid.toNPow))
                                  (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ Real.instCommMonoid.toMulOneClass.toMul) x11 x12) 2)))) (@HMul.hMul ℝ ℝ ℝ _ (@min ℝ _ 1 (@HDiv.hDiv ℝ ℝ ℝ _ (@HMul.hMul ℝ ℝ ℝ _ (Nat.cast (nat_lit 2))
                                  (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (x11 * x12))) x8)) (@HPow.hPow ℝ ℕ ℝ (@instHPow ℝ ℕ (@NPow.toPow ℝ Real.instCommMonoid.toNPow)) (@HMul.hMul ℝ ℝ ℝ
                                  (@instHMul ℝ Real.instCommMonoid.toMulOneClass.toMul) x11 x12) 2)) from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   let q4 := fixed ℝ
                                   let q20 := t * y
                                   let q21 := htail s (x + q20)
                                   let q22 := q21 ^ 2
                                   let q23 := htail s x ^ 2
                                   let q24 := q22 - q23
                                   have q25 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                   let q26 := 2 * (t * y)
                                   let q27 := q26 * howe s x
                                   let q28 := q24 - q27
                                   let q29 := (t * y) ^ 2
                                   let q30 := cdf s x * q29
                                   let q31 := q28 - q30
                                   have q36 := fun (q17 : ShelfModel.Stage) => have q34 := (fun (q18 : ShelfModel.Sample → ℝ) (q19 : Rep q17 q31 q18) => have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q31 _ q18
                                     (@Transfer.Prog.models_empty q17) q19 :); have q33 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q4 _ q32 (@Transfer.tr_std q17 Type ℝ) :); (Transfer.doneBase q17 _ q33 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type ℝ) q34 :)
                                   have q37 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 q21
                                   have q49 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 (htail s x)
                                   have q56 := @instMulHy._proof_1 ℝ Real.instMul q26 (howe s x)
                                   have q57 := @instMulHy._proof_1 ℝ Real.commRing.toMonoidWithZero.toMulOneClass.toMul 2 (t * y)
                                   have q59 := @instMulHy._proof_1 ℝ Real.commRing.toMonoidWithZero.toMulOneClass.toMul t y
                                   have q79 := fun (q67 : ShelfModel.Stage) => have q77 := (fun (q68 : ShelfModel.Sample → ℝ) (q69 : Rep q67 s q68) => have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ s _ q68
                                     (@Transfer.Prog.models_empty q67) q69 :); have q75 := (fun (q70 : ShelfModel.Sample → ℝ) (q71 : Rep q67 x q70) => have q73 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ x _ q70 q72 q71 :);
                                     have q74 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => curve ρ.1.2 ρ.2) _ q4 _ q73 (@Transfer.tr_std q67 Type ℝ) :); (Transfer.doneBase q67 _ q74 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                     (@Transfer.tr_std q67 Type ℝ) q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q67 Type ℝ) q77 :)
                                   have q82 := @instNPowHy._proof_1 ℝ Real.instCommMonoid.toNPow 2 (t * y)
                                   have q83 := @instMulHy._proof_1 ℝ Real.instCommMonoid.toMulOneClass.toMul t y
                                   let q93 := 2 * |q20|
                                   let q94 := q93 / s
                                   let q95 := min 1 q94
                                   have q97 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q93 s
                                   have q98 := @internal_abs ℝ Real.linearOrder Real.instAddGroup q20
                                   have q106 := fun (q99 : ShelfModel.Stage) => have q104 := (fun (q100 : ShelfModel.Sample → ℝ) (q101 : Rep q99 q20 q100) => have q102 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q20 _ q100
                                     (@Transfer.Prog.models_empty q99) q101 :); have q103 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q4 _ q102 (@Transfer.tr_std q99 Type ℝ) :); (Transfer.doneBase q99 _ q103 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q99 Type ℝ) q104 :)
                                   have q132 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q130 := (fun
                                     (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 s q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ s _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q6 :);
                                     have q129 : (∀ (q8 : Reidx q1), (∀ (i : ShelfModel.Sample), 0 < q2 (q8.run i)) → Transfer.Need q8.stage (Transfer.charge (Transfer.charge (Transfer.charge ShelfModel.Stage.first (std ℝ) y) (std ℝ) t)
                                       (std ℝ) x) (Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) q4 (Transfer.Prog.push Unit (fun ρ =>
                                       ℝ) q4 Transfer.Prog.empty |q31|) (q95 * q29)))) := (fun (q8 : Reidx q1) (q9 : ∀ (i : ShelfModel.Sample), 0 < q2 (q8.run i)) => let q10 := (q8.stage :); have q38 := (Transfer.Prog.models_push _
                                     (fun ρ => ℝ) q4 _ s _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q10) (Rep.reidx q3 q8) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 2 _ (fun i => Nat.cast 2)
                                     (@Transfer.Prog.models_empty q10) (@Transfer.tr_std q10 ℝ (Nat.cast 2)) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q10)
                                     (@Transfer.tr_std q10 ℝ 1) :); have q127 := (fun (q11 : ShelfModel.Sample → ℝ) (q12 : Rep q10 x q11) => have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ x _ q11
                                     (@Transfer.Prog.models_empty q10) q12 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ x _ q11 q38 q12 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (htail._proof_1 s x) _ q50 :);
                                     have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (htail s x) _ (fun i => tail (q2 (q8.run i)) (q11 i)) (@Transfer.Prog.models_empty q10) q51 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _
                                     (howe._proof_1 s x) _ q50 :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q79) _ q50 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (cdf s x) _ (fun i => curve
                                     (q2 (q8.run i)) (q11 i)) (@Transfer.Prog.models_empty q10) q80 :); have q125 := (fun (q13 : ShelfModel.Sample → ℝ) (q14 : Rep q10 t q13) => have q40 := (Transfer.Prog.models_push _ (fun ρ =>
                                     ℝ) q4 _ t _ q13 (@Transfer.Prog.models_empty q10) q14 :); have q123 := (fun (q15 : ShelfModel.Sample → ℝ) (q16 : Rep q10 y q15) => have q41 := (Transfer.Prog.models_push _ (fun ρ =>
                                     ℝ) q4 _ y _ q15 q40 q16 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul t y) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q20 _ (fun i =>
                                     q13 i * q15 i) q39 q42 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd x q20) _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (x + q20) _
                                     (fun i => q11 i + q13 i * q15 i) q38 q44 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (htail._proof_1 s (x + q20)) _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q21 _
                                     (fun i => tail (q2 (q8.run i)) (q11 i + q13 i * q15 i)) (@Transfer.Prog.models_empty q10) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q22 _ (fun i => tail (q2 (q8.run i))
                                     (q11 i + q13 i * q15 i) ^ 2 :) (@Transfer.Prog.models_empty q10) (Transfer.Prog.rep_read _ _ _ _ _ q37 _ q47) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q23 _ (fun i => tail (q2
                                     (q8.run i)) (q11 i) ^ 2 :) q48 (Transfer.Prog.rep_read _ _ _ _ _ q49 _ q52) :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub q22 q23) _ q53 :);
                                     have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q24 _ (fun i => tail (q2 (q8.run i)) (q11 i + q13 i * q15 i) ^ 2 - tail (q2 (q8.run i)) (q11 i) ^ 2 :) (@Transfer.Prog.models_empty q10) q54 :);
                                     have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (t * y) _ (fun i => q13 i * q15 i) q58 (Transfer.Prog.rep_read _ _ _ _ _ q59 _ q41) :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
                                     ℝ) q4 _ q26 _ (fun i => Nat.cast 2 * (q13 i * q15 i)) (@Transfer.Prog.models_empty q10) (Transfer.Prog.rep_read _ _ _ _ _ q57 _ q60) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _
                                     (howe s x) _ (fun i => owe (q2 (q8.run i)) (q11 i)) q61 q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q27 _ (fun i => Nat.cast 2 * (q13 i * q15 i) * owe (q2 (q8.run i)) (q11 i)) q55
                                     (Transfer.Prog.rep_read _ _ _ _ _ q56 _ q63) :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub q24 q27) _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ =>
                                     ℝ) q4 _ q28 _ (fun i => tail (q2 (q8.run i)) (q11 i + q13 i * q15 i) ^ 2 - tail (q2 (q8.run i)) (q11 i) ^ 2 - Nat.cast 2 * (q13 i * q15 i) * owe (q2 (q8.run i)) (q11 i) :)
                                     (@Transfer.Prog.models_empty q10) q65 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (t * y) _ (fun i => q13 i * q15 i) (@Transfer.Prog.models_empty q10)
                                     (Transfer.Prog.rep_read _ _ _ _ _ q83 _ q41) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q29 _ (fun i => (q13 i * q15 i) ^ 2 :) q81 (Transfer.Prog.rep_read _ _ _ _ _ q82 _ q84) :);
                                     have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul (cdf s x) q29) _ q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q30 _ (fun i => curve (q2 (q8.run i))
                                     (q11 i) * (q13 i * q15 i) ^ 2 :) q66 q86 :); have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub q28 q30) _ q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ =>
                                     ℝ) q4 _ q31 _ (fun i => tail (q2 (q8.run i)) (q11 i + q13 i * q15 i) ^ 2 - tail (q2 (q8.run i)) (q11 i) ^ 2 - Nat.cast 2 * (q13 i * q15 i) * owe (q2 (q8.run i)) (q11 i) - curve (q2 (q8.run i))
                                     (q11 i) * (q13 i * q15 i) ^ 2 :) (@Transfer.Prog.models_empty q10) q88 :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q36) _ q89 :); have q91 := (Transfer.rep_rewrite _ _ _
                                     (@internal_abs ℝ _ _ _) _ _ q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (|q31|) _ (fun i => |tail (q2 (q8.run i)) (q11 i + q13 i * q15 i) ^ 2 - tail (q2 (q8.run i))
                                     (q11 i) ^ 2 - Nat.cast 2 * (q13 i * q15 i) * owe (q2 (q8.run i)) (q11 i) - curve (q2 (q8.run i)) (q11 i) * (q13 i * q15 i) ^ 2| :) (@Transfer.Prog.models_empty q10) q91 :);
                                     have q107 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q20 _ (fun i => q13 i * q15 i) (@Transfer.Prog.models_empty q10) q42 :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _
                                     (Transfer.doneClose _ _ q106) _ q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (|q20|) _ (fun i => |q13 i * q15 i|) q58 (Transfer.rep_rewrite _ _ _ q98 _ _ q108) :);
                                     have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 2 (|q20|)) _ q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q93 _ (fun i =>
                                     Nat.cast 2 * |q13 i * q15 i|) (@Transfer.Prog.models_empty q10) q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ s _ (fun i => q2 (q8.run i)) q111 (Rep.reidx q3 q8) :);
                                     have q113 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q94 _ (fun i => Nat.cast 2 * |q13 i * q15 i| / q2 (q8.run i)) q96 (Transfer.Prog.rep_read _ _ _ _ _ q97 _ q112) :);
                                     have q114 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℝ Real.instMin 1 q94) _ q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q95 _ (fun i => min 1
                                     (Nat.cast 2 * |q13 i * q15 i| / q2 (q8.run i))) (@Transfer.Prog.models_empty q10) q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q29 _ (fun i => (q13 i * q15 i) ^ 2 :) q115
                                     (Transfer.Prog.rep_read _ _ _ _ _ q82 _ q84) :); have q117 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q95 q29) _ q116 :); have q118 := (Transfer.Prog.models_push _ (fun ρ =>
                                     ℝ) q4 _ (q95 * q29) _ (fun i => min 1 (Nat.cast 2 * |q13 i * q15 i| / q2 (q8.run i)) * (q13 i * q15 i) ^ 2 :) q92 q117 :); have q119 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q118 :);
                                     have q121 := (fun (q120 : ShelfModel.Sample) => @q0 _ (q9 q120) (q11 q120) (q13 q120) (q15 q120) :); (Transfer.doneBase q10 _ (Transfer.finish _ _ q119 q121) :) :); (Transfer.dischargeFixed _ _ _ _ _
                                     (@Transfer.tr_std q10 Type ℝ) q123 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 Type ℝ) q125 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 Type ℝ) q127 :) :);
                                     (Transfer.dischargeProof _ _ _ pos _ q7 q129 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q130 :)
                                   exact Transfer.doneClose _ _ q132); clear s t hs small x y pos; intro s pos x t y); simpa using taylor pos x (t*y)
  by_cases k : |y| ≤ clip
  · unfold Deck.square; rw [min_eq_left k,sq_abs]
    apply e.trans
    rw [mul_left_comm]
    gcongr
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := fixed ℝ
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q4 := t * y
     let q5 := 2 * |q4|
     let q6 := q5 / s
     let q7 := min 1 q6
     let q8 := y ^ 2
     let q9 := q7 * q8
     let q10 := δ⁻¹
     have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
     let q12 := peel clip y ^ 2
     let q13 := 8 * q12
     let q14 := q10 + q13
     have q15 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q16 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q15 }
     let q17 := Tropic.Step.zero q16
     let q18 := Q 503500000
     let q21 := Q 503000000
     have q23 := fun (q20 : Tropic.Good q16 false false q21) => @Iff.mp (0 < q21) (¬Tropic.Good q16 true true q21) (Tropic.Op.ltNot q16 q17 q21) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q16 q21 true q20)
     let q24 := Tropic.Step.one q16
     have q25 := Tropic.Step.cmp_link q16 (Scale.v accuracy) q21 q24 (@And.right _ _ (@QS_cmp _)) q23
     let q26 := Tropic.Step.two q16
     let q27 := Q 504000000
     let q28 := Tropic.Mag.join q16 (Tropic.Mag.join q16 (Tropic.Mag.join q16 q26 q21) q18) q27
     have q29 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q16 q28)
     have q30 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q29)
     let q31 := Tropic.Step.cost q16 (Scale.v accuracy)
     let q32 := Q 505000000
     let q33 := t ^ 2
     let q34 := hnatCast J * q33
     let q35 := Tropic.Op.mul q16 s q7
     let q36 := Tropic.Op.mul q16 q33 q32
     have q37 := Tropic.spot_intro q16 ({ base := 99, env := Tropic.fork q16 10 (Tropic.fork q16 4 (Tropic.fork q16 1 (Tropic.fork q16 0 (fun h => q31) fun h => q24) (Tropic.fork q16 2 (fun h => Scale.v accuracy) (Tropic.fork q16 3
                                            (fun h => q21) fun h => Tropic.Step.cost q16 q21))) (Tropic.fork q16 7 (Tropic.fork q16 5 (fun h => q18) (Tropic.fork q16 6 (fun h => Tropic.Step.cost q16 q18) fun h => q27)) (Tropic.fork q16 8
                                            (fun h => Tropic.Step.cost q16 q27) (Tropic.fork q16 9 (fun h => q32) fun h => t)))) (Tropic.fork q16 15 (Tropic.fork q16 12 (Tropic.fork q16 11 (fun h => y) fun h => q4) (Tropic.fork q16 13
       (fun h => q8) (Tropic.fork q16 14 (fun h => q7) fun h => q9))) (Tropic.fork q16 18 (Tropic.fork q16 16 (fun h => q10) (Tropic.fork q16 17 (fun h => q33) fun h => q34)) (Tropic.fork q16 19 (fun h => s) (Tropic.fork q16 20 (fun h =>
       q35) fun h => q36)))) }) 4 (Tropic.Step.cost q16 q21) 99 rfl rfl
     have q38 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q37 q30) _ (@Tropic.Mag.weak q16 _ q28 q26 q21 _ (@Tropic.spot_intro q16 _ 3 q21 99 rfl rfl) _ _ q37 (@Tropic.Step.cost_lb q16 q21) q23
       (@Tropic.Mag.leftMark q16 q28 q26 q21 (Tropic.Mag.leftMark _ _ _ _ q29)))
     have q39 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q16 _ _ _ (@Tropic.Mag.ofOne q16 _ _ (@Tropic.spot_intro q16 _ 1 q24 99 rfl rfl))) _ q38
     have q40 := Tropic.spot_intro q16 ({ base := 99, env := Tropic.fork q16 10 (Tropic.fork q16 4 (Tropic.fork q16 1 (Tropic.fork q16 0 (fun h => q31) fun h => q24) (Tropic.fork q16 2 (fun h => Scale.v accuracy) (Tropic.fork q16 3
                                            (fun h => q21) fun h => Tropic.Step.cost q16 q21))) (Tropic.fork q16 7 (Tropic.fork q16 5 (fun h => q18) (Tropic.fork q16 6 (fun h => Tropic.Step.cost q16 q18) fun h => q27)) (Tropic.fork q16 8
                                            (fun h => Tropic.Step.cost q16 q27) (Tropic.fork q16 9 (fun h => q32) fun h => t)))) (Tropic.fork q16 15 (Tropic.fork q16 12 (Tropic.fork q16 11 (fun h => y) fun h => q4) (Tropic.fork q16 13
       (fun h => q8) (Tropic.fork q16 14 (fun h => q7) fun h => q9))) (Tropic.fork q16 18 (Tropic.fork q16 16 (fun h => q10) (Tropic.fork q16 17 (fun h => q33) fun h => q34)) (Tropic.fork q16 19 (fun h => s) (Tropic.fork q16 20 (fun h =>
       q35) fun h => q36)))) }) 1 q24 99 rfl rfl
     have q41 := Tropic.spot_intro q16 ({ base := 99, env := Tropic.fork q16 10 (Tropic.fork q16 4 (Tropic.fork q16 1 (Tropic.fork q16 0 (fun h => q31) fun h => q24) (Tropic.fork q16 2 (fun h => Scale.v accuracy) (Tropic.fork q16 3
                                            (fun h => q21) fun h => Tropic.Step.cost q16 q21))) (Tropic.fork q16 7 (Tropic.fork q16 5 (fun h => q18) (Tropic.fork q16 6 (fun h => Tropic.Step.cost q16 q18) fun h => q27)) (Tropic.fork q16 8
                                            (fun h => Tropic.Step.cost q16 q27) (Tropic.fork q16 9 (fun h => q32) fun h => t)))) (Tropic.fork q16 15 (Tropic.fork q16 12 (Tropic.fork q16 11 (fun h => y) fun h => q4) (Tropic.fork q16 13
       (fun h => q8) (Tropic.fork q16 14 (fun h => q7) fun h => q9))) (Tropic.fork q16 18 (Tropic.fork q16 16 (fun h => q10) (Tropic.fork q16 17 (fun h => q33) fun h => q34)) (Tropic.fork q16 19 (fun h => s) (Tropic.fork q16 20 (fun h =>
       q35) fun h => q36)))) }) 3 q21 99 rfl rfl
     have q42 := @Iff.mp _ (¬Tropic.Cmp q16 q26 q21 q24) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q43 := Tropic.checked q16 ({ base := 99, env := Tropic.fork q16 10 (Tropic.fork q16 4 (Tropic.fork q16 1 (Tropic.fork q16 0 (fun h => q31) fun h => q24) (Tropic.fork q16 2 (fun h => Scale.v accuracy) (Tropic.fork q16 3 (fun h =>
                                         q21) fun h => Tropic.Step.cost q16 q21))) (Tropic.fork q16 7 (Tropic.fork q16 5 (fun h => q18) (Tropic.fork q16 6 (fun h => Tropic.Step.cost q16 q18) fun h => q27)) (Tropic.fork q16 8 (fun h =>
                                         Tropic.Step.cost q16 q27) (Tropic.fork q16 9 (fun h => q32) fun h => t)))) (Tropic.fork q16 15 (Tropic.fork q16 12 (Tropic.fork q16 11 (fun h => y) fun h => q4) (Tropic.fork q16 13 (fun h => q8)
       (Tropic.fork q16 14 (fun h => q7) fun h => q9))) (Tropic.fork q16 18 (Tropic.fork q16 16 (fun h => q10) (Tropic.fork q16 17 (fun h => q33) fun h => q34)) (Tropic.fork q16 19 (fun h => s) (Tropic.fork q16 20 (fun h => q35) fun h =>
       q36)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 1)) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 99 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 3))))))) 99 rfl rfl
     have q44 := Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ q41 q42 q25 _ q39 q43
     have q45 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 503500000 rfl
     have q46 := @Iff.mp _ (¬Tropic.Cmp q16 q21 q18 q24) (@Iff.refl _) (Q_gap q45)
     have q47 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q29)
     have q48 := Tropic.spot_intro q16 ({ base := 99, env := Tropic.fork q16 10 (Tropic.fork q16 4 (Tropic.fork q16 1 (Tropic.fork q16 0 (fun h => q31) fun h => q24) (Tropic.fork q16 2 (fun h => Scale.v accuracy) (Tropic.fork q16 3
                                            (fun h => q21) fun h => Tropic.Step.cost q16 q21))) (Tropic.fork q16 7 (Tropic.fork q16 5 (fun h => q18) (Tropic.fork q16 6 (fun h => Tropic.Step.cost q16 q18) fun h => q27)) (Tropic.fork q16 8
                                            (fun h => Tropic.Step.cost q16 q27) (Tropic.fork q16 9 (fun h => q32) fun h => t)))) (Tropic.fork q16 15 (Tropic.fork q16 12 (Tropic.fork q16 11 (fun h => y) fun h => q4) (Tropic.fork q16 13
       (fun h => q8) (Tropic.fork q16 14 (fun h => q7) fun h => q9))) (Tropic.fork q16 18 (Tropic.fork q16 16 (fun h => q10) (Tropic.fork q16 17 (fun h => q33) fun h => q34)) (Tropic.fork q16 19 (fun h => s) (Tropic.fork q16 20 (fun h =>
       q35) fun h => q36)))) }) 5 q18 99 rfl rfl
     have q49 := Tropic.spot_intro q16 ({ base := 99, env := Tropic.fork q16 10 (Tropic.fork q16 4 (Tropic.fork q16 1 (Tropic.fork q16 0 (fun h => q31) fun h => q24) (Tropic.fork q16 2 (fun h => Scale.v accuracy) (Tropic.fork q16 3
                                            (fun h => q21) fun h => Tropic.Step.cost q16 q21))) (Tropic.fork q16 7 (Tropic.fork q16 5 (fun h => q18) (Tropic.fork q16 6 (fun h => Tropic.Step.cost q16 q18) fun h => q27)) (Tropic.fork q16 8
                                            (fun h => Tropic.Step.cost q16 q27) (Tropic.fork q16 9 (fun h => q32) fun h => t)))) (Tropic.fork q16 15 (Tropic.fork q16 12 (Tropic.fork q16 11 (fun h => y) fun h => q4) (Tropic.fork q16 13
       (fun h => q8) (Tropic.fork q16 14 (fun h => q7) fun h => q9))) (Tropic.fork q16 18 (Tropic.fork q16 16 (fun h => q10) (Tropic.fork q16 17 (fun h => q33) fun h => q34)) (Tropic.fork q16 19 (fun h => s) (Tropic.fork q16 20 (fun h =>
       q35) fun h => q36)))) }) 6 (Tropic.Step.cost q16 q18) 99 rfl rfl
     have q50 := Tropic.Mag.weak _ _ _ q26 _ _ q48 _ _ q49 (Tropic.Step.cost_lb q16 q18) (Tropic.Step.cmp_z _ _ _ _ q46) q47
     have q51 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q16 _ q28 q18 _ (@Tropic.spot_intro q16 _ 6 _ 99 rfl rfl) (@Tropic.Mag.rightMark q16 q28 _ q18 q29)) _ q50
     have q52 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q16 _ q28 _ (@Tropic.Mag.ofOne q16 _ _ q40)) _ q51
     have q53 := Tropic.checked q16 ({ base := 99, env := Tropic.fork q16 10 (Tropic.fork q16 4 (Tropic.fork q16 1 (Tropic.fork q16 0 (fun h => q31) fun h => q24) (Tropic.fork q16 2 (fun h => Scale.v accuracy) (Tropic.fork q16 3 (fun h =>
                                         q21) fun h => Tropic.Step.cost q16 q21))) (Tropic.fork q16 7 (Tropic.fork q16 5 (fun h => q18) (Tropic.fork q16 6 (fun h => Tropic.Step.cost q16 q18) fun h => q27)) (Tropic.fork q16 8 (fun h =>
                                         Tropic.Step.cost q16 q27) (Tropic.fork q16 9 (fun h => q32) fun h => t)))) (Tropic.fork q16 15 (Tropic.fork q16 12 (Tropic.fork q16 11 (fun h => y) fun h => q4) (Tropic.fork q16 13 (fun h => q8)
       (Tropic.fork q16 14 (fun h => q7) fun h => q9))) (Tropic.fork q16 18 (Tropic.fork q16 16 (fun h => q10) (Tropic.fork q16 17 (fun h => q33) fun h => q34)) (Tropic.fork q16 19 (fun h => s) (Tropic.fork q16 20 (fun h => q35) fun h =>
       q36)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 1)) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 99 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 5))))))) 99 rfl rfl
     have q54 := Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ q48 q46 q25 _ q52 q53
     have q55 := @Nat.le_of_ble_eq_true (Nat.succ 503500000) 504000000 rfl
     have q56 := @Iff.mp _ (¬Tropic.Cmp q16 q18 q27 q24) (@Iff.refl _) (Q_gap q55)
     have q57 := Tropic.spot_intro q16 ({ base := 99, env := Tropic.fork q16 10 (Tropic.fork q16 4 (Tropic.fork q16 1 (Tropic.fork q16 0 (fun h => q31) fun h => q24) (Tropic.fork q16 2 (fun h => Scale.v accuracy) (Tropic.fork q16 3
                                            (fun h => q21) fun h => Tropic.Step.cost q16 q21))) (Tropic.fork q16 7 (Tropic.fork q16 5 (fun h => q18) (Tropic.fork q16 6 (fun h => Tropic.Step.cost q16 q18) fun h => q27)) (Tropic.fork q16 8
                                            (fun h => Tropic.Step.cost q16 q27) (Tropic.fork q16 9 (fun h => q32) fun h => t)))) (Tropic.fork q16 15 (Tropic.fork q16 12 (Tropic.fork q16 11 (fun h => y) fun h => q4) (Tropic.fork q16 13
       (fun h => q8) (Tropic.fork q16 14 (fun h => q7) fun h => q9))) (Tropic.fork q16 18 (Tropic.fork q16 16 (fun h => q10) (Tropic.fork q16 17 (fun h => q33) fun h => q34)) (Tropic.fork q16 19 (fun h => s) (Tropic.fork q16 20 (fun h =>
       q35) fun h => q36)))) }) 7 q27 99 rfl rfl
     have q58 := Tropic.spot_intro q16 ({ base := 99, env := Tropic.fork q16 10 (Tropic.fork q16 4 (Tropic.fork q16 1 (Tropic.fork q16 0 (fun h => q31) fun h => q24) (Tropic.fork q16 2 (fun h => Scale.v accuracy) (Tropic.fork q16 3
                                            (fun h => q21) fun h => Tropic.Step.cost q16 q21))) (Tropic.fork q16 7 (Tropic.fork q16 5 (fun h => q18) (Tropic.fork q16 6 (fun h => Tropic.Step.cost q16 q18) fun h => q27)) (Tropic.fork q16 8
                                            (fun h => Tropic.Step.cost q16 q27) (Tropic.fork q16 9 (fun h => q32) fun h => t)))) (Tropic.fork q16 15 (Tropic.fork q16 12 (Tropic.fork q16 11 (fun h => y) fun h => q4) (Tropic.fork q16 13
       (fun h => q8) (Tropic.fork q16 14 (fun h => q7) fun h => q9))) (Tropic.fork q16 18 (Tropic.fork q16 16 (fun h => q10) (Tropic.fork q16 17 (fun h => q33) fun h => q34)) (Tropic.fork q16 19 (fun h => s) (Tropic.fork q16 20 (fun h =>
       q35) fun h => q36)))) }) 8 (Tropic.Step.cost q16 q27) 99 rfl rfl
     have q59 := Tropic.Mag.weak _ _ _ q26 _ _ q57 _ _ q58 (Tropic.Step.cost_lb q16 q27) (Tropic.Step.cmp_z _ _ _ _ q56) q47
     have q60 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q16 _ q28 q27 _ (@Tropic.spot_intro q16 _ 8 _ 99 rfl rfl) (@Tropic.Mag.rightMark q16 q28 _ q27 (Tropic.Mag.rootMark q16 q28))) _ q59
     have q61 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q16 _ q28 _ (@Tropic.Mag.ofOne q16 _ _ q40)) _ q60
     have q62 := Tropic.checked q16 ({ base := 99, env := Tropic.fork q16 10 (Tropic.fork q16 4 (Tropic.fork q16 1 (Tropic.fork q16 0 (fun h => q31) fun h => q24) (Tropic.fork q16 2 (fun h => Scale.v accuracy) (Tropic.fork q16 3 (fun h =>
                                         q21) fun h => Tropic.Step.cost q16 q21))) (Tropic.fork q16 7 (Tropic.fork q16 5 (fun h => q18) (Tropic.fork q16 6 (fun h => Tropic.Step.cost q16 q18) fun h => q27)) (Tropic.fork q16 8 (fun h =>
                                         Tropic.Step.cost q16 q27) (Tropic.fork q16 9 (fun h => q32) fun h => t)))) (Tropic.fork q16 15 (Tropic.fork q16 12 (Tropic.fork q16 11 (fun h => y) fun h => q4) (Tropic.fork q16 13 (fun h => q8)
       (Tropic.fork q16 14 (fun h => q7) fun h => q9))) (Tropic.fork q16 18 (Tropic.fork q16 16 (fun h => q10) (Tropic.fork q16 17 (fun h => q33) fun h => q34)) (Tropic.fork q16 19 (fun h => s) (Tropic.fork q16 20 (fun h => q35) fun h =>
       q36)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 1)) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 99 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 7))))))) 99 rfl rfl
     have q63 := Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ q57 q56 q25 _ q61 q62
     have q64 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q44 q54) q63
     have q68 := fun (q66 : Tropic.Good q16 false false q10) => Tropic.Step.cmp_z _ _ _ _ q46 (@Iff.mp _ _ (@Tropic.Step.inv_good q16 q18 q10 rfl _ _) q66)
     let q72 := Tropic.Op.sub q16 q9 q14
     have q73 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))
     have q74 := @Cash.Proof.preB _ (Tropic.X.NF.setup q16) y _ _ _ 1 1 q73
     have q75 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q74 rfl
     have q76 := Tropic.X.NF.mul _ y y q8 _ _ _ (Tropic.Op.powTwo q16 y) (Tropic.X.NF.atom q16 y) (Tropic.X.NF.atom q16 y) q75
     let q77 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))
     let q78 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q77
     let q79 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) y (nat_lit 2) q77)
     have q80 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q77
     have q81 := @Cash.Proof.preR _ (Tropic.X.NF.setup q16) y _ _ _ 2 q80
     have q82 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q81 rfl
     have q83 := Tropic.X.NF.mul q16 q7 q8 q9 q78 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) y (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2)
       (Tropic.X.NF.setup q16)))) q79 (@Eq.refl (NSA.Obj.El q2) q9) (Tropic.X.NF.atom q16 q7) q76 q82
     have q84 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) y (nat_lit 2) q77) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q88 := fun (q86 : ¬Tropic.Good q16 true false q10) => @Iff.mp (0 < q18) (¬Tropic.Good q16 true true q18) (Tropic.Op.ltNot q16 q17 q18) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _ (Tropic.Step.inv_good q16 q18 q10 rfl true true)
       (@Tropic.Step.sign_cover q16 q10 q86))
     let q89 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q10 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))
     let q90 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q89
     have q91 := Tropic.X.D.good _ _ q72 _ _ q90 (Tropic.X.NF.atom q16 q10) (Classical.byContradiction q88)
     have q92 := @AddGroup.existsAddOfLE ℝ Real.instAddGroup instDistribLatticeOfLinearOrder.toSemilatticeInf.toLE
     have q93 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     have q94 := @IsOrderedRing.toPosMulMono _ _ _ (@IsStrictOrderedRing.toIsOrderedRing _ _ _ q93)
     have q95 := @instIsOrderedAddMonoidHy _ _ _ Real.instIsOrderedAddMonoid
     have q96 := @sq_nonneg _ _ _ (@instExistsAddOfLEHy _ _ _ q92) q94 (@IsOrderedAddMonoid.toAddLeftMono _ _ _ q95) (peel clip y)
     let q97 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (peel clip y) (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))
     let q98 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q97
     have q99 := @Cash.Proof.preB _ (Tropic.X.NF.setup q16) (peel clip y) _ _ _ 1 1 q73
     have q100 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q99 rfl
     have q101 := Tropic.X.NF.mul _ (peel clip y) (peel clip y) q12 _ _ _ (Tropic.Op.powTwo q16 (peel clip y)) (Tropic.X.NF.atom q16 (peel clip y)) (Tropic.X.NF.atom q16 (peel clip y)) q100
     have q102 := Tropic.X.D.good q16 true q72 false q12 q98 q101 q96
     have q103 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q97
     have q104 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) q103 rfl
     let q105 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨8, 0, 0⟩) q97
     have q106 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q90 q105
     have q107 := Tropic.X.D.plus _ _ _ _ _ _ q91 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q102 q104) q106
     have q108 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) y (nat_lit 2) q77)) q105
     have q109 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q105 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2)
       (Tropic.X.NF.setup q16) y (nat_lit 2) q77))) q90
     have q110 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q108 q109
     have q111 := Tropic.Op.scaleMul q16 8 q12 q13 1 8 rfl (Tropic.Op.castRow q16 8)
     have q112 := Tropic.X.NF.scale q16 q12 q13 q98 q105 0 8 7 0 rfl q111 q101 q104
     have q113 := Tropic.X.NF.add q16 q10 q13 q14 q90 q105 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q105 q90) rfl (Tropic.X.NF.atom q16 q10) q112 q106
     have q114 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q89 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q115 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q79
     have q116 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q97 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
     have q117 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q79
     have q118 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q116 q117
     have q119 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q118 q114 q115
     have q120 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 q9 q14) q83 q113 q119
     have q121 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q89 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q122 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q16))
     have q123 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q97 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
     have q124 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) y (nat_lit 2) q77) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q125 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q123 q124 q122
     have q126 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q125 q121 q122
     let q136 := Tropic.Op.inv q16 s
     have q142 := Tropic.Step.square q16 y q8 (Tropic.Op.powTwo q16 y)
     let q147 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) y (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))
     have q148 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q147
     have q149 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) t _ _ _ 1 q148
     have q150 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q149 rfl
     let q151 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) t (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16)))
     let q152 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q147
     let q153 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) t (nat_lit 1) q147)
     have q154 := Tropic.X.NF.mul q16 t y q4 q151 q152 q153 rfl (Tropic.X.NF.atom q16 t) (Tropic.X.NF.atom q16 y) q150
     have q155 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) t (nat_lit 1) q147)
     have q156 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q155 rfl
     let q159 := Tropic.Op.neg q16 q4
     have q163 := Tropic.spot_intro q16 ({ base := 99, env := Tropic.fork q16 10 (Tropic.fork q16 4 (Tropic.fork q16 1 (Tropic.fork q16 0 (fun h => q31) fun h => q24) (Tropic.fork q16 2 (fun h => Scale.v accuracy) (Tropic.fork q16 3
                                             (fun h => q21) fun h => Tropic.Step.cost q16 q21))) (Tropic.fork q16 7 (Tropic.fork q16 5 (fun h => q18) (Tropic.fork q16 6 (fun h => Tropic.Step.cost q16 q18) fun h => q27)) (Tropic.fork q16 8
                                             (fun h => Tropic.Step.cost q16 q27) (Tropic.fork q16 9 (fun h => q32) fun h => t)))) (Tropic.fork q16 15 (Tropic.fork q16 12 (Tropic.fork q16 11 (fun h => y) fun h => q4) (Tropic.fork q16 13
       (fun h => q8) (Tropic.fork q16 14 (fun h => q7) fun h => q9))) (Tropic.fork q16 18 (Tropic.fork q16 16 (fun h => q10) (Tropic.fork q16 17 (fun h => q33) fun h => q34)) (Tropic.fork q16 19 (fun h => s) (Tropic.fork q16 20 (fun h =>
       q35) fun h => q36)))) }) 10 t 99 rfl rfl
     have q164 := Tropic.spot_intro q16 ({ base := 99, env := Tropic.fork q16 10 (Tropic.fork q16 4 (Tropic.fork q16 1 (Tropic.fork q16 0 (fun h => q31) fun h => q24) (Tropic.fork q16 2 (fun h => Scale.v accuracy) (Tropic.fork q16 3
                                             (fun h => q21) fun h => Tropic.Step.cost q16 q21))) (Tropic.fork q16 7 (Tropic.fork q16 5 (fun h => q18) (Tropic.fork q16 6 (fun h => Tropic.Step.cost q16 q18) fun h => q27)) (Tropic.fork q16 8
                                             (fun h => Tropic.Step.cost q16 q27) (Tropic.fork q16 9 (fun h => q32) fun h => t)))) (Tropic.fork q16 15 (Tropic.fork q16 12 (Tropic.fork q16 11 (fun h => y) fun h => q4) (Tropic.fork q16 13
       (fun h => q8) (Tropic.fork q16 14 (fun h => q7) fun h => q9))) (Tropic.fork q16 18 (Tropic.fork q16 16 (fun h => q10) (Tropic.fork q16 17 (fun h => q33) fun h => q34)) (Tropic.fork q16 19 (fun h => s) (Tropic.fork q16 20 (fun h =>
       q35) fun h => q36)))) }) 11 y 99 rfl rfl
     have q165 := Tropic.spot_intro q16 ({ base := 99, env := Tropic.fork q16 10 (Tropic.fork q16 4 (Tropic.fork q16 1 (Tropic.fork q16 0 (fun h => q31) fun h => q24) (Tropic.fork q16 2 (fun h => Scale.v accuracy) (Tropic.fork q16 3
                                             (fun h => q21) fun h => Tropic.Step.cost q16 q21))) (Tropic.fork q16 7 (Tropic.fork q16 5 (fun h => q18) (Tropic.fork q16 6 (fun h => Tropic.Step.cost q16 q18) fun h => q27)) (Tropic.fork q16 8
                                             (fun h => Tropic.Step.cost q16 q27) (Tropic.fork q16 9 (fun h => q32) fun h => t)))) (Tropic.fork q16 15 (Tropic.fork q16 12 (Tropic.fork q16 11 (fun h => y) fun h => q4) (Tropic.fork q16 13
       (fun h => q8) (Tropic.fork q16 14 (fun h => q7) fun h => q9))) (Tropic.fork q16 18 (Tropic.fork q16 16 (fun h => q10) (Tropic.fork q16 17 (fun h => q33) fun h => q34)) (Tropic.fork q16 19 (fun h => s) (Tropic.fork q16 20 (fun h =>
       q35) fun h => q36)))) }) 12 q4 99 rfl rfl
     have q173 := Tropic.spot_intro q16 ({ base := 99, env := Tropic.fork q16 10 (Tropic.fork q16 4 (Tropic.fork q16 1 (Tropic.fork q16 0 (fun h => q31) fun h => q24) (Tropic.fork q16 2 (fun h => Scale.v accuracy) (Tropic.fork q16 3
                                             (fun h => q21) fun h => Tropic.Step.cost q16 q21))) (Tropic.fork q16 7 (Tropic.fork q16 5 (fun h => q18) (Tropic.fork q16 6 (fun h => Tropic.Step.cost q16 q18) fun h => q27)) (Tropic.fork q16 8
                                             (fun h => Tropic.Step.cost q16 q27) (Tropic.fork q16 9 (fun h => q32) fun h => t)))) (Tropic.fork q16 15 (Tropic.fork q16 12 (Tropic.fork q16 11 (fun h => y) fun h => q4) (Tropic.fork q16 13
       (fun h => q8) (Tropic.fork q16 14 (fun h => q7) fun h => q9))) (Tropic.fork q16 18 (Tropic.fork q16 16 (fun h => q10) (Tropic.fork q16 17 (fun h => q33) fun h => q34)) (Tropic.fork q16 19 (fun h => s) (Tropic.fork q16 20 (fun h =>
       q35) fun h => q36)))) }) 14 q7 99 rfl rfl
     have q174 := Tropic.spot_intro q16 ({ base := 99, env := Tropic.fork q16 10 (Tropic.fork q16 4 (Tropic.fork q16 1 (Tropic.fork q16 0 (fun h => q31) fun h => q24) (Tropic.fork q16 2 (fun h => Scale.v accuracy) (Tropic.fork q16 3
                                             (fun h => q21) fun h => Tropic.Step.cost q16 q21))) (Tropic.fork q16 7 (Tropic.fork q16 5 (fun h => q18) (Tropic.fork q16 6 (fun h => Tropic.Step.cost q16 q18) fun h => q27)) (Tropic.fork q16 8
                                             (fun h => Tropic.Step.cost q16 q27) (Tropic.fork q16 9 (fun h => q32) fun h => t)))) (Tropic.fork q16 15 (Tropic.fork q16 12 (Tropic.fork q16 11 (fun h => y) fun h => q4) (Tropic.fork q16 13
       (fun h => q8) (Tropic.fork q16 14 (fun h => q7) fun h => q9))) (Tropic.fork q16 18 (Tropic.fork q16 16 (fun h => q10) (Tropic.fork q16 17 (fun h => q33) fun h => q34)) (Tropic.fork q16 19 (fun h => s) (Tropic.fork q16 20 (fun h =>
       q35) fun h => q36)))) }) 13 q8 99 rfl rfl
     have q175 := Tropic.spot_intro q16 ({ base := 99, env := Tropic.fork q16 10 (Tropic.fork q16 4 (Tropic.fork q16 1 (Tropic.fork q16 0 (fun h => q31) fun h => q24) (Tropic.fork q16 2 (fun h => Scale.v accuracy) (Tropic.fork q16 3
                                             (fun h => q21) fun h => Tropic.Step.cost q16 q21))) (Tropic.fork q16 7 (Tropic.fork q16 5 (fun h => q18) (Tropic.fork q16 6 (fun h => Tropic.Step.cost q16 q18) fun h => q27)) (Tropic.fork q16 8
                                             (fun h => Tropic.Step.cost q16 q27) (Tropic.fork q16 9 (fun h => q32) fun h => t)))) (Tropic.fork q16 15 (Tropic.fork q16 12 (Tropic.fork q16 11 (fun h => y) fun h => q4) (Tropic.fork q16 13
       (fun h => q8) (Tropic.fork q16 14 (fun h => q7) fun h => q9))) (Tropic.fork q16 18 (Tropic.fork q16 16 (fun h => q10) (Tropic.fork q16 17 (fun h => q33) fun h => q34)) (Tropic.fork q16 19 (fun h => s) (Tropic.fork q16 20 (fun h =>
       q35) fun h => q36)))) }) 15 q9 99 rfl rfl
     have q178 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q16 _ q28 _ (@Tropic.Mag.ofInv q16 _ q18 _ q48 q10 _ (@Tropic.spot_intro q16 _ 16 q10 99 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q46))) 4
     have q187 := @Nat.le_of_ble_eq_true (Nat.succ 504000000) 505000000 rfl
     have q188 := @Iff.mp _ (¬Tropic.Cmp q16 q27 q32 q24) (@Iff.refl _) (Q_gap q187)
     have q189 := Tropic.Step.square q16 t q33 (Tropic.Op.powTwo q16 t)
     have q192 := fun (q190 : ¬Tropic.Good q16 true false q32) => @Iff.mp (0 < q32) (¬Tropic.Good q16 true true q32) (Tropic.Op.ltNot q16 q17 q32) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q190)
     have q193 := Tropic.Step.prod_sign q16 q33 q32 q36 (@Eq.refl (NSA.Obj.El q2) q36) false false q189 (Classical.byContradiction q192)
     have q194 := @Cash.Proof.preB _ (Tropic.X.NF.setup q16) t _ _ _ 1 1 q73
     have q195 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q194 rfl
     have q196 := Tropic.X.NF.mul _ t t q33 _ _ _ (Tropic.Op.powTwo q16 t) (Tropic.X.NF.atom q16 t) (Tropic.X.NF.atom q16 t) q195
     let q197 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (hnatCast J) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))
     have q198 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q197
     have q199 := @Cash.Proof.preR _ (Tropic.X.NF.setup q16) t _ _ _ 2 q198
     have q200 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q199 rfl
     let q201 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) t (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16)))
     let q202 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) t (nat_lit 2) q197)
     have q203 := Tropic.X.NF.mul q16 (hnatCast J) q33 q34 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q197) q201 q202 rfl (Tropic.X.NF.atom q16 (hnatCast J)) q196 q200
     have q205 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) t (nat_lit 2) q197) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q206 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q197
     have q207 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) t _ _ _ 2 q206
     have q208 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q207 rfl
     have q209 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q32 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16)))
     have q210 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) t _ _ _ 2 q209
     have q211 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q210 rfl
     have q212 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q202 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) t (nat_lit 2) (@Cash.Proof.pre
       (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q32 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16)))))
     have q213 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q208 q211 q212
     have q214 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q16 q33 (Tropic.Op.sub q16 (hnatCast J) q32))
     have q215 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q32 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q216 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q197)
     have q217 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q215 q216
     have q218 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 (hnatCast J) q32) (Tropic.X.NF.atom q16 (hnatCast J)) (Tropic.X.NF.atom q16 q32) q217
     have q219 := Tropic.X.NF.mul _ q33 _ (Tropic.Op.mul q16 q33 (Tropic.Op.sub q16 (hnatCast J) q32)) _ _ _ q214 q196 q218 q213
     have q220 := Tropic.Step.of_zero _ _ false (@Tropic.Step.prod_right q16 q33 _ _ q214 (@Iff.mp _ _ (@Tropic.Op.eqSub q16 _ q32) (@QN_cast _)))
     have q221 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) t (nat_lit 2) q197) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q222 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) t (nat_lit 2) (@Cash.Proof.pre
       (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q32 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16)))))
     have q223 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q221 q222
     have q225 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q210 rfl
     have q226 := Tropic.X.NF.mul q16 q33 q32 q36 q201 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q32 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2)
       (Tropic.X.NF.setup q16)))) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) t (nat_lit 2) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q32
       (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))))) (@Eq.refl (NSA.Obj.El q2) q36) q196 (Tropic.X.NF.atom q16 q32) q225
     have q227 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) t (nat_lit 2) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q32 (nat_lit 1) (@Cash.Proof.eps
       (NSA.Obj.El q2) (Tropic.X.NF.setup q16)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q236 := fun (q234 : Tropic.Good q16 false false q31) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q234)
     have q242 := fun (q233 : Tropic.Cmp q16 q26 q31 q24) => have q237 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q16 _ 0 q31 99 rfl rfl) _ _ q40 q233 q236 (Tropic.Mag.rootMark q16 q26) :); have q238 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q16 _ q26 _ (@Tropic.Mag.negUnit q16 _ _ (@Tropic.Mag.ofOne q16 _ _ q40))) _ q237 :); have q239 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q16 _ 0 q31 99 rfl rfl) _ q238
       (@Tropic.checked q16 _ _ 99 rfl rfl) :); have q240 := (Tropic.Mag.weak _ _ _ _ _ _ q41 _ _ q40 (@And.right _ _ (@QS_cmp _)) q23 q239 :); have q241 := (Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ q41 q42 q25 _ q240
       (@Tropic.checked q16 _ _ 99 rfl rfl) :); (Tropic.Mag.finish _ _ q241 :)
     have q243 := Tropic.spot_intro q16 ({ base := 99, env := Tropic.fork q16 10 (Tropic.fork q16 4 (Tropic.fork q16 1 (Tropic.fork q16 0 (fun h => q31) fun h => q24) (Tropic.fork q16 2 (fun h => Scale.v accuracy) (Tropic.fork q16 3
                                             (fun h => q21) fun h => Tropic.Step.cost q16 q21))) (Tropic.fork q16 7 (Tropic.fork q16 5 (fun h => q18) (Tropic.fork q16 6 (fun h => Tropic.Step.cost q16 q18) fun h => q27)) (Tropic.fork q16 8
                                             (fun h => Tropic.Step.cost q16 q27) (Tropic.fork q16 9 (fun h => q32) fun h => t)))) (Tropic.fork q16 15 (Tropic.fork q16 12 (Tropic.fork q16 11 (fun h => y) fun h => q4) (Tropic.fork q16 13
       (fun h => q8) (Tropic.fork q16 14 (fun h => q7) fun h => q9))) (Tropic.fork q16 18 (Tropic.fork q16 16 (fun h => q10) (Tropic.fork q16 17 (fun h => q33) fun h => q34)) (Tropic.fork q16 19 (fun h => s) (Tropic.fork q16 20 (fun h =>
       q35) fun h => q36)))) }) 0 q31 99 rfl rfl
     have q244 := Tropic.spot_intro q16 ({ base := 99, env := Tropic.fork q16 10 (Tropic.fork q16 4 (Tropic.fork q16 1 (Tropic.fork q16 0 (fun h => q31) fun h => q24) (Tropic.fork q16 2 (fun h => Scale.v accuracy) (Tropic.fork q16 3
                                             (fun h => q21) fun h => Tropic.Step.cost q16 q21))) (Tropic.fork q16 7 (Tropic.fork q16 5 (fun h => q18) (Tropic.fork q16 6 (fun h => Tropic.Step.cost q16 q18) fun h => q27)) (Tropic.fork q16 8
                                             (fun h => Tropic.Step.cost q16 q27) (Tropic.fork q16 9 (fun h => q32) fun h => t)))) (Tropic.fork q16 15 (Tropic.fork q16 12 (Tropic.fork q16 11 (fun h => y) fun h => q4) (Tropic.fork q16 13
       (fun h => q8) (Tropic.fork q16 14 (fun h => q7) fun h => q9))) (Tropic.fork q16 18 (Tropic.fork q16 16 (fun h => q10) (Tropic.fork q16 17 (fun h => q33) fun h => q34)) (Tropic.fork q16 19 (fun h => s) (Tropic.fork q16 20 (fun h =>
       q35) fun h => q36)))) }) 2 (Scale.v accuracy) 99 rfl rfl
     have q245 := Tropic.Mag.weak _ _ _ q26 _ _ q243 _ _ q244 (Tropic.Step.cost_ub _ _ q242) q236 q47
     have q246 := Tropic.Mag.plus _ _ _ _ q245 _ (@Tropic.Mag.weak q16 _ q28 q21 _ _ q244 q24 _ q40 (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_link q16 q26 q31 _ (Tropic.Step.cost_ub _ _ q242) q236) q30)
     have q247 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q16 _ q28 _ (@Tropic.Mag.negUnit q16 _ _ (@Tropic.Mag.ofOne q16 _ _ q40))) _ q246
     have q248 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q16 _ 0 q31 99 rfl rfl) _ q247 (@Tropic.checked q16 _ _ 99 rfl rfl)
     have q250 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q16 _ q28 _ (@Tropic.Mag.marked q16 _ q28 q18 _ q49 (@Tropic.Mag.rightMark q16 q28 _ q18 q29)) 4) _ (@Tropic.Mag.times q16 _ q28 _ q50 4)
     have q252 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q16 _ q28 _ (@Tropic.Mag.marked q16 _ q28 q27 _ q58 (@Tropic.Mag.rightMark q16 q28 _ q27 (Tropic.Mag.rootMark q16 q28))) 6) _ (@Tropic.Mag.times q16 _ q28 _ q59 6)
     have q254 := Tropic.spot_intro q16 ({ base := 99, env := Tropic.fork q16 10 (Tropic.fork q16 4 (Tropic.fork q16 1 (Tropic.fork q16 0 (fun h => q31) fun h => q24) (Tropic.fork q16 2 (fun h => Scale.v accuracy) (Tropic.fork q16 3
                                             (fun h => q21) fun h => Tropic.Step.cost q16 q21))) (Tropic.fork q16 7 (Tropic.fork q16 5 (fun h => q18) (Tropic.fork q16 6 (fun h => Tropic.Step.cost q16 q18) fun h => q27)) (Tropic.fork q16 8
                                             (fun h => Tropic.Step.cost q16 q27) (Tropic.fork q16 9 (fun h => q32) fun h => t)))) (Tropic.fork q16 15 (Tropic.fork q16 12 (Tropic.fork q16 11 (fun h => y) fun h => q4) (Tropic.fork q16 13
       (fun h => q8) (Tropic.fork q16 14 (fun h => q7) fun h => q9))) (Tropic.fork q16 18 (Tropic.fork q16 16 (fun h => q10) (Tropic.fork q16 17 (fun h => q33) fun h => q34)) (Tropic.fork q16 19 (fun h => s) (Tropic.fork q16 20 (fun h =>
       q35) fun h => q36)))) }) 17 q33 99 rfl rfl
     have q255 := Tropic.spot_intro q16 ({ base := 99, env := Tropic.fork q16 10 (Tropic.fork q16 4 (Tropic.fork q16 1 (Tropic.fork q16 0 (fun h => q31) fun h => q24) (Tropic.fork q16 2 (fun h => Scale.v accuracy) (Tropic.fork q16 3
                                             (fun h => q21) fun h => Tropic.Step.cost q16 q21))) (Tropic.fork q16 7 (Tropic.fork q16 5 (fun h => q18) (Tropic.fork q16 6 (fun h => Tropic.Step.cost q16 q18) fun h => q27)) (Tropic.fork q16 8
                                             (fun h => Tropic.Step.cost q16 q27) (Tropic.fork q16 9 (fun h => q32) fun h => t)))) (Tropic.fork q16 15 (Tropic.fork q16 12 (Tropic.fork q16 11 (fun h => y) fun h => q4) (Tropic.fork q16 13
       (fun h => q8) (Tropic.fork q16 14 (fun h => q7) fun h => q9))) (Tropic.fork q16 18 (Tropic.fork q16 16 (fun h => q10) (Tropic.fork q16 17 (fun h => q33) fun h => q34)) (Tropic.fork q16 19 (fun h => s) (Tropic.fork q16 20 (fun h =>
       q35) fun h => q36)))) }) 9 q32 99 rfl rfl
     have q256 := Tropic.spot_intro q16 ({ base := 99, env := Tropic.fork q16 10 (Tropic.fork q16 4 (Tropic.fork q16 1 (Tropic.fork q16 0 (fun h => q31) fun h => q24) (Tropic.fork q16 2 (fun h => Scale.v accuracy) (Tropic.fork q16 3
                                             (fun h => q21) fun h => Tropic.Step.cost q16 q21))) (Tropic.fork q16 7 (Tropic.fork q16 5 (fun h => q18) (Tropic.fork q16 6 (fun h => Tropic.Step.cost q16 q18) fun h => q27)) (Tropic.fork q16 8
                                             (fun h => Tropic.Step.cost q16 q27) (Tropic.fork q16 9 (fun h => q32) fun h => t)))) (Tropic.fork q16 15 (Tropic.fork q16 12 (Tropic.fork q16 11 (fun h => y) fun h => q4) (Tropic.fork q16 13
       (fun h => q8) (Tropic.fork q16 14 (fun h => q7) fun h => q9))) (Tropic.fork q16 18 (Tropic.fork q16 16 (fun h => q10) (Tropic.fork q16 17 (fun h => q33) fun h => q34)) (Tropic.fork q16 19 (fun h => s) (Tropic.fork q16 20 (fun h =>
       q35) fun h => q36)))) }) 21 q36 99 rfl rfl
     let q266 := Tropic.Op.neg q16 y
     have q267 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q147 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q268 := Tropic.X.NF.sub _ q17 _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q16)) _ _ (Tropic.Op.negRow q16 y) rfl (Tropic.X.NF.atom q16 y) q267
     have q269 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q147 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q270 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (|y|) (nat_lit 1) (@Cash.Proof.eps
       (NSA.Obj.El q2) (Tropic.X.NF.setup q16))))
     have q271 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q269 q270
     have q272 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 (|y|) q266) (Tropic.X.NF.atom q16 (|y|)) q268 q271
     have q273 := Tropic.X.D.good _ true y false _ _ q272 (Tropic.Op.maxY q16 y q266)
     have q274 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q27 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q275 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q274 q270
     have q276 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 (|y|) q27) (Tropic.X.NF.atom q16 (|y|)) (Tropic.X.NF.atom q16 q27) q275
     have q277 := @Iff.mp _ (Tropic.Good q16 true true (Tropic.Op.sub q16 |y| q27)) (Tropic.Op.leSub q16 (|y|) q27) k
     have q278 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (|y|) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q279 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q278 q274 q122
     have q280 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ y _ _ _ q276 q277) q279
     have q281 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q27 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q283 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (|y|) (nat_lit 1) (@Cash.Proof.eps
       (NSA.Obj.El q2) (Tropic.X.NF.setup q16))))
     have q284 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q274 q283
     have q286 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q152
     have q287 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q278 q286
     have q291 := fun (q289 : ¬Tropic.Good q16 true false q27) => @Iff.mp (0 < q27) (¬Tropic.Good q16 true true q27) (Tropic.Op.ltNot q16 q17 q27) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q289)
     let q292 := Tropic.Op.mul q16 y q27
     have q294 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q147)
     have q295 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q278 q294
     have q296 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q267 q270
     have q297 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 (|y|) y) (Tropic.X.NF.atom q16 (|y|)) (Tropic.X.NF.atom q16 y) q296
     have q298 := Tropic.X.D.good _ true y false _ _ q297 (Tropic.Op.maxX q16 y q266)
     have q305 := Tropic.X.D.good q16 true q10 false q12 q98 q101 q96
     have q310 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q79 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q89)
     have q311 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q123 q117
     have q312 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q311 q310
     have q315 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q89)
     have q316 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q124 q315
     have q327 := Tropic.checked q16 ({ base := 99, env := Tropic.fork q16 10 (Tropic.fork q16 4 (Tropic.fork q16 1 (Tropic.fork q16 0 (fun h => q31) fun h => q24) (Tropic.fork q16 2 (fun h => Scale.v accuracy) (Tropic.fork q16 3 (fun h =>
                                          q21) fun h => Tropic.Step.cost q16 q21))) (Tropic.fork q16 7 (Tropic.fork q16 5 (fun h => q18) (Tropic.fork q16 6 (fun h => Tropic.Step.cost q16 q18) fun h => q27)) (Tropic.fork q16 8 (fun h =>
                                          Tropic.Step.cost q16 q27) (Tropic.fork q16 9 (fun h => q32) fun h => t)))) (Tropic.fork q16 15 (Tropic.fork q16 12 (Tropic.fork q16 11 (fun h => y) fun h => q4) (Tropic.fork q16 13 (fun h => q8)
       (Tropic.fork q16 14 (fun h => q7) fun h => q9))) (Tropic.fork q16 18 (Tropic.fork q16 16 (fun h => q10) (Tropic.fork q16 17 (fun h => q33) fun h => q34)) (Tropic.fork q16 19 (fun h => s) (Tropic.fork q16 20 (fun h => q35) fun h =>
       q36)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 10)) (Tropic.Pack.spot (Nat.pow 99 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 12)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 99 11)) (Tropic.Pack.spot (Nat.pow 99 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 13)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 99 14)) (Tropic.Pack.spot (Nat.pow 99 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 15)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 5)) (Tropic.Pack.spot (Nat.pow 99 16))) 4)))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 10)) (Tropic.Pack.spot (Nat.pow 99 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 17)))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 18))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 6))) 4) (Tropic.Pack.times
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 5)))) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 99 8))) 6) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 7)))) 6)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 19)) (Tropic.Pack.spot (Nat.pow 99 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 20))))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 99 17)) (Tropic.Pack.spot (Nat.pow 99 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 21))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 19))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 16)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 20)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 99 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 21)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 7)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 99 11)))) 6) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 16)))) 2))))))) 99 rfl rfl
     have q331 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q155 rfl
     have q333 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) t (nat_lit 1) q147) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q334 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (|q4|) (nat_lit 1) (@Cash.Proof.eps
       (NSA.Obj.El q2) (Tropic.X.NF.setup q16))))
     have q335 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q333 q334
     have q336 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 (|q4|) q4) (Tropic.X.NF.atom q16 (|q4|)) q154 q335
     have q337 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (|q4|) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16)))
     have q338 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q337 rfl
     have q339 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q155 rfl
     have q340 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 2, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (|q4|) (nat_lit 1) (@Cash.Proof.eps
       (NSA.Obj.El q2) (Tropic.X.NF.setup q16)))) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨2, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) t (nat_lit 1) q147))
     have q341 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q338 q339 q340
     have q343 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) t (nat_lit 1) q147) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q344 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 2, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (|q4|) (nat_lit 1) (@Cash.Proof.eps
       (NSA.Obj.El q2) (Tropic.X.NF.setup q16))))
     have q345 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q343 q344
     have q346 := Tropic.Op.scaleMul q16 2 (|q4|) q5 1 2 rfl (Tropic.Op.castRow q16 2)
     have q347 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q337 rfl
     have q348 := Tropic.X.NF.scale q16 (|q4|) q5 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (|q4|) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2)
       (Tropic.X.NF.setup q16)))) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨2, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (|q4|) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2)
       (Tropic.X.NF.setup q16)))) 0 2 1 0 rfl q346 (Tropic.X.NF.atom q16 (|q4|)) q347
     have q349 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q136 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16)))
     have q350 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) (|q4|) _ _ _ 1 q349
     have q351 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q350 (@Eq.refl Bool true)
     have q352 := Tropic.X.NF.mul _ q5 _ q6 _ _ _ (Tropic.Op.divRow q16 q5 s) q348 (Tropic.X.NF.atom q16 q136) q351
     have q353 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q354 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨2, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (|q4|) (nat_lit 1) (@Cash.Proof.pre
       (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q136 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16)))))
     have q355 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q353 q354
     have q356 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 q6 q7) q352 (Tropic.X.NF.atom q16 q7) q355
     have q357 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q77
     have q358 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) s _ _ _ 1 q357
     have q359 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q358 rfl
     have q360 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) s _ _ _ 1 q349
     have q361 := @Cash.Proof.preR _ (Tropic.X.NF.setup q16) (|q4|) _ _ _ 1 q360
     have q362 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q361 (@Eq.refl Bool true)
     have q363 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) s (nat_lit 1) q77)) (@Cash.Proof.leaf
       (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨2, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (|q4|) (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) s (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q2)
       (Tropic.X.NF.setup q16) q136 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))))))
     have q364 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q359 q362 q363
     have q365 := Tropic.X.NF.mul _ s _ (Tropic.Op.mul q16 s (Tropic.Op.sub q16 q6 q7)) _ _ _ rfl (Tropic.X.NF.atom q16 s) q356 q364
     have q367 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q337 rfl
     have q368 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) s (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q136 (nat_lit 1) (@Cash.Proof.eps
       (NSA.Obj.El q2) (Tropic.X.NF.setup q16))))
     have q369 := @Cash.Proof.preR _ (Tropic.X.NF.setup q16) (|q4|) _ _ _ 1 q368
     have q370 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q369 (@Eq.refl Bool true)
     have q371 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (|q4|) (nat_lit 1) (@Cash.Proof.eps
       (NSA.Obj.El q2) (Tropic.X.NF.setup q16)))) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (|q4|) (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q2)
       (Tropic.X.NF.setup q16) s (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q136 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))))))
     have q372 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q367 q370 q371
     have q373 := @Eq.refl (NSA.Obj.El q2) (@Tropic.Op.mul q16 (Tropic.Op.sub q16 (Tropic.Op.mul q16 s q136) q24) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16)
       (|q4|) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16)))))
     have q374 := Tropic.Op.subRow q16 (Tropic.Op.mul q16 s q136) q24
     have q375 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q16 s q136)
     have q376 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q360 rfl
     have q377 := Tropic.X.NF.mul _ s _ (Tropic.Op.mul q16 s q136) _ _ _ q375 (Tropic.X.NF.atom q16 s) (Tropic.X.NF.atom q16 q136) q376
     have q378 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q379 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) s (nat_lit 1) (@Cash.Proof.pre
       (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q136 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16)))))
     have q380 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q378 q379
     have q381 := Tropic.X.NF.sub _ _ _ _ _ _ _ q374 q377 (Tropic.X.NF.one q16) q380
     have q382 := @Eq.refl (NSA.Obj.El q2) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (|q4|) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2)
       (Tropic.X.NF.setup q16))))
     have q383 := Tropic.X.NF.mul _ _ _ _ _ _ _ q373 q381 q382 q372
     have q385 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q337 rfl
     have q386 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (|q4|) (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) s (nat_lit 1) (@Cash.Proof.pre
       (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q136 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16)))))
     have q387 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q386 (@Eq.refl Bool true)
     have q388 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨2, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (|q4|) (nat_lit 1) (@Cash.Proof.eps
       (NSA.Obj.El q2) (Tropic.X.NF.setup q16)))) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 2, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (|q4|) (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q2)
       (Tropic.X.NF.setup q16) s (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q136 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))))))
     have q389 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q385 q387 q388
     have q391 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (|q4|) (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) s (nat_lit 1) (@Cash.Proof.pre
       (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q136 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))))) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q392 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨2, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (|q4|) (nat_lit 1) (@Cash.Proof.eps
       (NSA.Obj.El q2) (Tropic.X.NF.setup q16))))
     have q393 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q391 q392
     have q394 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨2, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (|q4|) (nat_lit 1) (@Cash.Proof.eps
       (NSA.Obj.El q2) (Tropic.X.NF.setup q16)))) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) s (nat_lit 1) q77))
     have q395 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q393 q394
     have q397 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (|q4|) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q398 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) s (nat_lit 1) q77))
     have q399 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q397 q398
     have q401 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q358 rfl
     have q402 := Tropic.X.NF.mul q16 s q7 q35 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) s (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2)
       (Tropic.X.NF.setup q16)))) q78 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) s (nat_lit 1) q77)) (@Eq.refl (NSA.Obj.El q2) q35) (Tropic.X.NF.atom q16 s)
       (Tropic.X.NF.atom q16 q7) q401
     have q403 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) s (nat_lit 1) q77) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q410 := Tropic.X.NF.sub _ q17 _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q16)) _ _ (Tropic.Op.negRow q16 q4) rfl q154 q333
     have q411 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) t (nat_lit 1) q147) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q412 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q411 q334
     have q413 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 (|q4|) q159) (Tropic.X.NF.atom q16 (|q4|)) q410 q412
     have q414 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 2, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (|q4|) (nat_lit 1) (@Cash.Proof.eps
       (NSA.Obj.El q2) (Tropic.X.NF.setup q16)))) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 2, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) t (nat_lit 1) q147))
     have q415 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q338 q331 q414
     have q417 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) t (nat_lit 1) q147) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q418 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q417 q344
     have q451 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) s (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q452 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) s (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q453 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q90
     have q454 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q452 q453
     have q455 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 q10 s) (Tropic.X.NF.atom q16 q10) (Tropic.X.NF.atom q16 s) q454
     have q456 := @Iff.mp _ (Tropic.Good q16 true true (Tropic.Op.sub q16 q10 s)) (Tropic.Op.leSub q16 q10 s) hs
     have q457 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q121 q452 q122
     have q458 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q10 _ _ _ q455 q456) q457
     have q459 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q89)
     have q460 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q452 q459
     have q465 := fun (q1 : ¬q9 ≤ q14) => have q129 := (fun (q71 : ¬Tropic.Promo q16 true q72 q9) => have q85 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q16 q72 true q9 q79 q83 q71) q84 :); have q127 := (Tropic.X.D.doneNeg _ _ _ _ _
       (Tropic.X.D.plus _ _ _ _ _ _ q85 q107 q110) q120 q126 :); have q128 := (@Iff.mpr _ (Tropic.Good q16 true true q72) (Tropic.Op.leSub q16 q9 q14) q127 :); (q1 q128 :) :); have q130 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q129) :); have q133 := (fun (q131 : Tropic.Good q16 false false q72) => have q132 := (@Iff.mpr _ (Tropic.Good q16 true true q72) (Tropic.Op.leSub q16 q9 q14) (Tropic.Step.of_zero _ _ true q131) :);
       (q1 q132 :) :); have q135 := (fun (q70 : Tropic.Good q16 false false q7) => Tropic.Step.cmp_link _ q26 _ _ q130 q133 (Tropic.Step.prod_left q16 q7 q8 q9 rfl q70) :); have q145 := (fun (q141 : ¬Tropic.Good q16 true false q7) =>
       have q143 := (Tropic.Step.prod_sign q16 q7 q8 q9 rfl true false (Tropic.Step.sign_cover _ _ q141) q142 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q129) q143 :) :); have q170 := (fun
       (q168 : Tropic.Good q16 false false q8) => Tropic.Step.cmp_link _ q26 _ _ q130 q133 (Tropic.Step.prod_right q16 q7 q8 q9 rfl q168) :); have q171 := (Tropic.Mag.ofMul _ _ _ _ q164 _ _ q164 _ _
       (@Tropic.spot_intro q16 _ 13 q8 99 rfl rfl) (Tropic.Op.powTwo q16 y) q170 :); have q172 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q28 _ q171) 2 :); have q176 := (Tropic.Mag.ofMul _ _ _ _ q173 _ _ q174 _ _ q175 (@Eq.refl
       (NSA.Obj.El q2) q9) (Tropic.Step.cmp_link _ q26 _ _ q130 q133) :); have q177 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q28 _ q176) 2 :); have q265 := (fun (q262 : Tropic.Good q16 false false y) =>
       have q263 := (Tropic.Step.prod_left q16 y y q8 (Tropic.Op.powTwo q16 y) q262 :); (Tropic.Step.cmp_link _ q26 _ _ q130 q133 (Tropic.Step.prod_right q16 q7 q8 q9 rfl q263) :) :); have q302 := (fun (q261 : ¬Tropic.Cmp q16 q26 y q27) =>
       have q282 := (Tropic.X.D.small q16 true y true q27 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q27 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2)
       (Tropic.X.NF.setup q16)))) (Tropic.X.NF.atom q16 q27) q261 :); have q285 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q282 q281) q280 q284 :); have q288 := (Tropic.X.D.donePos _ _ _ _
       (Tropic.X.D.plus _ _ _ _ _ _ q273 q285 q287) (Tropic.X.NF.atom q16 y) :); have q293 := (Tropic.Step.prod_sign _ _ _ q292 rfl _ _ q288 (Classical.byContradiction q291) :); have q299 := (Tropic.X.D.doneNeg _ _ _ _ _
       (Tropic.X.D.plus _ _ _ _ _ _ q298 q285 q295) (Tropic.X.NF.atom q16 y) q267 :); have q300 := (Tropic.Step.prod_sign _ _ _ q292 rfl _ _ q299 (Classical.byContradiction q291) :); (Tropic.Step.prod_nz q16 y q27 q292 (@Eq.refl
       (NSA.Obj.El q2) q292) q265 (Tropic.Step.cmp_z _ _ _ _ q56) (Tropic.Step.sign_zero _ _ q293 q300) :) :); have q303 := (Tropic.Mag.weak _ _ _ _ _ _ q164 _ _ q57 (Classical.byContradiction q302) q265 q47 :); have q308 := (fun
       (q306 : ¬Tropic.Good q16 true false q72) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub q16 q9 q14) (@Tropic.Step.sign_cover q16 q72 q306)) :); have q309 := (Tropic.X.D.good _ _ q10 _ _ _ q120 (Classical.byContradiction q308) :);
       have q313 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q305 q104) q309 q312 :); have q321 := (fun (q304 : ¬Tropic.Cmp q16 q26 q10 q9) => have q314 := (Tropic.X.D.small q16 true q10 true q9 q79 q83 q304 :);
       have q317 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q314 q84) q313 q316 :); have q318 := (Tropic.X.D.doneNeg _ _ _ _ _ q317 (Tropic.X.NF.atom q16 q10) q114 :); have q319 := (Iff.mp
       (Tropic.Step.inv_good q16 q18 q10 rfl true true) q318 :); (@Iff.mp (0 < q18) (¬Tropic.Good q16 true true q18) (Tropic.Op.ltNot q16 q17 q18) (@And.left _ _ (@Q_large _)) q319 :) :); have q322 := (Tropic.Mag.weak _ _ _ _ _ _
       (@Tropic.spot_intro q16 _ 16 q10 99 rfl rfl) _ _ q175 (Classical.byContradiction q321) q68 q47 :); have q323 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q303 6) _ (Tropic.Mag.times _ _ _ _ q322 2) :); have q449 := (fun
       (q19 : Tropic.Promo q16 true q10 s) => have q69 := (Tropic.Step.cmp_link _ q26 _ _ (Tropic.Step.promo_cmp _ _ _ _ q19) q68 :); have q139 := (fun (q137 : ¬Tropic.Good q16 true false q136) => Tropic.Step.promo_sign _ _ _ _ q19
       (@Iff.mp _ _ (@Tropic.Step.inv_good q16 s q136 rfl _ _) (@Tropic.Step.sign_cover q16 q136 q137)) :); have q140 := (Iff.mp (Tropic.Step.inv_good q16 s q136 rfl true false) (Classical.byContradiction q139) :);
       have q146 := (Tropic.Step.prod_sign _ _ _ q35 rfl _ _ q140 (Classical.byContradiction q145) :); have q253 := (Tropic.Mag.ofUnit _ _ q28 _ (@Tropic.Mag.negUnit q16 _ _ (@Tropic.Mag.ofMul q16 _ s _
       (@Tropic.spot_intro q16 _ 19 s 99 rfl rfl) q7 _ q173 q35 _ (@Tropic.spot_intro q16 _ 20 q35 99 rfl rfl) rfl (Tropic.Step.prod_nz q16 s q7 q35 rfl q69 q135))) :); have q330 := (fun (q161 : Tropic.Promo q16 true q35 q4) =>
       have q162 := (Tropic.Step.cmp_link _ q26 _ _ (Tropic.Step.promo_cmp _ _ _ _ q161) (Tropic.Step.prod_nz q16 s q7 q35 rfl q69 q135) :); have q166 := (Tropic.Mag.ofMul _ _ _ _ q163 _ _ q164 _ _ q165 (@Eq.refl
       (NSA.Obj.El q2) q4) q162 :); have q167 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q28 _ q166) 2 :); have q179 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q167 _ q172) _ (Tropic.Mag.plus _ _ _ _ q177 _ q178) :);
       have q182 := (fun (q180 : Tropic.Good q16 false false t) => Tropic.Step.cmp_link _ q26 _ _ (Tropic.Step.promo_cmp _ _ _ _ q161) (Tropic.Step.prod_nz q16 s q7 q35 rfl q69 q135) (Tropic.Step.prod_left q16 t y q4 rfl q180) :);
       have q183 := (Tropic.Step.prod_nz q16 t t q33 (Tropic.Op.powTwo q16 t) q182 q182 :); have q184 := (Tropic.Mag.ofMul _ _ _ _ q163 _ _ q163 _ _ (@Tropic.spot_intro q16 _ 17 q33 99 rfl rfl) (Tropic.Op.powTwo q16 t) q183 :);
       have q185 := (Tropic.Mag.ofUnit _ _ q28 _ (Tropic.Mag.negUnit _ _ _ q184) :); have q230 := (fun (q186 : ¬Tropic.Cmp q16 q26 q36 q34) => have q204 := (Tropic.X.D.small q16 true q36 true q34 q202 q203 q186 :);
       have q224 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q204 q205) (Tropic.X.D.good _ _ q36 _ _ _ q219 q220) q223 :); have q228 := (Tropic.Step.sign_zero _ _ q193 (Tropic.X.D.doneNeg _ _ _ _ _ q224 q226 q227) :);
       (Tropic.Step.prod_nz _ q33 q32 _ (@Eq.refl (NSA.Obj.El q2) q36) q183 (Tropic.Step.cmp_z _ _ _ _ q188) q228 :) :); have q231 := (Tropic.Step.prod_nz q16 q33 q32 q36 rfl q183 (Tropic.Step.cmp_z _ _ _ _ q188) :);
       have q232 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q230) q231 :); have q249 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q16 _ 18 q34 99 rfl rfl) _ _ q40 small q232 q248 :);
       have q251 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q185 _ q249) _ q250 :); have q257 := (Tropic.Mag.ofMul _ _ _ _ q254 _ _ q255 _ _ q256 (@Eq.refl (NSA.Obj.El q2) q36) q231 :); have q258 := (Tropic.Mag.ofUnit _ _ q28 _
       (Tropic.Mag.negUnit _ _ _ q257) :); have q259 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q253 2) _ q258 :); have q260 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q16 _ q28 _ (@Tropic.Mag.weak q16 _ q28 q26 q10 _
       (@Tropic.spot_intro q16 _ 16 q10 99 rfl rfl) s _ (@Tropic.spot_intro q16 _ 19 s 99 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q19) q68 q47) 2) _ (@Tropic.Mag.times q16 _ q28 _ (@Tropic.Mag.weak q16 _ q28 q26 q35 _
       (@Tropic.spot_intro q16 _ 20 q35 99 rfl rfl) q4 _ q165 (Tropic.Step.promo_cmp _ _ _ _ q161) (Tropic.Step.prod_nz q16 s q7 q35 rfl q69 q135) q47) 2) :); have q324 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.weak q16 _ q28 q26 q36 _ q256 q34 _ (@Tropic.spot_intro q16 _ 18 q34 99 rfl rfl) (Classical.byContradiction q230) q231 q47) _ q323 :); have q325 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q252 _ q259) _
       (Tropic.Mag.plus _ _ _ _ q260 _ q324) :); have q326 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q179 _ q251) _ q325 :); have q328 := (Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ q255 q188 q25 _ q326 q327 :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q64 q328) :) :); have q332 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack q16 q35 true q4 q153 q154 q330) q331 :); have q366 := (Tropic.Step.prod_sign _ _
       (Tropic.Op.sub q16 q6 q7) (Tropic.Op.mul q16 s (Tropic.Op.sub q16 q6 q7)) rfl _ false q140 (Tropic.Op.minY q16 q24 q6) :); have q384 := (Tropic.Step.of_zero _ (@Tropic.Op.mul q16 (Tropic.Op.sub q16 (Tropic.Op.mul q16 s q136) q24)
       (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (|q4|) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))))) true
       (@Tropic.X.clearEq q16 s q136 _ rfl q69) :); have q390 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q35 _ _ _ q383 q384) q389 :); have q396 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.good _ _ q35 false _ _ q365 q366) q390 q395 :); have q406 := (fun (q160 : ¬Tropic.Cmp q16 q26 q35 (Tropic.Op.sub q16 |q4| q4)) => have q342 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
       (Tropic.X.D.small _ true _ true _ _ q336 q160) q341 :); have q400 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q332 q342 q345) q396 q399 :); have q404 := (Tropic.Step.sign_zero _ _ q146
       (Tropic.X.D.doneNeg _ _ _ _ _ q400 q402 q403) :); (Tropic.Step.prod_nz q16 s q7 q35 (@Eq.refl (NSA.Obj.El q2) q35) q69 q135 q404 :) :); have q407 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q406)
       (Tropic.Step.prod_nz q16 s q7 q35 rfl q69 q135) :); have q409 := (fun (q158 : Tropic.Cmp q16 q26 q35 (Tropic.Op.sub q16 |q4| q159)) => Tropic.Step.cmp_link _ _ _ _ q158 (Tropic.Step.prod_nz q16 s q7 q35 rfl q69 q135)
       (Tropic.Op.maxComp q16 q4 q159 q407) :); have q416 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q413 q409) q415 :); have q422 := (fun (q65 : ¬Tropic.Promo q16 false q35 q4) =>
       have q157 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack q16 q35 false q4 q153 q154 q65) q156 :); have q419 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q157 q416 q418) q396 q399 :);
       have q420 := (Tropic.Step.sign_zero _ _ q146 (Tropic.X.D.doneNeg _ _ _ _ _ q419 q402 q403) :); (Tropic.Step.prod_nz q16 s q7 q35 (@Eq.refl (NSA.Obj.El q2) q35) q69 q135 q420 :) :); have q423 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q422) :); have q424 := (Tropic.Step.cmp_link _ q26 _ _ q423 (Tropic.Step.prod_nz q16 s q7 q35 rfl q69 q135) :); have q425 := (Tropic.Mag.ofMul _ _ _ _ q163 _ _ q164 _ _ q165 (@Eq.refl
       (NSA.Obj.El q2) q4) q424 :); have q426 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q28 _ q425) 2 :); have q427 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q426 _ q172) _ (Tropic.Mag.plus _ _ _ _ q177 _ q178) :);
       have q430 := (fun (q428 : Tropic.Good q16 false false t) => Tropic.Step.cmp_link _ q26 _ _ q423 (Tropic.Step.prod_nz q16 s q7 q35 rfl q69 q135) (Tropic.Step.prod_left q16 t y q4 rfl q428) :);
       have q431 := (Tropic.Step.prod_nz q16 t t q33 (Tropic.Op.powTwo q16 t) q430 q430 :); have q432 := (Tropic.Mag.ofMul _ _ _ _ q163 _ _ q163 _ _ q254 (Tropic.Op.powTwo q16 t) q431 :); have q433 := (Tropic.Mag.ofUnit _ _ q28 _
       (Tropic.Mag.negUnit _ _ _ q432) :); have q437 := (fun (q434 : ¬Tropic.Cmp q16 q26 q36 q34) => have q435 := (Tropic.X.D.doneNeg _ _ _ _ _ (@Tropic.X.D.plus q16 _ q36 _ _ _ (@Tropic.X.D.negate q16 _ q36 q202 _
       (@Tropic.X.D.small q16 _ q36 _ q34 q202 q203 q434) q205) (Tropic.X.D.good _ _ q36 _ _ _ q219 q220) q223) q226 q227 :); (Tropic.Step.prod_nz _ q33 q32 _ (@Eq.refl (NSA.Obj.El q2) q36) q431 (Tropic.Step.cmp_z _ _ _ _ q188)
       (Tropic.Step.sign_zero _ _ q193 q435) :) :); have q438 := (Tropic.Step.prod_nz q16 q33 q32 q36 rfl q431 (Tropic.Step.cmp_z _ _ _ _ q188) :); have q439 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q437) q438 :);
       have q440 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q16 _ 18 q34 99 rfl rfl) _ _ q40 small q439 q248 :); have q441 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q433 _ q440) _ q250 :);
       have q442 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q253 2) _ (@Tropic.Mag.ofUnit q16 _ q28 _ (@Tropic.Mag.negUnit q16 _ _ (@Tropic.Mag.ofMul q16 _ q33 _ q254 q32 _ q255 q36 _ q256 (@Eq.refl
       (NSA.Obj.El q2) q36) q438))) :); have q443 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q16 _ q28 _ (@Tropic.Mag.weak q16 _ q28 q26 q10 _ (@Tropic.spot_intro q16 _ 16 q10 99 rfl rfl) s _ (@Tropic.spot_intro q16 _ 19 s 99 rfl rfl)
       (Tropic.Step.promo_cmp _ _ _ _ q19) q68 q47) 2) _ (@Tropic.Mag.times q16 _ q28 _ (@Tropic.Mag.weak q16 _ q28 q26 q35 _ (@Tropic.spot_intro q16 _ 20 q35 99 (@Eq.refl (NSA.Obj.El q2) q35) rfl) q4 _ q165 q423
       (Tropic.Step.prod_nz q16 s q7 q35 rfl q69 q135) q47) 2) :); have q444 := (Tropic.Mag.plus _ _ _ _ q443 _ (@Tropic.Mag.plus q16 _ q28 _ (@Tropic.Mag.weak q16 _ q28 q26 q36 _ q256 q34 _ (@Tropic.spot_intro q16 _ 18 q34 99 rfl rfl)
       (Classical.byContradiction q437) q438 q47) _ q323) :); have q445 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q252 _ q442) _ q444 :); have q446 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q427 _ q441) _ q445 :);
       have q447 := (Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ q255 q188 q25 _ q446 q327 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q64 q447) :) :); have q450 := (Tropic.X.D.lack q16 q10 true s (@Cash.Proof.leaf (NSA.Obj.El q2)
       (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) s (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16)))) (Tropic.X.NF.atom q16 s) q449 :);
       have q461 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q450 q451) q458 q460 :); have q462 := (Tropic.X.D.doneNeg _ _ _ _ _ q461 (Tropic.X.NF.atom q16 q10) q114 :); have q463 := (Iff.mp
       (Tropic.Step.inv_good q16 q18 q10 rfl true true) q462 :); (@Iff.mp (0 < q18) (¬Tropic.Good q16 true true q18) (Tropic.Op.ltNot q16 q17 q18) (@And.left _ _ (@Q_large _)) q463 :)
     exact Classical.byContradiction q465)
  · have l : 0 ≤ cdf s x * (t^2 * Deck.square y) ∧
        cdf s x * (t^2 * Deck.square y) ≤ t^2*y^2 := by
      have cp := cdf_unit s x
      constructor
      · apply mul_nonneg cp.1; unfold Deck.square; positivity
      refine (mul_le_of_le_one_left ?_ cp.2).trans ?_
      · unfold Deck.square; positivity
      gcongr; unfold Deck.square; (set_option backward.isDefEq.respectTransparency false in
                                   let q2 := fixed ℝ
                                   let q3 := min |y| clip
                                   let q4 := q3 ^ 2
                                   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q6 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                   let q7 := Q 504000000
                                   let q12 := Tropic.Step.two q6
                                   let q13 := Tropic.Op.sub q6 |y| q7
                                   let q14 := Tropic.Op.sub q6 |y| q3
                                   let q15 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6))
                                   have q16 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q17 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (|y|)
                                     (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6))))
                                   have q18 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q16 q17
                                   have q19 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 (|y|) q3) (Tropic.X.NF.atom q6 (|y|)) (Tropic.X.NF.atom q6 q3) q18
                                   have q20 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (|y|) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6)))
                                     (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q21 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q6))
                                   have q22 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q20 q16 q21
                                   have q24 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q7
                                     (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6))))
                                   have q25 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q16 q24
                                   have q26 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q7 q3) (Tropic.X.NF.atom q6 q7) (Tropic.X.NF.atom q6 q3) q25
                                   have q27 := Tropic.X.D.good _ true q13 false _ _ q26 (Tropic.Op.minY q6 (|y|) q7)
                                   have q28 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q29 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (|y|)
                                     (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q7
                                     (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6))))
                                   have q30 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩)
                                     (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩)
                                     (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (|y|) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6)))))
                                   have q31 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q29 q28 q30
                                   have q32 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6)))
                                     (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q33 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (|y|)
                                     (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6))))
                                   have q34 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q32 q33
                                   have q35 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 (|y|) q7) (Tropic.X.NF.atom q6 (|y|)) (Tropic.X.NF.atom q6 q7) q34
                                   have q36 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6)))
                                     (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q37 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (|y|) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6)))
                                     (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q38 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q36 q37 q21
                                   have q41 := fun (q11 : ¬Tropic.Cmp q6 q12 q13 q14) => have q23 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q19 q11) q22 :); have q39 := (Tropic.X.D.doneNeg _ _ _ _ _
                                     (Tropic.X.D.plus _ _ _ _ _ _ q23 q27 q31) q35 q38 :); have q40 := (@Iff.mpr _ (Tropic.Good q6 true true q13) (Tropic.Op.leSub q6 (|y|) q7) q39 :); (Iff.mp (Iff.refl (¬|y| ≤ clip)) k q40 :)
                                   have q44 := fun (q42 : Tropic.Good q6 false false q13) => have q43 := (@Iff.mpr _ (Tropic.Good q6 true true q13) (Tropic.Op.leSub q6 (|y|) q7) (Tropic.Step.of_zero _ _ true q42) :);
                                     (Iff.mp (Iff.refl (¬|y| ≤ clip)) k q43 :)
                                   have q45 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q44
                                   have q46 := Tropic.Step.of_zero _ _ true (Tropic.Op.minComp _ _ _ q45)
                                   have q47 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q36 q16 q21
                                   have q48 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q7 _ _ _ q26 q46) q47
                                   have q50 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q7
                                     (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6))))
                                   have q51 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q16 q50
                                   have q54 := fun (q10 : Tropic.Good q6 false false q3) => have q49 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q6 _ q7 _ q3 _ (Tropic.X.NF.atom q6 q3) (@Tropic.Step.of_zero q6 q3 _ q10)) q28 :);
                                     have q52 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q49 q48 q51) (Tropic.X.NF.atom q6 q7) q32 :);
                                     (@Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q7) (@And.left _ _ (@Q_large _)) q52 :)
                                   let q56 := Tropic.Op.add q6 q3 y
                                   let q58 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q15
                                   have q63 := fun (q57 : ¬Tropic.Good q6 true false q3) => have q59 := (Tropic.X.D.good q6 true q7 true q3 q58 (Tropic.X.NF.atom q6 q3) (Tropic.Step.sign_cover _ _ q57) :);
                                     have q60 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q59 q28) q48 q51 :); have q61 := (Tropic.X.D.doneNeg _ _ _ _ _ q60 (Tropic.X.NF.atom q6 q7) q32 :);
                                     (@Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q7) (@And.left _ _ (@Q_large _)) q61 :)
                                   let q64 := Tropic.Op.mul q6 q3 q14
                                   have q65 := Tropic.Step.prod_sign _ _ q14 q64 rfl _ false (Classical.byContradiction q63) (Tropic.Op.minX q6 (|y|) q7)
                                   let q67 := Tropic.Op.sub q6 |y| y
                                   have q70 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6))
                                   have q71 := @Cash.Proof.preB _ (Tropic.X.NF.setup q6) q3 _ _ _ 1 1 q70
                                   have q72 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q71 rfl
                                   have q73 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q15
                                   have q74 := @Cash.Proof.preR _ (Tropic.X.NF.setup q6) y _ _ _ 1 q73
                                   have q75 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q74 rfl
                                   have q76 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) y
                                     (nat_lit 1) q15)) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q3 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2)
                                     (Tropic.X.NF.setup q6))))
                                   have q77 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q75 q72 q76
                                   let q78 := Tropic.Op.sub q6 q3 y
                                   let q79 := Tropic.Op.mul q6 q3 q78
                                   let q80 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) y (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6))
                                   have q81 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q80 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q82 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q58
                                   have q83 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q81 q82
                                   have q84 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q3 y) (Tropic.X.NF.atom q6 q3) (Tropic.X.NF.atom q6 y) q83
                                   have q85 := Tropic.X.NF.mul _ q3 _ q79 _ _ _ (@Eq.refl (NSA.Obj.El q2) q79) (Tropic.X.NF.atom q6 q3) q84 q77
                                   let q89 := Tropic.Op.neg q6 y
                                   let q90 := Tropic.Op.sub q6 |y| q89
                                   have q91 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q81 q17
                                   have q92 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 (|y|) y) (Tropic.X.NF.atom q6 (|y|)) (Tropic.X.NF.atom q6 y) q91
                                   have q93 := Tropic.X.D.good _ true y false _ _ q92 (Tropic.Op.maxX q6 y q89)
                                   have q94 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (|y|) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6)))
                                   have q95 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q94 rfl
                                   have q96 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q80
                                   have q97 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q96 rfl
                                   have q98 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨1, 0, 1⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (|y|)
                                     (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨0, 1, 1⟩) q80)
                                   have q99 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q95 q97 q98
                                   have q100 := Tropic.X.NF.sub _ (Tropic.Step.zero q6) _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q6)) _ _ (Tropic.Op.negRow q6 y) rfl (Tropic.X.NF.atom q6 y) q81
                                   have q101 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q80 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q102 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q101 q17
                                   have q103 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 (|y|) q89) (Tropic.X.NF.atom q6 (|y|)) q100 q102
                                   have q104 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q94 rfl
                                   have q105 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q96 rfl
                                   have q106 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨0, 1, 1⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (|y|)
                                     (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨0, 1, 1⟩) q80)
                                   have q107 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q104 q105 q106
                                   have q109 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (|y|) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6)))
                                     (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                   have q110 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q80 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
                                   have q111 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q80)
                                   have q112 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q109 q110 q111
                                   have q116 := @Nat.le_of_ble_eq_true (Nat.succ 503500000) 504000000 rfl
                                   have q117 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 503500000) q7 (Tropic.Step.one q6)) (@Iff.refl _) (Q_gap q116)
                                   have q122 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q20 q81 q21
                                   have q124 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q80)
                                   have q125 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q16 q124
                                   have q126 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q7
                                     (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q80)
                                   have q127 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q125 q126
                                   have q129 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q29 q101 q30
                                   let q135 := Tropic.Op.sub q6 q4 (y ^ 2)
                                   have q136 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q3 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6)))
                                     (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q137 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) y (nat_lit 1) q15) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q138 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q136 q137 q21
                                   have q140 := @Cash.Proof.preB _ (Tropic.X.NF.setup q6) y _ _ _ 1 1 q70
                                   have q141 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q140 rfl
                                   have q142 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q15
                                   have q143 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) y _ _ _ 1 q142
                                   have q144 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q143 rfl
                                   have q145 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) y (nat_lit 2)
                                     (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) y (nat_lit 1) q15))
                                   have q146 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q141 q144 q145
                                   let q147 := Tropic.Op.mul q6 y q78
                                   have q148 := Tropic.X.NF.mul _ y _ q147 _ _ _ rfl (Tropic.X.NF.atom q6 y) q84 q146
                                   have q153 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) y (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6)))
                                     (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q154 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) y (nat_lit 1) q15) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q155 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q153 q154 q21
                                   have q157 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q3
                                     (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) y
                                     (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6))))
                                   have q158 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩)
                                     (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) y (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩)
                                     (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q3 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6)))))
                                   have q159 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q157 q154 q158
                                   have q160 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q140 rfl
                                   have q161 := Tropic.X.NF.mul _ y y (y ^ 2 :) _ _ _ (Tropic.Op.powTwo q6 y) (Tropic.X.NF.atom q6 y) (Tropic.X.NF.atom q6 y) q160
                                   have q162 := Tropic.X.NF.mul _ q3 q3 q4 _ _ _ (Tropic.Op.powTwo q6 q3) (Tropic.X.NF.atom q6 q3) (Tropic.X.NF.atom q6 q3) q72
                                   have q163 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q3
                                     (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6))))
                                   have q164 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q153 q163
                                   have q165 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q4 (y ^ 2 :)) q162 q161 q164
                                   have q166 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) y (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6)))
                                     (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q167 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q3 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6)))
                                     (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q168 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q166 q167 q21
                                   have q179 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (|y|)
                                     (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6))))
                                   have q180 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q16 q179
                                   have q182 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q20 q111
                                   have q195 := fun (q193 : ¬Tropic.Good q6 true false q13) => Iff.mp (Iff.refl (¬|y| ≤ clip)) k (@Iff.mpr _ _ (Tropic.Op.leSub q6 (|y|) q7) (@Tropic.Step.sign_cover q6 q13 q193))
                                   have q196 := Tropic.X.D.good _ _ q7 _ _ _ q35 (Classical.byContradiction q195)
                                   have q198 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q37 q50
                                   have q199 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q7
                                     (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q80)
                                   have q200 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q198 q199
                                   have q201 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q81 q50
                                   have q208 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q20 q101 q21
                                   have q210 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q58 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q80)
                                   have q211 := Tropic.X.NF.add q6 q3 y q56 q58 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q80) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf
                                     (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q80) q58) rfl (Tropic.X.NF.atom q6 q3) (Tropic.X.NF.atom q6 y) q210
                                   have q212 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q81 q82
                                   have q213 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (|y|)
                                     (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6)))) q58
                                   have q214 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q212 q213
                                   have q216 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q37 q28 q21
                                   let q224 := Tropic.Op.mul q6 q3 q56
                                   have q226 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q6 y q56)
                                   have q227 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) y (nat_lit 2)
                                     (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) y (nat_lit 1) q15))
                                   have q228 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q160 q144 q227
                                   have q229 := Tropic.X.NF.mul _ y _ (Tropic.Op.mul q6 y q56) _ _ _ q226 (Tropic.X.NF.atom q6 y) q211 q228
                                   have q232 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q3
                                     (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) y
                                     (nat_lit 1) q15))
                                   have q233 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q164 q232
                                   have q235 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q74 rfl
                                   have q236 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) y
                                     (nat_lit 1) q15)) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q3 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2)
                                     (Tropic.X.NF.setup q6))))
                                   have q237 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q235 q72 q236
                                   have q238 := Tropic.X.NF.mul _ q3 _ q224 _ _ _ (@Eq.refl (NSA.Obj.El q2) q224) (Tropic.X.NF.atom q6 q3) q211 q237
                                   have q247 := Tropic.X.D.good _ true q3 false _ _ q19 (Tropic.Op.minX q6 (|y|) q7)
                                   have q248 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q80) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6)
                                     (⟨0, 1, 0⟩) q15)
                                   have q249 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q80)
                                     (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q15))
                                   have q250 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q37 q248 q249
                                   have q251 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q15)
                                   have q252 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q101 q251
                                   have q259 := fun (q1 : (¬q4 ≤ y ^ 2 :)) => have q191 := (fun (q68 : Tropic.Promo q6 true q7 y) => have q115 := (fun (q88 : ¬Tropic.Cmp q6 q12 y q90) => have q108 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
                                     (Tropic.X.D.small _ true _ true _ _ q103 q88) q107 :); have q113 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q93 q99) q108 q112 :); have q114 := (Tropic.X.D.doneNeg _ _ _ _ _ q113
                                     (Tropic.X.NF.atom q6 y) q81 :); (Tropic.Step.promo_sign _ _ _ _ q68 q114 :) :); have q118 := (Tropic.Step.cmp_link _ q12 _ _ (Tropic.Step.promo_cmp _ _ _ _ q68) (Tropic.Step.cmp_z _ _ _ _ q117) :);
                                     have q120 := (fun (q87 : ¬Tropic.Good q6 false false q67) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q115) q118 (Tropic.Op.maxComp q6 y q89 q87) :);
                                     have q121 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q120) :); have q123 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q13 _ _ _ q92 q121) q122 :); have q132 := (fun
                                     (q86 : ¬Tropic.Promo q6 false q13 q78) => have q128 := (Tropic.X.D.plus _ _ _ _ _ _ q27 (Tropic.X.D.lack _ _ _ _ _ q84 q86) q127 :); have q130 := (Tropic.X.D.doneNeg _ _ _ _ _
                                     (Tropic.X.D.plus _ _ _ _ _ _ q123 q128 q129) q35 q38 :); have q131 := (@Iff.mpr _ (Tropic.Good q6 true true q13) (Tropic.Op.leSub q6 (|y|) q7) q130 :); (Iff.mp (Iff.refl (¬|y| ≤ clip)) k q131 :) :);
                                     have q133 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q132) :); have q151 := (fun (q149 : ¬Tropic.Good q6 true false y) => Tropic.Step.promo_sign _ _ _ _ q68
                                     (Tropic.Step.sign_cover _ _ q149) :); have q152 := (Tropic.Step.prod_sign _ _ q78 q147 rfl _ true (Classical.byContradiction q151) (Tropic.Step.sign_cover _ _ q133) :);
                                     have q156 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q135 true _ _ q148 q152) q155 :); have q171 := (fun (q69 : Tropic.Good q6 true false q3) =>
                                     have q134 := (Tropic.Step.prod_sign _ _ q78 q79 rfl _ true q69 (Tropic.Step.sign_cover _ _ q133) :); have q139 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q135 true _ _ q85 q134) q138 :);
                                     have q169 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q139 q156 q159) q165 q168 :); have q170 := (@Iff.mpr _ (Tropic.Good q6 true true q135) (Tropic.Op.leSub q6 q4 (y ^ 2 :)) q169 :);
                                     (q1 q170 :) :); have q172 := (Tropic.X.D.good q6 true q7 true q3 q58 (Tropic.X.NF.atom q6 q3) (Tropic.Step.sign_cover _ _ q171) :); have q176 := (fun (q174 : Tropic.Promo q6 true y q3) =>
                                     Tropic.Step.promo_sign _ _ _ _ q174 (Tropic.Step.sign_cover _ _ q171) :); have q177 := (Tropic.X.D.lack q6 y true q3 q58 (Tropic.X.NF.atom q6 q3) q176 :); have q184 := (fun
                                     (q173 : ¬Tropic.Cmp q6 q12 y q14) => have q178 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q19 q173) q22 :); have q181 := (Tropic.X.D.plus _ _ _ _ _ _
                                     (Tropic.X.D.negate _ _ _ _ _ q177 q28) q178 q180 :); have q183 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q93 q181 q182) (Tropic.X.NF.atom q6 y) q81 :);
                                     (Tropic.Step.promo_sign _ _ _ _ q68 q183 :) :); have q185 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q184) q118 :); have q186 := (Tropic.Step.of_zero _ _ true
                                     (Tropic.Op.minComp _ _ _ q185) :); have q187 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q7 _ _ _ q26 q186) q47 :); have q188 := (Tropic.X.D.plus _ _ _ _ _ _
                                     (Tropic.X.D.negate _ _ _ _ _ q172 q28) q187 q51 :); have q189 := (Tropic.X.D.doneNeg _ _ _ _ _ q188 (Tropic.X.NF.atom q6 q7) q32 :); (@Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6
                                     (Tropic.Step.zero q6) q7) (@And.left _ _ (@Q_large _)) q189 :) :); have q192 := (Tropic.X.D.lack q6 q7 true y (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q80)
                                     (Tropic.X.NF.atom q6 y) q191 :); have q205 := (fun (q66 : ¬Tropic.Cmp q6 q12 q7 q67) => have q197 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q92 q66) q122 :);
                                     have q202 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q192 q101) (Tropic.X.D.plus _ _ _ _ _ _ q197 q196 q200) q201 :); have q203 := (Tropic.X.D.doneNeg _ _ _ _ _ q202
                                     (Tropic.X.NF.atom q6 q7) q32 :); (@Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q7) (@And.left _ _ (@Q_large _)) q203 :) :);
                                     have q206 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q205) (Tropic.Step.cmp_z _ _ _ _ q117) :); have q207 := (Tropic.Step.of_zero _ q90 true (Tropic.Op.maxComp q6 y q89 q206) :);
                                     have q209 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q14 _ _ _ q103 q207) q208 :); have q219 := (fun (q55 : ¬Tropic.Promo q6 false q14 q56) => have q215 := (Tropic.X.D.plus _ _ _ _ _ _ q209
                                     (Tropic.X.D.lack _ _ _ _ _ q211 q55) q214 :); have q217 := (Tropic.Step.prod_sign _ _ _ q64 rfl _ _ (Classical.byContradiction q63) (Tropic.X.D.doneNeg _ _ _ _ _ q215 q19 q216) :);
                                     (Tropic.Step.prod_nz q6 q3 q14 q64 (@Eq.refl (NSA.Obj.El q2) q64) q54 q45 (Tropic.Step.sign_zero _ _ q65 q217) :) :); have q220 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q219) :);
                                     have q223 := (fun (q221 : ¬Tropic.Good q6 true false q135) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub q6 q4 (y ^ 2 :)) (@Tropic.Step.sign_cover q6 q135 q221)) :);
                                     have q225 := (Tropic.X.D.good _ _ q224 _ _ _ q165 (Classical.byContradiction q223) :); have q230 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q219) :);
                                     have q239 := (Tropic.Step.prod_sign _ _ q56 q224 rfl _ true (Classical.byContradiction q63) (Tropic.Step.sign_cover _ _ q230) :); have q242 := (fun (q9 : ¬Tropic.Good q6 true false y) =>
                                     have q231 := (Tropic.Step.prod_sign q6 y q56 (Tropic.Op.mul q6 y q56) rfl true true (Tropic.Step.sign_cover _ _ q9) (Tropic.Step.sign_cover _ _ q230) :); have q234 := (Tropic.X.D.plus _ _ _ _ _ _ q225
                                     (Tropic.X.D.good _ _ q224 false _ _ q229 q231) q233 :); have q240 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q234 q238) q239 :); (Tropic.Step.prod_nz q6 q3 q56 q224 (@Eq.refl
                                     (NSA.Obj.El q2) q224) q54 (Tropic.Step.cmp_link _ q12 _ _ q220 q45) q240 :) :); have q244 := (fun (q8 : Tropic.Promo q6 false q3 y) => Tropic.Step.promo_sign _ _ _ _ q8
                                     (Classical.byContradiction q242) :); have q245 := (Tropic.X.D.lack q6 q3 false y (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q80) (Tropic.X.NF.atom q6 y) q244 :);
                                     have q246 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q6 _ q3 _ q90 _ q103 q207) q208 :); have q253 := (Tropic.X.D.plus _ _ _ _ _ _ q245 (Tropic.X.D.plus _ _ _ _ _ _ q246 q247 q250) q252 :);
                                     have q254 := (Tropic.X.D.doneNeg _ _ _ _ _ q253 (Tropic.X.NF.atom q6 q3) q16 :); have q255 := (Tropic.X.D.good q6 true q7 true q3 q58 (Tropic.X.NF.atom q6 q3) q254 :);
                                     have q256 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q255 q28) q48 q51 :); have q257 := (Tropic.X.D.doneNeg _ _ _ _ _ q256 (Tropic.X.NF.atom q6 q7) q32 :);
                                     (@Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q7) (@And.left _ _ (@Q_large _)) q257 :)
                                   exact Classical.byContradiction q259)
    have m : t^2*y^2 ≤ t^2*(4 * peel clip y ^2) := by
      gcongr
      exact peel_square (by (set_option backward.isDefEq.respectTransparency false in
                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                             let q5 := Q 504000000
                             have q7 := fun (q2 : ¬Tropic.Good q4 true false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q2)
                             have q8 := fun (q1 : ¬0 ≤ clip) => q1 (Classical.byContradiction q7)
                             exact Classical.byContradiction q8)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                       have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                       let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                       let q4 := Tropic.Op.sub q3 (Q 504000000) |y|
                                                                       have q5 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => |y|) (Tropic.fork q3 2 (fun h => Q 504000000) fun h =>
                                                                         Tropic.Op.sub q3 |y| (Q 504000000)) }) 0 q4 9 rfl rfl
                                                                       have q6 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => |y|) (Tropic.fork q3 2 (fun h => Q 504000000) fun h =>
                                                                         Tropic.Op.sub q3 |y| (Q 504000000)) }) 1 (|y|) 9 rfl rfl
                                                                       have q7 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => |y|) (Tropic.fork q3 2 (fun h => Q 504000000) fun h =>
                                                                         Tropic.Op.sub q3 |y| (Q 504000000)) }) 2 (Q 504000000) 9 rfl rfl
                                                                       have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q3 (Q 504000000) (|y|))
                                                                       have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 3 _ 9 rfl rfl) _ _ q7 _ _ q6 (@Tropic.Op.subRow q3 _ _))
                                                                       have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ q9
                                                                       have q13 := fun (q11 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 |y| (Q 504000000))) => Iff.mp (Iff.refl (¬|y| ≤ clip)) k (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ _)
                                                                         (@Tropic.Step.sign_cover q3 _ q11))
                                                                       have q14 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => |y|) (Tropic.fork q3 2 (fun h => Q 504000000) fun h =>
                                                                         Tropic.Op.sub q3 |y| (Q 504000000)) }) 3 (Tropic.Op.sub q3 |y| (Q 504000000)) 9 rfl rfl
                                                                       have q15 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ q14 (Classical.byContradiction q13)
                                                                       have q16 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q10) (Tropic.Pack.spot (Nat.pow 9 3)) q15
                                                                       have q20 := fun (q1 : ¬clip ≤ |y|) => have q18 := (fun (q17 : Tropic.Good q3 true true q4) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ _) q17) :);
                                                                         (Tropic.Lin.finish q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => |y|) (Tropic.fork q3 2 (fun h => Q 504000000) fun h =>
                                                                            Tropic.Op.sub q3 |y| (Q 504000000)) }) true q4 true (Tropic.Pack.spot (Nat.pow 9 0)) (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 9 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap
                                                                            (Tropic.Pack.spot (Nat.pow 9 1)))))) (Tropic.Pack.spot (Nat.pow 9 3))) q16 0 (@Tropic.checked q3 _ _ 9 rfl rfl) q18 :)
                                                                       exact Classical.byContradiction q20))
    have z := e.trans (mul_le_of_le_one_left (by positivity) (min_le_left ..))
    have b : 0 ≤ cdf s x * (t^2*y^2) ∧ cdf s x * (t^2*y^2) ≤ t^2*y^2 := by (set_option backward.isDefEq.respectTransparency false in
                                                                            let q2 := cdf s x
                                                                            let q3 := t ^ 2 * y ^ 2
                                                                            let q4 := q2 * q3
                                                                            have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                            let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                            let q8 := Tropic.Op.sub q7 q4 q3
                                                                            let q9 := Tropic.Op.mul q7 q3 (Tropic.Op.sub q7 q2 (Tropic.Step.one q7))
                                                                            have q10 := Tropic.Step.square q7 t (t ^ 2 :) (Tropic.Op.powTwo q7 t)
                                                                            have q11 := Tropic.Step.square q7 y (y ^ 2 :) (Tropic.Op.powTwo q7 y)
                                                                            have q12 := Tropic.Step.prod_sign q7 (t ^ 2 :) (y ^ 2 :) q3 rfl false false q10 q11
                                                                            have q13 := Tropic.Step.prod_sign q7 q2 q3 q4 rfl false false (And.left (cdf_unit s x)) q12
                                                                            have q14 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))
                                                                            have q15 := @Cash.Proof.preB _ (Tropic.X.NF.setup q7) t _ _ _ 1 1 q14
                                                                            have q16 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
                                                                            have q17 := Tropic.X.NF.mul _ t t (t ^ 2 :) _ _ _ (Tropic.Op.powTwo q7 t) (Tropic.X.NF.atom q7 t) (Tropic.X.NF.atom q7 t) q16
                                                                            have q18 := @Cash.Proof.preB _ (Tropic.X.NF.setup q7) y _ _ _ 1 1 q14
                                                                            have q19 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
                                                                            have q20 := Tropic.X.NF.mul _ y y (y ^ 2 :) _ _ _ (Tropic.Op.powTwo q7 y) (Tropic.X.NF.atom q7 y) (Tropic.X.NF.atom q7 y) q19
                                                                            have q21 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) y (nat_lit 2)
                                                                              (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))
                                                                            have q22 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) t _ _ _ 2 q21
                                                                            have q23 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
                                                                            let q24 := @Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) t (nat_lit 2) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) y (nat_lit 2)
                                                                              (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))
                                                                            have q25 := Tropic.X.NF.mul q7 (t ^ 2 :) (y ^ 2 :) q3 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El
                                                                              (fixed ℝ)) (Tropic.X.NF.setup q7) t (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ))
                                                                              (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) y (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                                                              (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q24) rfl q17 q20 q23
                                                                            have q26 := @Cash.Proof.epsR (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q24
                                                                            have q27 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q26 rfl
                                                                            have q28 := @Cash.Proof.preR _ (Tropic.X.NF.setup q7) q2 _ _ _ 1 q26
                                                                            have q29 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                                                                            have q30 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q24)
                                                                              (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q2 (nat_lit 1) q24))
                                                                            have q31 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q27 q29 q30
                                                                            have q32 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)) (⟨0, 1, 0⟩)
                                                                              (⟨1, 0, 0⟩) rfl
                                                                            have q33 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩)
                                                                              (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))))
                                                                            have q34 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q32 q33
                                                                            have q35 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q2 (Tropic.Step.one q7)) (Tropic.X.NF.atom q7 q2) (Tropic.X.NF.one q7) q34
                                                                            have q36 := Tropic.X.NF.mul _ q3 _ q9 _ _ _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) q9) q25 q35 q31
                                                                            have q37 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q24
                                                                            have q38 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q2 _ _ _ 1 q37
                                                                            have q39 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
                                                                            have q40 := Tropic.X.NF.mul q7 q2 q3 q4 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                                                              (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ))
                                                                              (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q24) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                                                              (Tropic.X.NF.setup q7) q2 (nat_lit 1) q24)) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q4) (Tropic.X.NF.atom q7 q2) q25 q39
                                                                            have q41 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have q42 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩)
                                                                              (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q2 (nat_lit 1) q24))
                                                                            have q43 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q41 q42
                                                                            have q44 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q4 q3) q40 q25 q43
                                                                            have q55 := @Iff.mp (q2 ≤ 1) (Tropic.Good q7 true true (Tropic.Op.sub q7 q2 (Tropic.Step.one q7))) (Tropic.Op.leSub q7 q2 (Tropic.Step.one q7)) (And.right
                                                                              (cdf_unit s x))
                                                                            have q56 := Tropic.Step.prod_sign _ _ _ q9 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q9) false _ q12 q55
                                                                            have q59 := fun (q1 : ¬(0 ≤ q4 ∧ q4 ≤ q3)) => have q47 := (fun (q5 : ¬Tropic.Cmp q7 (Tropic.Step.two q7) q8 q9) => have q45 := (Tropic.X.D.donePos _ _ _ _
                                                                              (Tropic.X.D.small _ false _ false _ _ q36 q5) q44 :); have q46 := (@Iff.mpr _ (Tropic.Good q7 true true q8) (Tropic.Op.leSub q7 q4 q3)
                                                                              (Tropic.Step.of_zero _ _ true q45) :); (q1 (@And.intro (0 ≤ q4) _ q13 q46) :) :); have q50 := (fun (q48 : Tropic.Good q7 false false q8) =>
                                                                              have q49 := (@Iff.mpr _ (Tropic.Good q7 true true q8) (Tropic.Op.leSub q7 q4 q3) (Tropic.Step.of_zero _ _ true q48) :); (q1 (@And.intro (0 ≤ q4) _ q13 q49) :) :);
                                                                              have q53 := (fun (q51 : ¬Tropic.Good q7 true false q8) => q1 (@And.intro _ _ q13 (@Iff.mpr _ _ (Tropic.Op.leSub q7 q4 q3)
                                                                              (@Tropic.Step.sign_cover q7 q8 q51))) :); have q54 := (Tropic.X.D.good _ _ q9 _ _ _ q44 (Classical.byContradiction q53) :); have q57 := (Tropic.Step.sign_zero _ _
                                                                              (Tropic.X.D.donePos _ _ _ _ q54 q36) q56 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q50 q57 :)
                                                                            exact Classical.byContradiction q59)
    rw [abs_le] at z ⊢
    constructor <;> linarith only [m,l,z,b,show 0 ≤ t^2 * δ⁻¹ by (set_option backward.isDefEq.respectTransparency false in
                                                                  let q2 := t ^ 2
                                                                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                  let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                  have q6 := Tropic.Op.ltNot q4 (Tropic.Step.zero q4) (Q 503500000)
                                                                  have q8 := fun (q5 : ¬Tropic.Good q4 true false δ⁻¹) => @Iff.mp (0 < Q 503500000) (¬Tropic.Good q4 true true (Q 503500000)) q6 (@And.left _ _ (@Q_large _)) (@Iff.mp _ _
                                                                    (@Tropic.Step.inv_good q4 _ _ rfl _ _) (@Tropic.Step.sign_cover q4 _ q5))
                                                                  have q9 := Tropic.Step.prod_sign q4 q2 (δ⁻¹) (q2 * δ⁻¹) rfl false false (Tropic.Step.pow_even q4 t q2 1 rfl) (Classical.byContradiction q8)
                                                                  exact Classical.byContradiction (fun (q1 : ¬0 ≤ q2 * δ⁻¹) => q1 q9))]

/-- Variance expansion corresponding to one step. -/
private theorem diffuse {s t r : ℝˢ} (f : Fuel) (hs : δ⁻¹ ≤ s)
    (small : accuracy.Mod (J*t^2)) (x)
    (e : s^2 + f.val * t^2 = r^2) :
    |htail r x^2 - htail s x^2 - cdf s x * (f.val*t^2)| ≤ t^2 * δ⁻¹ := by
  let a := hsqrt f.val*t
  have eq : a^2 = f.val*t^2 := by unfold a; rw [mul_pow]; congr 1; (set_option backward.isDefEq.respectTransparency false in
                                                                    let q2 := hsqrt f.val
                                                                    let q3 := q2 ^ 2
                                                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                    let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                    let q6 := Tropic.Step.zero q5
                                                                    let q7 := max f.val 0
                                                                    have q11 := fun (q9 : Tropic.Good q5 false false f.val) => @Iff.mp (0 < f.val) (¬Tropic.Good q5 true true f.val) (Tropic.Op.ltNot q5 q6 f.val) (@And.left _ _
                                                                      (@fuel_spec f)) (Tropic.Step.of_zero q5 f.val true q9)
                                                                    let q12 := @Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))
                                                                    have q13 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q12)
                                                                    have q14 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)) _ (Tropic.Op.subRow q5 q7 q6) (Tropic.X.NF.atom q5 q7) (@Eq.refl
                                                                      (NSA.Obj.El (fixed ℝ)) q6) q13
                                                                    have q15 := Tropic.X.D.good _ true q7 false _ _ q14 (Tropic.Op.maxY q5 f.val q6)
                                                                    have q16 := Tropic.X.D.donePos _ _ _ _ q15 (Tropic.X.NF.atom q5 q7)
                                                                    let q18 := Tropic.Op.sub q5 q3 f.val
                                                                    have q19 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) f.val (nat_lit 1)
                                                                      (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                    have q20 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q12)
                                                                    have q21 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q19 q20
                                                                    have q22 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q7 f.val) (Tropic.X.NF.atom q5 q7) (Tropic.X.NF.atom q5 f.val) q21
                                                                    have q23 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))
                                                                    have q24 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q2 _ _ _ 1 1 q23
                                                                    have q25 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
                                                                    have q26 := Tropic.X.NF.mul _ q2 q2 q3 _ _ _ (Tropic.Op.powTwo q5 q2) (Tropic.X.NF.atom q5 q2) (Tropic.X.NF.atom q5 q2) q25
                                                                    have q27 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                    have q28 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre
                                                                      (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q2 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                                                                    have q29 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q27 q28
                                                                    have q30 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q3 q7) q26 (Tropic.X.NF.atom q5 q7) q29
                                                                    have q31 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 q3 q7)) (Tropic.Op.eqSub q5 q3 q7) (@And.right _ _ (@trop_hsqrt _))
                                                                    have q32 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have q33 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre
                                                                      (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) f.val (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ))
                                                                      (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q2 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                                                      (Tropic.X.NF.setup q5))))
                                                                    have q34 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El
                                                                      (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) f.val (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                                                      (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q2
                                                                      (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))))
                                                                    have q35 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q33 q32 q34
                                                                    have q37 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre
                                                                      (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q2 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                                                                    have q38 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q19 q37
                                                                    have q39 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q3 f.val) q26 (Tropic.X.NF.atom q5 f.val) q38
                                                                    have q48 := Tropic.X.D.good _ true f.val false _ _ q22 (Tropic.Op.maxX q5 f.val q6)
                                                                    have q49 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre
                                                                      (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) f.val (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                                                                    have q50 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q27 q49
                                                                    have q54 := fun (q1 : ¬q3 = f.val) => have q41 := (fun (q17 : Tropic.Good q5 false false (Tropic.Op.sub q5 q7 f.val)) => have q36 := (Tropic.X.D.plus _ _ _ _ _ _
                                                                      (Tropic.X.D.good _ _ q18 _ _ _ q22 q17) (Tropic.X.D.good _ _ q18 _ _ _ q30 q31) q35 :); have q40 := (@Iff.mpr _ (Tropic.Good q5 false false q18)
                                                                      (Tropic.Op.eqSub q5 q3 f.val) (Tropic.X.D.donePos _ _ _ _ q36 q39) :); (q1 q40 :) :); have q42 := (Tropic.Step.of_zero _ (Tropic.Op.sub q5 q7 q6) true
                                                                      (Tropic.Op.maxComp q5 f.val q6 q41) :); have q43 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q7 _ _ _ q14 q42) q32 :);
                                                                      have q44 := (Tropic.X.D.doneNeg _ _ _ _ _ q43 (Tropic.X.NF.atom q5 q7) q27 :); have q46 := (fun (q8 : Tropic.Cmp q5 (Tropic.Step.two q5) f.val q7) =>
                                                                      Tropic.Step.cmp_link _ _ _ _ q8 q11 (Tropic.Step.sign_zero _ _ q16 q44) :); have q47 := (Tropic.X.D.small q5 true f.val true q7 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ))
                                                                      (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q12) (Tropic.X.NF.atom q5 q7) q46 :); have q51 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q47 q32) q48 q50 :);
                                                                      have q52 := (Tropic.X.D.doneNeg _ _ _ _ _ q51 (Tropic.X.NF.atom q5 f.val) q19 :);
                                                                      (@Iff.mp (0 < f.val) (¬Tropic.Good q5 true true f.val) (Tropic.Op.ltNot q5 q6 f.val) (@And.left _ _ (@fuel_spec f)) q52 :)
                                                                    exact Classical.byContradiction q54)
  have pos : 0 < s := by (set_option backward.isDefEq.respectTransparency false in
                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                          have q6 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 δ⁻¹ s) (Tropic.fork q4 1 (fun h => s) fun h => δ⁻¹) }) 1 s 7 rfl rfl
                          have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 δ⁻¹ s) (Tropic.fork q4 1 (fun h => s) fun h => δ⁻¹) }) 0 (Tropic.Op.sub q4 δ⁻¹ s) 7 rfl rfl
                          have q9 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 δ⁻¹ s)) (Tropic.Op.leSub q4 (δ⁻¹) s) hs
                          have q10 := Tropic.Lin.ofGood q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 δ⁻¹ s) (Tropic.fork q4 1 (fun h => s) fun h => δ⁻¹) }) true (δ⁻¹) true (Tropic.Op.sub q4 δ⁻¹ s) (Tropic.Pack.spot
                            (Nat.pow 7 0)) q8 q9
                          have q12 := Tropic.Lin.radd _ _ _ _ q8 _ _ q6 _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) (Tropic.Op.subRow q4 (δ⁻¹) s)
                          have q13 := Tropic.Lin.ofZero q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 δ⁻¹ s) (Tropic.fork q4 1 (fun h => s) fun h => δ⁻¹) }) true (δ⁻¹) (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) q12
                          have q15 := Tropic.Op.ltNot q4 (Tropic.Step.zero q4) (Q 503500000)
                          have q17 := fun (q14 : Tropic.Good q4 true true δ⁻¹) => @Iff.mp (0 < Q 503500000) (¬Tropic.Good q4 true true (Q 503500000)) q15 (@And.left _ _ (@Q_large _)) (@Iff.mp _ _ (@Tropic.Step.inv_good q4 _ _ rfl _ _) q14)
                          have q19 := fun (q1 : ¬0 < s) => have q5 := (fun (q2 : ¬Tropic.Good q4 true true s) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ s) q2) :); have q7 := (Tropic.Lin.ofGood q4
                            ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 δ⁻¹ s) (Tropic.fork q4 1 (fun h => s) fun h => δ⁻¹) }) true (δ⁻¹) true s (Tropic.Pack.spot (Nat.pow 7 1)) q6 (Classical.byContradiction q5) :);
                            have q11 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q10 :);
                            (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 δ⁻¹ s) (Tropic.fork q4 1 (fun h => s) fun h => δ⁻¹) }) true (δ⁻¹) true (Tropic.Pack.spot (Nat.pow 7 2))
                               (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q11) 0
                               (@Tropic.checked q4 _ _ 7 rfl rfl) q17 :)
                          exact Classical.byContradiction q19)
  have step : a^2 + s^2 = r^2 := by rw [eq,add_comm,e]
  rw [← eq]
  apply le_trans (b:= std taylorC * (|a| / s) * a^2)
  · (suffices q0 : ∀ {x13 : ℝ}, (0 < x13) → ∀ (capture : ℝ), ∀ {x16 : ℝ}, ∀ {x17 : ℝ}, ((√capture * x16) ^ 2 + x13 ^ 2 = x17 ^ 2) → ∀ (x19 : ℝ), @LE.le ℝ Real.instPreorder.toLE (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _
       (tail x17 x19 ^ 2 - tail x13 x19 ^ 2 - curve x13 x19 * (√capture * x16) ^ 2)) (@HMul.hMul ℝ ℝ ℝ _ (@HMul.hMul ℝ ℝ ℝ _ taylorC (@HDiv.hDiv ℝ ℝ ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (√capture * x16)) x13))
       ((√capture * x16) ^ 2)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed ℝ
        let q16 := a ^ 2
        have q17 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 a
        have q18 := @instMulHy._proof_1 ℝ Real.instMul (hsqrt f.val) t
        have q25 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 s
        have q29 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 r
        let q39 := htail r x ^ 2
        let q40 := htail s x ^ 2
        let q41 := q39 - q40
        let q42 := cdf s x * q16
        let q43 := q41 - q42
        have q48 := fun (q36 : ShelfModel.Stage) => have q46 := (fun (q37 : ShelfModel.Sample → ℝ) (q38 : Rep q36 q43 q37) => have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q43 _ q37 (@Transfer.Prog.models_empty q36) q38 :);
          have q45 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q4 _ q44 (@Transfer.tr_std q36 Type ℝ) :); (Transfer.doneBase q36 _ q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36 Type ℝ) q46 :)
        have q49 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 (htail r x)
        have q55 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 (htail s x)
        have q73 := fun (q61 : ShelfModel.Stage) => have q71 := (fun (q62 : ShelfModel.Sample → ℝ) (q63 : Rep q61 s q62) => have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ s _ q62 (@Transfer.Prog.models_empty q61) q63 :);
          have q69 := (fun (q64 : ShelfModel.Sample → ℝ) (q65 : Rep q61 x q64) => have q67 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ x _ q64 q66 q65 :); have q68 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
          curve ρ.1.2 ρ.2) _ q4 _ q67 (@Transfer.tr_std q61 Type ℝ) :); (Transfer.doneBase q61 _ q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q61 Type ℝ) q69 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q61 Type ℝ) q71 :)
        let q87 := std taylorC * (|a| / s)
        have q88 := @instMulHy._proof_1 ℝ Real.instMul (std taylorC) (|a| / s)
        have q90 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (|a|) s
        have q91 := @internal_abs ℝ Real.linearOrder Real.instAddGroup a
        have q99 := fun (q92 : ShelfModel.Stage) => have q97 := (fun (q93 : ShelfModel.Sample → ℝ) (q94 : Rep q92 a q93) => have q95 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q93 (@Transfer.Prog.models_empty q92) q94 :);
          have q96 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q4 _ q95 (@Transfer.tr_std q92 Type ℝ) :); (Transfer.doneBase q92 _ q96 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q92 Type ℝ) q97 :)
        have q124 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q122 := (fun (q2 : ShelfModel.Sample → ℝ)
          (q3 : Rep q1 s q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ s _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q6 :); have q121 := (fun (q8 : Reidx q1)
          (q9 : ∀ (i : ShelfModel.Sample), 0 < q2 (q8.run i)) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ s _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q119 := (fun
          (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q8.stage f.val q10) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ f.val _ q10 (@Transfer.Prog.models_empty q8.stage) q11 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _
          (hsqrt._proof_1 f.val) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hsqrt f.val) _ (fun i => √(q10 i)) (@Transfer.Prog.models_empty q8.stage) q20 :); have q117 := (fun (q12 : ShelfModel.Sample → ℝ)
          (q13 : Rep q8.stage t q12) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ t _ q12 q21 q13 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ (fun i => √(q10 i) * q12 i)
          (@Transfer.Prog.models_empty q8.stage) (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q22) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q16 _ (fun i => (√(q10 i) * q12 i) ^ 2 :) (@Transfer.Prog.models_empty q8.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q23) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (s ^ 2 :) _ (fun i => q2 (q8.run i) ^ 2 :) q24 (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q26) :);
          have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q16 (s ^ 2 :)) _ q27 :); have q115 := (fun (q14 : ShelfModel.Sample → ℝ) (q15 : Rep q8.stage r q14) => have q30 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q4 _ r _ q14 (@Transfer.Prog.models_empty q8.stage) q15 :); have q31 := (Transfer.tr_eq _ _ _ _ _ _ q28 (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q30) :); have q114 := (fun (q32 : Reidx q8.stage)
          (q33 : (∀ (i : ShelfModel.Sample), (√(q10 (q32.run i)) * q12 (q32.run i)) ^ 2 + q2 (q8.run (q32.run i)) ^ 2 = q14 (q32.run i) ^ 2 :)) => have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ r _ (fun i => q14 (q32.run i))
          (@Transfer.Prog.models_empty q32.stage) (Rep.reidx q15 q32) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hsqrt f.val) _ (fun i => √(q10 (q32.run i))) (@Transfer.Prog.models_empty q32.stage)
          (@Transfer.Prog.rep_read _ _ _ _ _ q4 (hsqrt._proof_1 f.val) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ q4 _ f.val q10 q11 q32))) :);
          have q77 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ t _ (fun i => q12 (q32.run i)) q76 (Rep.reidx q13 q32) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ (fun i => √(q10 (q32.run i)) * q12 (q32.run i))
          (@Transfer.Prog.models_empty q32.stage) (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q77) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (std taylorC) _ (fun i => taylorC) (@Transfer.Prog.models_empty q32.stage)
          (@Transfer.tr_std q32.stage ℝ taylorC) :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q99) _ q78 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (|a|) _ (fun i => |√(q10
          (q32.run i)) * q12 (q32.run i)|) (@Transfer.Prog.models_empty q32.stage) (Transfer.rep_rewrite _ _ _ q91 _ _ q100) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ s _ (fun i => q2 (q8.run (q32.run i))) q101
          (Rep.reidx (Rep.reidx q3 q8) q32) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (|a| / s) _ (fun i => |√(q10 (q32.run i)) * q12 (q32.run i)| / q2 (q8.run (q32.run i))) q89
          (Transfer.Prog.rep_read _ _ _ _ _ q90 _ q102) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q87 _ (fun i => taylorC * (|√(q10 (q32.run i)) * q12 (q32.run i)| / q2 (q8.run (q32.run i))))
          (@Transfer.Prog.models_empty q32.stage) (Transfer.Prog.rep_read _ _ _ _ _ q88 _ q103) :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q16 _ (fun i => (√(q10 (q32.run i)) * q12 (q32.run i)) ^ 2 :) q104
          (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q78) :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q87 q16) _ q105 :); have q112 := (fun (q34 : ShelfModel.Sample → ℝ) (q35 : Rep q32.stage x q34) =>
          have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ x _ q34 q50 q35 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (htail._proof_1 r x) _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (htail r x) _
          (fun i => tail (q14 (q32.run i)) (q34 i)) (@Transfer.Prog.models_empty q32.stage) q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q39 _ (fun i => tail (q14 (q32.run i)) (q34 i) ^ 2 :)
          (@Transfer.Prog.models_empty q32.stage) (Transfer.Prog.rep_read _ _ _ _ _ q49 _ q53) :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (htail._proof_1 s x) _ (@Transfer.Prog.models_push _ _ _ q4 _ x _ q34
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ q4 _ s _ (Rep.reidx q3 q8) q32)) q35) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (htail s x) _
          (fun i => tail (q2 (q8.run (q32.run i))) (q34 i)) (@Transfer.Prog.models_empty q32.stage) q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q40 _ (fun i => tail (q2 (q8.run (q32.run i))) (q34 i) ^ 2 :) q54
          (Transfer.Prog.rep_read _ _ _ _ _ q55 _ q57) :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub q39 q40) _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q41 _ (fun i => tail
          (q14 (q32.run i)) (q34 i) ^ 2 - tail (q2 (q8.run (q32.run i))) (q34 i) ^ 2 :) (@Transfer.Prog.models_empty q32.stage) q59 :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q73) _
          (@Transfer.Prog.models_push _ _ _ q4 _ x _ q34 (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ q4 _ s _ (Rep.reidx q3 q8) q32)) q35) :);
          have q75 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (cdf s x) _ (fun i => curve (q2 (q8.run (q32.run i))) (q34 i)) (@Transfer.Prog.models_empty q32.stage) q74 :); have q79 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q4 _ q16 _ (fun i => (√(q10 (q32.run i)) * q12 (q32.run i)) ^ 2 :) q75 (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q78) :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul (cdf s x) q16) _ q79 :);
          have q81 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q42 _ (fun i => curve (q2 (q8.run (q32.run i))) (q34 i) * (√(q10 (q32.run i)) * q12 (q32.run i)) ^ 2 :) q60 q80 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instSubHy._proof_1 ℝ Real.instSub q41 q42) _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q43 _ (fun i => tail (q14 (q32.run i)) (q34 i) ^ 2 - tail (q2 (q8.run (q32.run i))) (q34 i) ^ 2 - curve (q2 (q8.run
          (q32.run i))) (q34 i) * (√(q10 (q32.run i)) * q12 (q32.run i)) ^ 2 :) (@Transfer.Prog.models_empty q32.stage) q82 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q48) _ q83 :);
          have q85 := (Transfer.rep_rewrite _ _ _ (@internal_abs ℝ _ _ _) _ _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (|q43|) _ (fun i => |tail (q14 (q32.run i)) (q34 i) ^ 2 - tail (q2 (q8.run (q32.run i)))
          (q34 i) ^ 2 - curve (q2 (q8.run (q32.run i))) (q34 i) * (√(q10 (q32.run i)) * q12 (q32.run i)) ^ 2| :) (@Transfer.Prog.models_empty q32.stage) q85 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (q87 * q16) _
          (fun i => taylorC * (|√(q10 (q32.run i)) * q12 (q32.run i)| / q2 (q8.run (q32.run i))) * (√(q10 (q32.run i)) * q12 (q32.run i)) ^ 2 :) q86 q106 :); have q108 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q107 :);
          have q110 := (fun (q109 : ShelfModel.Sample) => q0 (q9 (q32.run q109)) _ (q33 q109) (q34 q109) :); (Transfer.doneBase q32.stage _ (Transfer.finish _ _ q108 q110) :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q32.stage Type ℝ) q112 :) :); (Transfer.dischargeProof _ _ _ step _ q31 q114 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℝ) q115 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q8.stage Type ℝ) q117 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℝ) q119 :) :); (Transfer.dischargeProof _ _ _ pos _ q7 q121 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q122 :)
        exact Transfer.doneClose _ _ q124); clear s t r hs small x e a eq pos step; intro s pos capture t r step x); exact heat pos x _ r step
  rw [eq,←mul_assoc,mul_comm _ (t^2)]
  gcongr
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := std taylorC
   let q3 := |a| / s
   let q4 := q2 * q3
   let q5 := q4 * f.val
   let q6 := δ⁻¹
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := Q 503000000
   let q11 := Tropic.Step.zero q9
   have q13 := fun (q7 : Tropic.Good q9 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q9 true true q10) (Tropic.Op.ltNot q9 q11 q10) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q9 q10 true q7)
   let q14 := Tropic.Step.one q9
   have q15 := Tropic.Step.cmp_link q9 (Scale.v accuracy) q10 q14 (@And.right _ _ (@QS_cmp _)) q13
   let q16 := Tropic.Step.cost q9 (Scale.v accuracy)
   let q17 := Q 503500000
   let q18 := Q 505000000
   let q19 := Tropic.Op.inv q9 s
   let q20 := t ^ 2
   let q21 := f.val * q20
   let q22 := a ^ 2
   let q23 := Tropic.Op.sub q9 |a| a
   have q24 := Tropic.spot_intro q9 ({ base := 91, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q16) (Tropic.fork q9 1 (fun h => q14) fun h => Scale.v accuracy)) (Tropic.fork q9 3 (fun h => q10)
                                         (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q17))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q17) (Tropic.fork q9 7 (fun h => q18) fun h => s))
                                         (Tropic.fork q9 9 (fun h => q19) (Tropic.fork q9 10 (fun h => |a|) fun h => q3)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h => q2) (Tropic.fork q9 13 (fun h => q4) fun h =>
     f.val)) (Tropic.fork q9 15 (fun h => q5) (Tropic.fork q9 16 (fun h => q6) fun h => hnatCast J))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q20) (Tropic.fork q9 19 (fun h => hnatCast J * q20) fun h => q21)) (Tropic.fork q9 21
     (fun h => a) (Tropic.fork q9 22 (fun h => q22) fun h => q23)))) }) 4 (Tropic.Step.cost q9 q10) 91 rfl rfl
   let q25 := Tropic.Step.two q9
   let q26 := Tropic.Mag.join q9 (Tropic.Mag.join q9 q25 q10) q17
   have q27 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q9 q26)
   have q28 := Tropic.Mag.marked _ _ _ _ _ q24 (Tropic.Mag.rightMark _ _ _ _ q27)
   have q29 := Tropic.Mag.plus _ _ _ _ q28 _ (@Tropic.Mag.weak q9 _ q26 q25 q10 _ (@Tropic.spot_intro q9 _ 3 q10 91 rfl rfl) _ _ q24 (@Tropic.Step.cost_lb q9 q10) q13 (@Tropic.Mag.leftMark q9 q26 q25 q10 q27))
   have q30 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ _ _ (@Tropic.Mag.ofOne q9 _ _ (@Tropic.spot_intro q9 _ 1 q14 91 rfl rfl))) _ q29
   have q31 := Tropic.spot_intro q9 ({ base := 91, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q16) (Tropic.fork q9 1 (fun h => q14) fun h => Scale.v accuracy)) (Tropic.fork q9 3 (fun h => q10)
                                         (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q17))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q17) (Tropic.fork q9 7 (fun h => q18) fun h => s))
                                         (Tropic.fork q9 9 (fun h => q19) (Tropic.fork q9 10 (fun h => |a|) fun h => q3)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h => q2) (Tropic.fork q9 13 (fun h => q4) fun h =>
     f.val)) (Tropic.fork q9 15 (fun h => q5) (Tropic.fork q9 16 (fun h => q6) fun h => hnatCast J))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q20) (Tropic.fork q9 19 (fun h => hnatCast J * q20) fun h => q21)) (Tropic.fork q9 21
     (fun h => a) (Tropic.fork q9 22 (fun h => q22) fun h => q23)))) }) 1 q14 91 rfl rfl
   have q32 := Tropic.spot_intro q9 ({ base := 91, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q16) (Tropic.fork q9 1 (fun h => q14) fun h => Scale.v accuracy)) (Tropic.fork q9 3 (fun h => q10)
                                         (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q17))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q17) (Tropic.fork q9 7 (fun h => q18) fun h => s))
                                         (Tropic.fork q9 9 (fun h => q19) (Tropic.fork q9 10 (fun h => |a|) fun h => q3)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h => q2) (Tropic.fork q9 13 (fun h => q4) fun h =>
     f.val)) (Tropic.fork q9 15 (fun h => q5) (Tropic.fork q9 16 (fun h => q6) fun h => hnatCast J))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q20) (Tropic.fork q9 19 (fun h => hnatCast J * q20) fun h => q21)) (Tropic.fork q9 21
     (fun h => a) (Tropic.fork q9 22 (fun h => q22) fun h => q23)))) }) 3 q10 91 rfl rfl
   have q33 := @Iff.mp _ (¬Tropic.Cmp q9 q25 q10 q14) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q34 := Tropic.checked q9 ({ base := 91, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q16) (Tropic.fork q9 1 (fun h => q14) fun h => Scale.v accuracy)) (Tropic.fork q9 3 (fun h => q10)
                                      (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q17))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q17) (Tropic.fork q9 7 (fun h => q18) fun h => s))
                                      (Tropic.fork q9 9 (fun h => q19) (Tropic.fork q9 10 (fun h => |a|) fun h => q3)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h => q2) (Tropic.fork q9 13 (fun h => q4) fun h =>
     f.val)) (Tropic.fork q9 15 (fun h => q5) (Tropic.fork q9 16 (fun h => q6) fun h => hnatCast J))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q20) (Tropic.fork q9 19 (fun h => hnatCast J * q20) fun h => q21)) (Tropic.fork q9 21
     (fun h => a) (Tropic.fork q9 22 (fun h => q22) fun h => q23)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 91 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 3))))))) 91 rfl rfl
   have q35 := Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q32 q33 q15 _ q30 q34
   have q36 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 503500000 rfl
   have q37 := @Iff.mp _ (¬Tropic.Cmp q9 q10 q17 q14) (@Iff.refl _) (Q_gap q36)
   have q38 := Tropic.spot_intro q9 ({ base := 91, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q16) (Tropic.fork q9 1 (fun h => q14) fun h => Scale.v accuracy)) (Tropic.fork q9 3 (fun h => q10)
                                         (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q17))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q17) (Tropic.fork q9 7 (fun h => q18) fun h => s))
                                         (Tropic.fork q9 9 (fun h => q19) (Tropic.fork q9 10 (fun h => |a|) fun h => q3)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h => q2) (Tropic.fork q9 13 (fun h => q4) fun h =>
     f.val)) (Tropic.fork q9 15 (fun h => q5) (Tropic.fork q9 16 (fun h => q6) fun h => hnatCast J))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q20) (Tropic.fork q9 19 (fun h => hnatCast J * q20) fun h => q21)) (Tropic.fork q9 21
     (fun h => a) (Tropic.fork q9 22 (fun h => q22) fun h => q23)))) }) 5 q17 91 rfl rfl
   have q39 := Tropic.spot_intro q9 ({ base := 91, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q16) (Tropic.fork q9 1 (fun h => q14) fun h => Scale.v accuracy)) (Tropic.fork q9 3 (fun h => q10)
                                         (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q17))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q17) (Tropic.fork q9 7 (fun h => q18) fun h => s))
                                         (Tropic.fork q9 9 (fun h => q19) (Tropic.fork q9 10 (fun h => |a|) fun h => q3)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h => q2) (Tropic.fork q9 13 (fun h => q4) fun h =>
     f.val)) (Tropic.fork q9 15 (fun h => q5) (Tropic.fork q9 16 (fun h => q6) fun h => hnatCast J))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q20) (Tropic.fork q9 19 (fun h => hnatCast J * q20) fun h => q21)) (Tropic.fork q9 21
     (fun h => a) (Tropic.fork q9 22 (fun h => q22) fun h => q23)))) }) 6 (Tropic.Step.cost q9 q17) 91 rfl rfl
   have q40 := Tropic.Mag.weak _ _ _ q25 _ _ q38 _ _ q39 (Tropic.Step.cost_lb q9 q17) (Tropic.Step.cmp_z _ _ _ _ q37) (Tropic.Mag.leftMark _ _ _ _ q27)
   have q41 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 _ q26 q17 _ (@Tropic.spot_intro q9 _ 6 _ 91 rfl rfl) (@Tropic.Mag.rightMark q9 q26 _ q17 (Tropic.Mag.rootMark q9 q26))) _ q40
   have q42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ q26 _ (@Tropic.Mag.ofOne q9 _ _ q31)) _ q41
   have q43 := Tropic.checked q9 ({ base := 91, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q16) (Tropic.fork q9 1 (fun h => q14) fun h => Scale.v accuracy)) (Tropic.fork q9 3 (fun h => q10)
                                      (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q17))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q17) (Tropic.fork q9 7 (fun h => q18) fun h => s))
                                      (Tropic.fork q9 9 (fun h => q19) (Tropic.fork q9 10 (fun h => |a|) fun h => q3)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h => q2) (Tropic.fork q9 13 (fun h => q4) fun h =>
     f.val)) (Tropic.fork q9 15 (fun h => q5) (Tropic.fork q9 16 (fun h => q6) fun h => hnatCast J))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q20) (Tropic.fork q9 19 (fun h => hnatCast J * q20) fun h => q21)) (Tropic.fork q9 21
     (fun h => a) (Tropic.fork q9 22 (fun h => q22) fun h => q23)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 91 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 5))))))) 91 rfl rfl
   have q44 := Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q38 q37 q15 _ q42 q43
   have q45 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q9 _ q26 _ (@Tropic.Mag.negUnit q9 _ _ (@Tropic.Mag.ofOne q9 _ _ q31))) 5
   have q50 := fun (q46 : Tropic.Good q9 false false s) => have q47 := (Iff.mpr (Tropic.Step.inv_good q9 s q19 rfl false false) q46 :); have q48 := (Iff.mp (Tropic.Step.inv_good q9 s q19 rfl true true) (Tropic.Step.of_zero _ _ true q47) :);
     (@Iff.mp (0 < s) (¬Tropic.Good q9 true true s) (Tropic.Op.ltNot q9 q11 s) pos q48 :)
   have q51 := Tropic.spot_intro q9 ({ base := 91, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q16) (Tropic.fork q9 1 (fun h => q14) fun h => Scale.v accuracy)) (Tropic.fork q9 3 (fun h => q10)
                                         (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q17))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q17) (Tropic.fork q9 7 (fun h => q18) fun h => s))
                                         (Tropic.fork q9 9 (fun h => q19) (Tropic.fork q9 10 (fun h => |a|) fun h => q3)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h => q2) (Tropic.fork q9 13 (fun h => q4) fun h =>
     f.val)) (Tropic.fork q9 15 (fun h => q5) (Tropic.fork q9 16 (fun h => q6) fun h => hnatCast J))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q20) (Tropic.fork q9 19 (fun h => hnatCast J * q20) fun h => q21)) (Tropic.fork q9 21
     (fun h => a) (Tropic.fork q9 22 (fun h => q22) fun h => q23)))) }) 8 s 91 rfl rfl
   have q52 := Tropic.spot_intro q9 ({ base := 91, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q16) (Tropic.fork q9 1 (fun h => q14) fun h => Scale.v accuracy)) (Tropic.fork q9 3 (fun h => q10)
                                         (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q17))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q17) (Tropic.fork q9 7 (fun h => q18) fun h => s))
                                         (Tropic.fork q9 9 (fun h => q19) (Tropic.fork q9 10 (fun h => |a|) fun h => q3)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h => q2) (Tropic.fork q9 13 (fun h => q4) fun h =>
     f.val)) (Tropic.fork q9 15 (fun h => q5) (Tropic.fork q9 16 (fun h => q6) fun h => hnatCast J))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q20) (Tropic.fork q9 19 (fun h => hnatCast J * q20) fun h => q21)) (Tropic.fork q9 21
     (fun h => a) (Tropic.fork q9 22 (fun h => q22) fun h => q23)))) }) 9 q19 91 rfl rfl
   have q53 := Tropic.Mag.ofInv _ _ _ _ q51 _ _ q52 (@Eq.refl (Hy ℝ) q19) q50
   have q54 := Tropic.Mag.ofUnit _ _ q26 _ (Tropic.Mag.negUnit _ _ _ q53)
   have q55 := Tropic.Mag.plus _ _ _ _ q45 _ (Tropic.Mag.times _ _ _ _ q54 2)
   let q58 := Tropic.Op.sub q9 q5 q6
   have q59 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
   have q60 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) (|a|) _ _ _ 1 q59
   have q61 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
   have q62 := Tropic.X.NF.mul _ _ _ _ _ _ _ (Tropic.Op.divRow q9 (|a|) s) (Tropic.X.NF.atom q9 (|a|)) (Tropic.X.NF.atom q9 q19) q61
   let q63 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (|a|) (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
   let q64 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q2 (nat_lit 1) q63)
   have q65 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) q63
   have q66 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) q2 _ _ _ 1 q65
   have q67 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q66 rfl
   have q68 := Tropic.X.NF.mul q9 q2 q3 q4 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q63) q64 (@Eq.refl (Hy ℝ) q4) (Tropic.X.NF.atom q9 q2) q62 q67
   have q69 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) f.val (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
   have q70 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) q19 _ _ _ 1 q69
   have q71 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) (|a|) _ _ _ 1 q70
   have q72 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) q2 _ _ _ 1 q71
   have q73 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q72 rfl
   let q74 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q2 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (|a|) (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q9) q19 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) f.val (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))))
   have q75 := Tropic.X.NF.mul q9 q4 f.val q5 q64 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) f.val (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))) q74 rfl q68
     (Tropic.X.NF.atom q9 f.val) q73
   have q76 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q2 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (|a|) (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q19
     (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) f.val (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q80 := fun (q78 : ¬Tropic.Good q9 true false q6) => @Iff.mp (0 < q17) (¬Tropic.Good q9 true true q17) (Tropic.Op.ltNot q9 q11 q17) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _ (@Tropic.Step.inv_good q9 q17 q6 rfl _ _)
     (@Tropic.Step.sign_cover q9 q6 q78))
   let q81 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
   have q82 := Tropic.X.D.good _ _ q58 _ _ (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q81) (Tropic.X.NF.atom q9 q6) (Classical.byContradiction q80)
   have q83 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q2 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (|a|)
     (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q19 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) f.val (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))))) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q81)
   have q84 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q81 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q85 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q74
   have q86 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q84 q85
   have q87 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q5 q6) q75 (Tropic.X.NF.atom q9 q6) q86
   have q88 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q81 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q89 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9))
   have q90 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q2 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (|a|) (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q19
     (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) f.val (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q91 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q90 q88 q89
   have q106 := Tropic.spot_intro q9 ({ base := 91, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q16) (Tropic.fork q9 1 (fun h => q14) fun h => Scale.v accuracy)) (Tropic.fork q9 3 (fun h => q10)
                                          (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q17))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q17) (Tropic.fork q9 7 (fun h => q18) fun h => s))
                                          (Tropic.fork q9 9 (fun h => q19) (Tropic.fork q9 10 (fun h => |a|) fun h => q3)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h => q2) (Tropic.fork q9 13 (fun h => q4) fun h =>
     f.val)) (Tropic.fork q9 15 (fun h => q5) (Tropic.fork q9 16 (fun h => q6) fun h => hnatCast J))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q20) (Tropic.fork q9 19 (fun h => hnatCast J * q20) fun h => q21)) (Tropic.fork q9 21
     (fun h => a) (Tropic.fork q9 22 (fun h => q22) fun h => q23)))) }) 12 q2 91 rfl rfl
   have q107 := Tropic.spot_intro q9 ({ base := 91, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q16) (Tropic.fork q9 1 (fun h => q14) fun h => Scale.v accuracy)) (Tropic.fork q9 3 (fun h => q10)
                                          (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q17))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q17) (Tropic.fork q9 7 (fun h => q18) fun h => s))
                                          (Tropic.fork q9 9 (fun h => q19) (Tropic.fork q9 10 (fun h => |a|) fun h => q3)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h => q2) (Tropic.fork q9 13 (fun h => q4) fun h =>
     f.val)) (Tropic.fork q9 15 (fun h => q5) (Tropic.fork q9 16 (fun h => q6) fun h => hnatCast J))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q20) (Tropic.fork q9 19 (fun h => hnatCast J * q20) fun h => q21)) (Tropic.fork q9 21
     (fun h => a) (Tropic.fork q9 22 (fun h => q22) fun h => q23)))) }) 11 q3 91 rfl rfl
   have q108 := Tropic.spot_intro q9 ({ base := 91, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q16) (Tropic.fork q9 1 (fun h => q14) fun h => Scale.v accuracy)) (Tropic.fork q9 3 (fun h => q10)
                                          (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q17))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q17) (Tropic.fork q9 7 (fun h => q18) fun h => s))
                                          (Tropic.fork q9 9 (fun h => q19) (Tropic.fork q9 10 (fun h => |a|) fun h => q3)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h => q2) (Tropic.fork q9 13 (fun h => q4) fun h =>
     f.val)) (Tropic.fork q9 15 (fun h => q5) (Tropic.fork q9 16 (fun h => q6) fun h => hnatCast J))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q20) (Tropic.fork q9 19 (fun h => hnatCast J * q20) fun h => q21)) (Tropic.fork q9 21
     (fun h => a) (Tropic.fork q9 22 (fun h => q22) fun h => q23)))) }) 13 q4 91 rfl rfl
   have q113 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q9 _ q26 _ (@Tropic.Mag.ofInv q9 _ q17 _ q38 q6 _ (@Tropic.spot_intro q9 _ 16 q6 91 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q37))) 4
   have q115 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q116 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (hnatCast J) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q9))))
   have q117 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q115 q116
   have q118 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 (hnatCast J) q18) (Tropic.X.NF.atom q9 (hnatCast J)) (Tropic.X.NF.atom q9 q18) q117
   have q119 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q9 _ q18) (@QN_cast _))
   have q120 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (hnatCast J) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q122 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (hnatCast J) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q123 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
   have q124 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q122 q123
   have q128 := fun (q114 : ¬Tropic.Cmp q9 q25 q18 (hnatCast J)) => have q121 := (Tropic.X.D.small q9 true q18 true (hnatCast J) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9)
     (hnatCast J) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))) (Tropic.X.NF.atom q9 (hnatCast J)) q114 :); have q125 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q121 q120)
     (Tropic.X.D.good _ _ q18 _ _ _ q118 q119) q124 :); have q126 := (Tropic.X.D.doneNeg _ _ _ _ _ q125 (Tropic.X.NF.atom q9 q18) q115 :);
     (@Iff.mp (0 < q18) (¬Tropic.Good q9 true true q18) (Tropic.Op.ltNot q9 q11 q18) (@And.left _ _ (@Q_large _)) q126 :)
   have q129 := @Nat.le_of_ble_eq_true (Nat.succ 503500000) 505000000 rfl
   have q130 := @Iff.mp _ (¬Tropic.Cmp q9 q17 q18 q14) (@Iff.refl _) (Q_gap q129)
   have q131 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q128) (Tropic.Step.cmp_z _ _ _ _ q130)
   have q143 := Tropic.Step.square q9 a q22 (Tropic.Op.powTwo q9 a)
   have q144 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
   have q145 := @Cash.Proof.preB _ (Tropic.X.NF.setup q9) t _ _ _ 1 1 q144
   have q146 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q145 rfl
   have q147 := Tropic.X.NF.mul _ t t q20 _ _ _ (Tropic.Op.powTwo q9 t) (Tropic.X.NF.atom q9 t) (Tropic.X.NF.atom q9 t) q146
   let q148 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) t (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
   have q149 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) q148
   have q150 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) f.val _ _ _ 1 q149
   have q151 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q150 rfl
   let q152 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) f.val (nat_lit 1) q148)
   have q153 := Tropic.X.NF.mul q9 f.val q20 q21 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) f.val (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q148) q152 rfl (Tropic.X.NF.atom q9 f.val) q147 q151
   have q155 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) f.val (nat_lit 1) q148) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q156 := @Cash.Proof.preB _ (Tropic.X.NF.setup q9) a _ _ _ 1 1 q144
   have q157 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q156 rfl
   have q158 := Tropic.X.NF.mul _ a a q22 _ _ _ (Tropic.Op.powTwo q9 a) (Tropic.X.NF.atom q9 a) (Tropic.X.NF.atom q9 a) q157
   have q159 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) f.val (nat_lit 1) q148) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q160 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) a (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
   have q161 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q159 q160
   have q162 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q22 q21) q158 q153 q161
   have q163 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q9 q22 q21) eq)
   have q164 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) a (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q165 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q164 q159 q89
   have q166 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q22 _ _ _ q162 q163) q165
   have q167 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) a (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
   have q168 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q159 q167
   have q170 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) a (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q178 := Tropic.spot_intro q9 ({ base := 91, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q16) (Tropic.fork q9 1 (fun h => q14) fun h => Scale.v accuracy)) (Tropic.fork q9 3 (fun h => q10)
                                          (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q17))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q17) (Tropic.fork q9 7 (fun h => q18) fun h => s))
                                          (Tropic.fork q9 9 (fun h => q19) (Tropic.fork q9 10 (fun h => |a|) fun h => q3)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h => q2) (Tropic.fork q9 13 (fun h => q4) fun h =>
     f.val)) (Tropic.fork q9 15 (fun h => q5) (Tropic.fork q9 16 (fun h => q6) fun h => hnatCast J))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q20) (Tropic.fork q9 19 (fun h => hnatCast J * q20) fun h => q21)) (Tropic.fork q9 21
     (fun h => a) (Tropic.fork q9 22 (fun h => q22) fun h => q23)))) }) 17 (hnatCast J) 91 rfl rfl
   have q179 := Tropic.spot_intro q9 ({ base := 91, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q16) (Tropic.fork q9 1 (fun h => q14) fun h => Scale.v accuracy)) (Tropic.fork q9 3 (fun h => q10)
                                          (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q17))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q17) (Tropic.fork q9 7 (fun h => q18) fun h => s))
                                          (Tropic.fork q9 9 (fun h => q19) (Tropic.fork q9 10 (fun h => |a|) fun h => q3)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h => q2) (Tropic.fork q9 13 (fun h => q4) fun h =>
     f.val)) (Tropic.fork q9 15 (fun h => q5) (Tropic.fork q9 16 (fun h => q6) fun h => hnatCast J))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q20) (Tropic.fork q9 19 (fun h => hnatCast J * q20) fun h => q21)) (Tropic.fork q9 21
     (fun h => a) (Tropic.fork q9 22 (fun h => q22) fun h => q23)))) }) 18 q20 91 rfl rfl
   have q180 := Tropic.spot_intro q9 ({ base := 91, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q16) (Tropic.fork q9 1 (fun h => q14) fun h => Scale.v accuracy)) (Tropic.fork q9 3 (fun h => q10)
                                          (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q17))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q17) (Tropic.fork q9 7 (fun h => q18) fun h => s))
                                          (Tropic.fork q9 9 (fun h => q19) (Tropic.fork q9 10 (fun h => |a|) fun h => q3)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h => q2) (Tropic.fork q9 13 (fun h => q4) fun h =>
     f.val)) (Tropic.fork q9 15 (fun h => q5) (Tropic.fork q9 16 (fun h => q6) fun h => hnatCast J))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q20) (Tropic.fork q9 19 (fun h => hnatCast J * q20) fun h => q21)) (Tropic.fork q9 21
     (fun h => a) (Tropic.fork q9 22 (fun h => q22) fun h => q23)))) }) 19 (hnatCast J * q20) 91 rfl rfl
   have q186 := fun (q184 : Tropic.Good q9 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q184)
   have q192 := fun (q183 : Tropic.Cmp q9 q25 q16 q14) => have q187 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 0 q16 91 rfl rfl) _ _ q31 q183 q186 (Tropic.Mag.rootMark q9 q25) :); have q188 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q9 _ q25 _ (@Tropic.Mag.negUnit q9 _ _ (@Tropic.Mag.ofOne q9 _ _ q31))) _ q187 :); have q189 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q9 _ 0 q16 91 rfl rfl) _ q188
     (@Tropic.checked q9 _ _ 91 rfl rfl) :); have q190 := (Tropic.Mag.weak _ _ _ _ _ _ q32 _ _ q31 (@And.right _ _ (@QS_cmp _)) q13 q189 :); have q191 := (Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q32 q33 q15 _ q190
     (@Tropic.checked q9 _ _ 91 rfl rfl) :); (Tropic.Mag.finish _ _ q191 :)
   have q193 := Tropic.spot_intro q9 ({ base := 91, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q16) (Tropic.fork q9 1 (fun h => q14) fun h => Scale.v accuracy)) (Tropic.fork q9 3 (fun h => q10)
                                          (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q17))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q17) (Tropic.fork q9 7 (fun h => q18) fun h => s))
                                          (Tropic.fork q9 9 (fun h => q19) (Tropic.fork q9 10 (fun h => |a|) fun h => q3)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h => q2) (Tropic.fork q9 13 (fun h => q4) fun h =>
     f.val)) (Tropic.fork q9 15 (fun h => q5) (Tropic.fork q9 16 (fun h => q6) fun h => hnatCast J))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q20) (Tropic.fork q9 19 (fun h => hnatCast J * q20) fun h => q21)) (Tropic.fork q9 21
     (fun h => a) (Tropic.fork q9 22 (fun h => q22) fun h => q23)))) }) 0 q16 91 rfl rfl
   have q194 := Tropic.spot_intro q9 ({ base := 91, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q16) (Tropic.fork q9 1 (fun h => q14) fun h => Scale.v accuracy)) (Tropic.fork q9 3 (fun h => q10)
                                          (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q17))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q17) (Tropic.fork q9 7 (fun h => q18) fun h => s))
                                          (Tropic.fork q9 9 (fun h => q19) (Tropic.fork q9 10 (fun h => |a|) fun h => q3)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h => q2) (Tropic.fork q9 13 (fun h => q4) fun h =>
     f.val)) (Tropic.fork q9 15 (fun h => q5) (Tropic.fork q9 16 (fun h => q6) fun h => hnatCast J))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q20) (Tropic.fork q9 19 (fun h => hnatCast J * q20) fun h => q21)) (Tropic.fork q9 21
     (fun h => a) (Tropic.fork q9 22 (fun h => q22) fun h => q23)))) }) 2 (Scale.v accuracy) 91 rfl rfl
   have q195 := Tropic.Mag.weak _ _ _ q25 _ _ q193 _ _ q194 (Tropic.Step.cost_ub _ _ q192) q186 (Tropic.Mag.leftMark _ _ _ _ q27)
   have q196 := Tropic.Mag.plus _ _ _ _ q195 _ (@Tropic.Mag.weak q9 _ q26 q10 _ _ q194 q14 _ q31 (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_link q9 q25 q16 _ (Tropic.Step.cost_ub _ _ q192) q186) (Tropic.Mag.rightMark _ _ _ _ q27))
   have q197 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ q26 _ (@Tropic.Mag.negUnit q9 _ _ (@Tropic.Mag.ofOne q9 _ _ q31))) _ q196
   have q198 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q9 _ 0 q16 91 rfl rfl) _ q197 (@Tropic.checked q9 _ _ 91 rfl rfl)
   have q203 := Tropic.spot_intro q9 ({ base := 91, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q16) (Tropic.fork q9 1 (fun h => q14) fun h => Scale.v accuracy)) (Tropic.fork q9 3 (fun h => q10)
                                          (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q17))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q17) (Tropic.fork q9 7 (fun h => q18) fun h => s))
                                          (Tropic.fork q9 9 (fun h => q19) (Tropic.fork q9 10 (fun h => |a|) fun h => q3)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h => q2) (Tropic.fork q9 13 (fun h => q4) fun h =>
     f.val)) (Tropic.fork q9 15 (fun h => q5) (Tropic.fork q9 16 (fun h => q6) fun h => hnatCast J))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q20) (Tropic.fork q9 19 (fun h => hnatCast J * q20) fun h => q21)) (Tropic.fork q9 21
     (fun h => a) (Tropic.fork q9 22 (fun h => q22) fun h => q23)))) }) 21 a 91 rfl rfl
   have q204 := Tropic.spot_intro q9 ({ base := 91, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q16) (Tropic.fork q9 1 (fun h => q14) fun h => Scale.v accuracy)) (Tropic.fork q9 3 (fun h => q10)
                                          (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q17))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q17) (Tropic.fork q9 7 (fun h => q18) fun h => s))
                                          (Tropic.fork q9 9 (fun h => q19) (Tropic.fork q9 10 (fun h => |a|) fun h => q3)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h => q2) (Tropic.fork q9 13 (fun h => q4) fun h =>
     f.val)) (Tropic.fork q9 15 (fun h => q5) (Tropic.fork q9 16 (fun h => q6) fun h => hnatCast J))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q20) (Tropic.fork q9 19 (fun h => hnatCast J * q20) fun h => q21)) (Tropic.fork q9 21
     (fun h => a) (Tropic.fork q9 22 (fun h => q22) fun h => q23)))) }) 22 q22 91 rfl rfl
   have q214 := fun (q212 : Tropic.Good q9 false false f.val) => @Iff.mp (0 < f.val) (¬Tropic.Good q9 true true f.val) (Tropic.Op.ltNot q9 q11 f.val) (@And.left _ _ (@fuel_spec f)) (Tropic.Step.of_zero q9 f.val true q212)
   have q215 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 14 _ 91 rfl rfl) _ _ q31 (And.left (@And.right _ _ (@fuel_spec f))) q214 q198
   have q216 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q9 _ q26 _ (@Tropic.Mag.marked q9 _ q26 q17 _ q39 (@Tropic.Mag.rightMark q9 q26 _ q17 (Tropic.Mag.rootMark q9 q26))) 4) _ (@Tropic.Mag.times q9 _ q26 _ q40 4)
   have q217 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q215 3) _ q216
   have q225 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q81)
   have q226 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q90 q225
   have q233 := fun (q231 : Tropic.Good q9 false false q6) => Tropic.Step.cmp_z _ _ _ _ q37 (@Iff.mp _ _ (@Tropic.Step.inv_good q9 q17 q6 rfl _ _) q231)
   have q234 := Tropic.spot_intro q9 ({ base := 91, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q16) (Tropic.fork q9 1 (fun h => q14) fun h => Scale.v accuracy)) (Tropic.fork q9 3 (fun h => q10)
                                          (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q17))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q17) (Tropic.fork q9 7 (fun h => q18) fun h => s))
                                          (Tropic.fork q9 9 (fun h => q19) (Tropic.fork q9 10 (fun h => |a|) fun h => q3)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h => q2) (Tropic.fork q9 13 (fun h => q4) fun h =>
     f.val)) (Tropic.fork q9 15 (fun h => q5) (Tropic.fork q9 16 (fun h => q6) fun h => hnatCast J))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q20) (Tropic.fork q9 19 (fun h => hnatCast J * q20) fun h => q21)) (Tropic.fork q9 21
     (fun h => a) (Tropic.fork q9 22 (fun h => q22) fun h => q23)))) }) 16 q6 91 rfl rfl
   have q235 := Tropic.spot_intro q9 ({ base := 91, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q16) (Tropic.fork q9 1 (fun h => q14) fun h => Scale.v accuracy)) (Tropic.fork q9 3 (fun h => q10)
                                          (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q17))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q17) (Tropic.fork q9 7 (fun h => q18) fun h => s))
                                          (Tropic.fork q9 9 (fun h => q19) (Tropic.fork q9 10 (fun h => |a|) fun h => q3)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h => q2) (Tropic.fork q9 13 (fun h => q4) fun h =>
     f.val)) (Tropic.fork q9 15 (fun h => q5) (Tropic.fork q9 16 (fun h => q6) fun h => hnatCast J))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q20) (Tropic.fork q9 19 (fun h => hnatCast J * q20) fun h => q21)) (Tropic.fork q9 21
     (fun h => a) (Tropic.fork q9 22 (fun h => q22) fun h => q23)))) }) 15 q5 91 rfl rfl
   have q239 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) s (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q240 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) s (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q241 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q81)
   have q242 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q240 q241
   have q243 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q6 s) (Tropic.X.NF.atom q9 q6) (Tropic.X.NF.atom q9 s) q242
   have q244 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 q6 s)) (Tropic.Op.leSub q9 q6 s) hs
   have q245 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q88 q240 q89
   have q246 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q6 _ _ _ q243 q244) q245
   have q247 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q81)
   have q248 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q240 q247
   have q253 := fun (q237 : ¬Tropic.Cmp q9 q25 q6 s) => have q238 := (Tropic.X.D.small q9 true q6 true s (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) s (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))) (Tropic.X.NF.atom q9 s) q237 :); have q249 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q238 q239) q246 q248 :); have q250 := (Tropic.X.D.doneNeg _ _ _ _ _ q249
     (Tropic.X.NF.atom q9 q6) q84 :); have q251 := (Iff.mp (Tropic.Step.inv_good q9 q17 q6 rfl true true) q250 :); (@Iff.mp (0 < q17) (¬Tropic.Good q9 true true q17) (Tropic.Op.ltNot q9 q11 q17) (@And.left _ _ (@Q_large _)) q251 :)
   have q254 := Tropic.Mag.weak _ _ _ _ _ _ q234 _ _ q51 (Classical.byContradiction q253) q233 (Tropic.Mag.leftMark _ _ _ _ q27)
   let q261 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) a (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
   have q263 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) a (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q264 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) a (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q265 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (|a|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
   have q266 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q264 q265
   have q267 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 (|a|) a) (Tropic.X.NF.atom q9 (|a|)) (Tropic.X.NF.atom q9 a) q266
   have q268 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (|a|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q269 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q268 q264 q89
   have q271 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (|a|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
   have q272 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q264 q271
   have q274 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (|a|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q280 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) a (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
   have q281 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q280 rfl
   have q282 := Tropic.X.NF.sub _ q11 _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) _ _ (Tropic.Op.negRow q9 a) rfl (Tropic.X.NF.atom q9 a) q264
   have q283 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q263 q265
   have q284 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 (|a|) (Tropic.Op.neg q9 a)) (Tropic.X.NF.atom q9 (|a|)) q282 q283
   have q287 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q268 q263 q89
   have q289 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) a (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q290 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (|a|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))) q261
   have q291 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q289 q290
   have q293 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q274 q263 q89
   have q311 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q9 _ q26 _ (@Tropic.Mag.marked q9 _ q26 q17 _ q39 (@Tropic.Mag.rightMark q9 q26 _ q17 (Tropic.Mag.rootMark q9 q26))) 4) _ (@Tropic.Mag.plus q9 _ q26 _
     (@Tropic.Mag.times q9 _ q26 _ q40 4) _ (@Tropic.Mag.weak q9 _ q26 q25 q18 _ (@Tropic.spot_intro q9 _ 7 q18 91 rfl rfl) _ _ q178 (Classical.byContradiction q128) (Tropic.Step.cmp_z _ _ _ _ q130) (Tropic.Mag.leftMark _ _ _ _ q27)))
   have q313 := Tropic.spot_intro q9 ({ base := 91, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q16) (Tropic.fork q9 1 (fun h => q14) fun h => Scale.v accuracy)) (Tropic.fork q9 3 (fun h => q10)
                                          (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q17))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q17) (Tropic.fork q9 7 (fun h => q18) fun h => s))
                                          (Tropic.fork q9 9 (fun h => q19) (Tropic.fork q9 10 (fun h => |a|) fun h => q3)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h => q2) (Tropic.fork q9 13 (fun h => q4) fun h =>
     f.val)) (Tropic.fork q9 15 (fun h => q5) (Tropic.fork q9 16 (fun h => q6) fun h => hnatCast J))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q20) (Tropic.fork q9 19 (fun h => hnatCast J * q20) fun h => q21)) (Tropic.fork q9 21
     (fun h => a) (Tropic.fork q9 22 (fun h => q22) fun h => q23)))) }) 10 (|a|) 91 rfl rfl
   have q314 := Tropic.spot_intro q9 ({ base := 91, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q16) (Tropic.fork q9 1 (fun h => q14) fun h => Scale.v accuracy)) (Tropic.fork q9 3 (fun h => q10)
                                          (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q17))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q17) (Tropic.fork q9 7 (fun h => q18) fun h => s))
                                          (Tropic.fork q9 9 (fun h => q19) (Tropic.fork q9 10 (fun h => |a|) fun h => q3)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h => q2) (Tropic.fork q9 13 (fun h => q4) fun h =>
     f.val)) (Tropic.fork q9 15 (fun h => q5) (Tropic.fork q9 16 (fun h => q6) fun h => hnatCast J))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q20) (Tropic.fork q9 19 (fun h => hnatCast J * q20) fun h => q21)) (Tropic.fork q9 21
     (fun h => a) (Tropic.fork q9 22 (fun h => q22) fun h => q23)))) }) 23 q23 91 rfl rfl
   have q320 := Tropic.spot_intro q9 ({ base := 91, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q16) (Tropic.fork q9 1 (fun h => q14) fun h => Scale.v accuracy)) (Tropic.fork q9 3 (fun h => q10)
                                          (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q17))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q17) (Tropic.fork q9 7 (fun h => q18) fun h => s))
                                          (Tropic.fork q9 9 (fun h => q19) (Tropic.fork q9 10 (fun h => |a|) fun h => q3)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h => q2) (Tropic.fork q9 13 (fun h => q4) fun h =>
     f.val)) (Tropic.fork q9 15 (fun h => q5) (Tropic.fork q9 16 (fun h => q6) fun h => hnatCast J))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q20) (Tropic.fork q9 19 (fun h => hnatCast J * q20) fun h => q21)) (Tropic.fork q9 21
     (fun h => a) (Tropic.fork q9 22 (fun h => q22) fun h => q23)))) }) 7 q18 91 rfl rfl
   have q321 := Tropic.checked q9 ({ base := 91, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q16) (Tropic.fork q9 1 (fun h => q14) fun h => Scale.v accuracy)) (Tropic.fork q9 3 (fun h => q10)
                                       (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q17))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q17) (Tropic.fork q9 7 (fun h => q18) fun h => s))
                                       (Tropic.fork q9 9 (fun h => q19) (Tropic.fork q9 10 (fun h => |a|) fun h => q3)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h => q2) (Tropic.fork q9 13 (fun h => q4) fun h =>
     f.val)) (Tropic.fork q9 15 (fun h => q5) (Tropic.fork q9 16 (fun h => q6) fun h => hnatCast J))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q20) (Tropic.fork q9 19 (fun h => hnatCast J * q20) fun h => q21)) (Tropic.fork q9 21
     (fun h => a) (Tropic.fork q9 22 (fun h => q22) fun h => q23)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 1))) 5) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 8)) (Tropic.Pack.spot
     (Nat.pow 91 9)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 10)) (Tropic.Pack.spot (Nat.pow 91 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 11)))) 2)
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 12)) (Tropic.Pack.spot (Nat.pow 91 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 13)))) 2) (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 13)) (Tropic.Pack.spot (Nat.pow 91 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 15)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 5)) (Tropic.Pack.spot (Nat.pow 91 16))) 4) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 17)) (Tropic.Pack.spot (Nat.pow 91 18))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 91 19)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 19)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 91 14)) (Tropic.Pack.spot (Nat.pow 91 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 20)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 21)) (Tropic.Pack.spot (Nat.pow 91 21)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 22))))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 1)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 91 12)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 14)))) 3)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 91 6))) 4) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 5)))) 4) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 17))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 7))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 10)))) 2)
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 22))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 15)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 91 16)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 16)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 91 21)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 23)))) 2))))))) 91 rfl rfl
   have q324 := fun (q1 : ¬q5 ≤ q6) => have q94 := (fun (q57 : ¬Tropic.Promo q9 true q58 q5) => have q77 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q9 q58 true q5 q74 q75 q57) q76 :); have q92 := (Tropic.X.D.doneNeg _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q77 q82 q83) q87 q91 :); have q93 := (@Iff.mpr _ (Tropic.Good q9 true true q58) (Tropic.Op.leSub q9 q5 q6) q92 :); (q1 q93 :) :); have q95 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q94) :); have q98 := (fun (q96 : Tropic.Good q9 false false q58) => have q97 := (@Iff.mpr _ (Tropic.Good q9 true true q58) (Tropic.Op.leSub q9 q5 q6) (Tropic.Step.of_zero _ _ true q96) :); (q1 q97 :) :);
     have q100 := (fun (q56 : Tropic.Good q9 false false q3) => have q99 := (Tropic.Step.prod_left q9 q4 f.val q5 rfl (Tropic.Step.prod_right q9 q2 q3 q4 rfl q56) :); (Tropic.Step.cmp_link _ q25 _ _ q95 q98 q99 :) :);
     have q101 := (Tropic.Mag.ofMul _ _ _ _ (@Tropic.spot_intro q9 _ 10 _ 91 rfl rfl) _ _ q52 _ _ (@Tropic.spot_intro q9 _ 11 q3 91 rfl rfl) (Tropic.Op.divRow q9 (|a|) s) q100 :); have q102 := (Tropic.Mag.times _ _ _ _
     (Tropic.Mag.ofUnit _ _ q26 _ q101) 2 :); have q105 := (fun (q103 : Tropic.Good q9 false false q4) => Tropic.Step.cmp_link _ q25 _ _ q95 q98 (Tropic.Step.prod_left q9 q4 f.val q5 rfl q103) :);
     have q109 := (Tropic.Mag.ofMul _ _ _ _ q106 _ _ q107 _ _ q108 (@Eq.refl (Hy ℝ) q4) q105 :); have q110 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q26 _ q109) 2 :); have q111 := (Tropic.Mag.times _ _ _ _
     (@Tropic.Mag.ofUnit q9 _ q26 _ (@Tropic.Mag.ofMul q9 _ q4 _ q108 _ _ (@Tropic.spot_intro q9 _ 14 _ 91 rfl rfl) q5 _ (@Tropic.spot_intro q9 _ 15 q5 91 rfl rfl) rfl (@Tropic.Step.cmp_link q9 q25 q58 q5 q95 q98))) 2 :);
     have q112 := (Tropic.Mag.plus _ _ _ _ q102 _ (Tropic.Mag.plus _ _ _ _ q110 _ q111) :); have q142 := (fun (q139 : Tropic.Good q9 false false |a|) => have q140 := (Tropic.Step.prod_left _ _ _ _ (Tropic.Op.divRow q9 (|a|) s) q139 :);
     have q141 := (Tropic.Step.prod_left q9 q4 f.val q5 rfl (Tropic.Step.prod_right q9 q2 q3 q4 rfl q140) :); (Tropic.Step.cmp_link _ q25 _ _ q95 q98 q141 :) :); have q209 := (fun (q207 : Tropic.Good q9 false false q2) =>
     have q208 := (Tropic.Step.prod_left q9 q4 f.val q5 rfl (Tropic.Step.prod_left q9 q2 q3 q4 rfl q207) :); (Tropic.Step.cmp_link _ q25 _ _ q95 q98 q208 :) :); have q210 := (Tropic.Mag.weak _ _ _ q25 _ _ q106 _ _ q31 (@And.left _ _
     (@trop_std _)) q209 (Tropic.Mag.leftMark _ _ _ _ q27) :); have q222 := (fun (q220 : ¬Tropic.Good q9 true false q58) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub q9 q5 q6) (@Tropic.Step.sign_cover q9 q58 q220)) :);
     have q223 := (Tropic.X.D.good _ _ q6 _ _ _ q87 (Classical.byContradiction q222) :); have q230 := (fun (q219 : ¬Tropic.Cmp q9 q25 q6 q5) => have q224 := (Tropic.X.D.negate _ _ _ _ _
     (Tropic.X.D.small q9 true q6 true q5 q74 q75 q219) q76 :); have q227 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q224 q223 q226) (Tropic.X.NF.atom q9 q6) q84 :); have q228 := (Iff.mp
     (Tropic.Step.inv_good q9 q17 q6 rfl true true) q227 :); (@Iff.mp (0 < q17) (¬Tropic.Good q9 true true q17) (Tropic.Op.ltNot q9 q11 q17) (@And.left _ _ (@Q_large _)) q228 :) :); have q236 := (Tropic.Mag.weak _ _ _ _ _ _ q234 _ _ q235
     (Classical.byContradiction q230) q233 (Tropic.Mag.leftMark _ _ _ _ q27) :); have q255 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q236 2) _ (Tropic.Mag.times _ _ _ _ q254 2) :); have q260 := (fun
     (q136 : Tropic.Cmp q9 q25 |a| a) => have q173 := (fun (q138 : ¬Tropic.Cmp q9 q25 q22 q21) => have q154 := (Tropic.X.D.small q9 true q22 true q21 q152 q153 q138 :); have q169 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q154 q155) q166 q168 :); have q171 := (Tropic.Step.sign_zero _ _ q143 (Tropic.X.D.doneNeg _ _ _ _ _ q169 q158 q170) :); (Tropic.Step.prod_nz q9 a a q22 (Tropic.Op.powTwo q9 a)
     (Tropic.Step.cmp_link _ _ _ _ q136 q142) (Tropic.Step.cmp_link _ _ _ _ q136 q142) q171 :) :); have q174 := (Tropic.Step.prod_nz q9 a a q22 (Tropic.Op.powTwo q9 a) (Tropic.Step.cmp_link _ _ _ _ q136 q142)
     (Tropic.Step.cmp_link _ _ _ _ q136 q142) :); have q176 := (fun (q137 : Tropic.Good q9 false false q20) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q173) q174 (Tropic.Step.prod_right q9 f.val q20 q21 rfl q137) :);
     have q177 := (Tropic.Step.prod_nz q9 (hnatCast J) q20 (hnatCast J * q20) rfl q131 q176 :); have q181 := (Tropic.Mag.ofMul _ _ _ _ q178 _ _ q179 _ _ q180 (@Eq.refl (Hy ℝ) (hnatCast J * q20)) q177 :);
     have q182 := (Tropic.Mag.ofUnit _ _ q26 _ (Tropic.Mag.negUnit _ _ _ q181) :); have q199 := (Tropic.Mag.weak _ _ _ _ _ _ q180 _ _ q31 small q177 q198 :); have q200 := (Tropic.Mag.plus _ _ _ _ q199 _ (@Tropic.Mag.ofUnit q9 _ q26 _
     (@Tropic.Mag.ofMul q9 _ _ _ (@Tropic.spot_intro q9 _ 14 _ 91 rfl rfl) q20 _ q179 q21 _ (@Tropic.spot_intro q9 _ 20 q21 91 rfl rfl) rfl (@Tropic.Step.cmp_link q9 q25 q22 q21 (Classical.byContradiction q173) q174))) :);
     have q201 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 _ q26 _ q111 _ q113) _ (Tropic.Mag.plus _ _ _ _ q182 _ q200) :); have q202 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 _ q26 _ q55 _
     (@Tropic.Mag.plus q9 _ q26 _ q102 _ q110)) _ q201 :); have q205 := (Tropic.Mag.ofMul _ _ _ _ q203 _ _ q203 _ _ q204 (Tropic.Op.powTwo q9 a) q174 :); have q206 := (Tropic.Mag.ofUnit _ _ q26 _ (Tropic.Mag.negUnit _ _ _ q205) :);
     have q211 := (Tropic.Mag.plus _ _ _ _ q206 _ (Tropic.Mag.times _ _ _ _ q210 2) :); have q218 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 _ q26 q25 q18 _ (@Tropic.spot_intro q9 _ 7 q18 91 rfl rfl) _ _ q178
     (Classical.byContradiction q128) (Tropic.Step.cmp_z _ _ _ _ q130) (Tropic.Mag.leftMark _ _ _ _ q27)) _ (@Tropic.Mag.times q9 _ q26 _ (@Tropic.Mag.weak q9 _ q26 q25 _ _ (@Tropic.spot_intro q9 _ 10 _ 91 rfl rfl) a _ q203 q136 q142
     (Tropic.Mag.leftMark _ _ _ _ q27)) 2) :); have q256 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 _ q26 q25 q22 _ q204 q21 _ (@Tropic.spot_intro q9 _ 20 q21 91 rfl rfl) (Classical.byContradiction q173) q174
     (Tropic.Mag.leftMark _ _ _ _ q27)) _ q255 :); have q257 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q211 _ q217) _ (Tropic.Mag.plus _ _ _ _ q218 _ q256) :); have q258 := (Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _
     (@Tropic.spot_intro q9 _ 7 q18 91 rfl rfl) q130 q15 _ (Tropic.Mag.plus _ _ _ _ q202 _ q257) (@Tropic.checked q9 _ _ 91 rfl rfl) :); have q259 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q35 q44) q258 :);
     (Tropic.Mag.finish _ _ q259 :) :); have q262 := (Tropic.X.D.small q9 false (|a|) true a q261 (Tropic.X.NF.atom q9 a) q260 :); have q278 := (fun (q135 : ¬Tropic.Cmp q9 q25 |a| q23) => have q270 := (Tropic.X.D.negate _ _ _ _ _
     (Tropic.X.D.small _ false _ true _ _ q267 q135) q269 :); have q273 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q262 q263) q270 q272 :); have q275 := (Tropic.X.D.doneNeg _ _ _ _ _ q273 (Tropic.X.NF.atom q9
     (|a|)) q274 :); have q276 := (Tropic.Step.prod_left _ _ _ _ (Tropic.Op.divRow q9 (|a|) s) q275 :); have q277 := (Tropic.Step.prod_left q9 q4 f.val q5 rfl (Tropic.Step.prod_right q9 q2 q3 q4 rfl q276) :);
     (Tropic.Step.cmp_link _ q25 _ _ q95 q98 q277 :) :); have q285 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q278) q142 :); have q286 := (Tropic.Step.of_zero _ (Tropic.Op.sub q9 |a| (Tropic.Op.neg q9 a)) true
     (Tropic.Op.maxComp q9 a (Tropic.Op.neg q9 a) q285) :); have q288 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q23 _ _ _ q284 q286) q287 :); have q296 := (fun (q134 : ¬Tropic.Promo q9 false q23 a) =>
     have q279 := (Tropic.X.D.lack q9 q23 false a q261 (Tropic.X.NF.atom q9 a) q134 :); have q292 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q279 q281) q288 q291 :); have q294 := (Tropic.Step.sign_zero _ q23
     (Tropic.Op.maxX q9 a (Tropic.Op.neg q9 a)) (Tropic.X.D.doneNeg _ _ _ _ _ q292 q267 q293) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q278) q142 q294 :) :); have q297 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q296) :); have q300 := (fun (q133 : ¬Tropic.Cmp q9 q25 q22 q21) => have q298 := (Tropic.X.D.doneNeg _ _ _ _ _ (@Tropic.X.D.plus q9 _ q22 _ _ _ (@Tropic.X.D.negate q9 _ q22 q152 _
     (@Tropic.X.D.small q9 _ q22 _ q21 q152 q153 q133) q155) q166 q168) q158 q170 :); (Tropic.Step.prod_nz q9 a a q22 (Tropic.Op.powTwo q9 a) (Tropic.Step.cmp_link _ q25 _ _ q297 q285) (Tropic.Step.cmp_link _ q25 _ _ q297 q285)
     (Tropic.Step.sign_zero _ _ q143 q298) :) :); have q301 := (Tropic.Step.prod_nz q9 a a q22 (Tropic.Op.powTwo q9 a) (Tropic.Step.cmp_link _ q25 _ _ q297 q285) (Tropic.Step.cmp_link _ q25 _ _ q297 q285) :); have q303 := (fun
     (q132 : Tropic.Good q9 false false q20) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q300) q301 (Tropic.Step.prod_right q9 f.val q20 q21 rfl q132) :); have q304 := (Tropic.Step.prod_nz q9 (hnatCast J) q20
     (hnatCast J * q20) rfl q131 q303 :); have q305 := (Tropic.Mag.ofMul _ _ _ _ q178 _ _ q179 _ _ q180 (@Eq.refl (Hy ℝ) (hnatCast J * q20)) q304 :); have q306 := (Tropic.Mag.ofUnit _ _ q26 _ (Tropic.Mag.negUnit _ _ _ q305) :);
     have q307 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ q26 _ (@Tropic.Mag.ofMul q9 _ _ _ (@Tropic.spot_intro q9 _ 14 _ 91 rfl rfl) q20 _ q179 q21 _ (@Tropic.spot_intro q9 _ 20 q21 91 rfl rfl) rfl
     (@Tropic.Step.cmp_link q9 q25 q22 q21 (Classical.byContradiction q300) q301))) _ (@Tropic.Mag.ofUnit q9 _ q26 _ (@Tropic.Mag.negUnit q9 _ _ (@Tropic.Mag.ofMul q9 _ a _ q203 a _ q203 q22 _ q204 (Tropic.Op.powTwo q9 a) q301))) :);
     have q308 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 _ q26 _ _ _ q180 q14 _ q31 small q304 q198) _ q307 :); have q309 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q113 _ q306) _ q308 :);
     have q310 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q55 _ q112) _ q309 :); have q312 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 _ q26 _ (Tropic.Mag.times _ _ _ _ q210 2) _ (Tropic.Mag.times _ _ _ _ q215 3)) _ q311 :);
     have q315 := (Tropic.Mag.weak _ _ _ _ _ _ q313 _ _ q314 (Classical.byContradiction q278) q142 (Tropic.Mag.leftMark _ _ _ _ q27) :); have q316 := (Tropic.Mag.weak _ _ _ _ _ _ q204 _ _ (@Tropic.spot_intro q9 _ 20 q21 91 rfl rfl)
     (Classical.byContradiction q300) q301 (Tropic.Mag.leftMark _ _ _ _ q27) :); have q317 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q315 2) _ q316 :); have q318 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q236 2) _
     (@Tropic.Mag.plus q9 _ q26 _ (Tropic.Mag.times _ _ _ _ q254 2) _ (@Tropic.Mag.times q9 _ q26 _ (@Tropic.Mag.weak q9 _ q26 q25 q23 _ q314 a _ q203 q297 q285 (Tropic.Mag.leftMark _ _ _ _ q27)) 2)) :);
     have q319 := (Tropic.Mag.plus _ _ _ _ q312 _ (Tropic.Mag.plus _ _ _ _ q317 _ q318) :); have q322 := (Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q320 q130 q15 _ (Tropic.Mag.plus _ _ _ _ q310 _ q319) q321 :);
     have q323 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q35 q44) q322 :); (Tropic.Mag.finish _ _ q323 :)
   exact Classical.byContradiction q324)

/-- Compare actual step with Gaussian one. -/
theorem local_heat {s t r : ℝˢ} (f : Fuel) (hs : δ⁻¹ ≤ s)
    (small : accuracy.Mod (J*t^2)) (x y)
    (e : s^2 + f.val * t^2 = r^2) :
    |htail s (x+t*y)^2 - htail r x^2 - 2*t*(y*howe s x) -
        t^2 * (Deck.square y * cdf s x - f.val * cdf s x)| ≤
      t^2 * (2*δ⁻¹ + 8*peel clip y ^ 2) := by
  have a := abs_le.mp (shifted hs small x y)
  have b := abs_le.mp (diffuse f hs small x e)
  rw [abs_le]
  constructor <;> linarith

end OAI.NumberTheory.RankCircuits.XTR.Player
