-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Surf

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

def wind : ℕˢ := idx^800000000
theorem wind_cast : (wind:ℝˢ) = (idx:ℝˢ)^800000000 := by
  unfold wind; push_cast; rfl

def flex (n : ℕˢ) : ℝˢ := (n:ℝˢ)^wind

theorem flex_ge (n : ℕˢ) : (n:ℝˢ) ≤ flex n := by
  have p : 0 < wind := by (set_option backward.isDefEq.respectTransparency false in
                           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                           let q4 : (Hy ℝ) := hnatCast idx
                           let q5 := q4 ^ 800000000
                           let q6 : (Hy ℝ) := hnatCast wind
                           have q10 := Tropic.Op.aliasEq q3 (hnatCast 0) (Tropic.Step.zero q3) Cash.NSARules.nat_zero
                           have q11 := @Cash.Proof.mzr (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)))
                           have q12 := Tropic.X.NF.scale q3 (Tropic.Step.zero q3) (hnatCast 0) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q3)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q3)) 0 1 0 0 rfl q10 rfl q11
                           let q13 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))
                           have q14 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) q13)
                           have q15 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q6 (hnatCast 0)) (Tropic.X.NF.atom q3 q6) q12 q14
                           have q17 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q18 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q21 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q22 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) q13)
                           have q23 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q21 q22
                           have q24 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q6 q5) (Tropic.X.NF.atom q3 q6) (Tropic.X.NF.atom q3 q5) q23
                           have q25 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q3 q6 q5) wind_cast)
                           have q26 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                             (Tropic.X.NF.setup q3))))
                           have q27 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q18 q26
                           have q33 := fun (q1 : ¬0 < wind) => have q9 := (fun (q7 : ¬Tropic.Good q3 true true (Tropic.Op.sub q3 q6 (hnatCast 0))) => q1 (@Iff.mpr _ _ (@Tropic.X.Map.strict q3 _ _ _ _) q7) :);
                             have q16 := (Tropic.X.D.good _ _ q6 _ _ _ q15 (Classical.byContradiction q9) :); have q19 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q16 q17) (Tropic.X.NF.atom q3 q6) q18 :);
                             have q20 := (Tropic.X.D.good q3 true q5 true q6 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) q13) (Tropic.X.NF.atom q3 q6) q19 :); have q28 := (Tropic.X.D.plus _ _ _ _ _ _
                             (Tropic.X.D.negate _ _ _ _ _ q20 q17) (Tropic.X.D.good _ _ q5 _ _ _ q24 q25) q27 :); have q29 := (Tropic.X.D.doneNeg _ _ _ _ _ q28 (Tropic.X.NF.atom q3 q5) q21 :); have q30 := (Tropic.Step.sign_zero _ _
                             (Tropic.Step.pow_even q3 q4 q5 400000000 rfl) q29 :); have q31 := (@Iff.mp (Tropic.Good q3 false false q5) (Tropic.Good q3 false false q4) (Tropic.Step.pow_zero_link q3 q4 q5 799999999 rfl) q30 :);
                             (@Iff.mp (0 < q4) (¬Tropic.Good q3 true true q4) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q4) (@And.left _ _ idx_growth) (Tropic.Step.of_zero q3 q4 true q31) :)
                           exact Classical.byContradiction q33)
  unfold flex; (suffices q0 : ∀ (capture : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) capture) → ∀ (x5 : ℕ), @LE.le ℝ _ (Nat.cast x5) (Nat.cast x5 ^ capture) from (by
                   set_option backward.isDefEq.respectTransparency false in
                   have q14 := @instPowHy._proof_1 ℝ ℕ NPow.toPow (hnatCast n) wind
                   have q26 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q24 := (fun
                     (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 wind q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ wind _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :);
                     have q23 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q21 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q7.stage n q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                     (fixed ℕ) _ n _ q9 (@Transfer.Prog.models_empty q7.stage) q10 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                     (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q9 i)) (@Transfer.Prog.models_empty q7.stage) q12 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ q14 _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q13
                     (@Rep.reidx q1 _ _ _ q2 q3 q7)) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((hnatCast n ^ wind : (Hy ℝ)) :) _ ((fun i => Nat.cast (q9 i) ^ q2
                     (q7.run i) : (ShelfModel.Sample → ℝ)) :) q13 q15 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q16 :); have q19 := (fun (q18 : ShelfModel.Sample) => q0 _ (q8 q18) (q9 q18) :);
                     (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q17 q19) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℕ) q21 :) :); (Transfer.dischargeProof _ _ _ p _ q6 q23 :) :);
                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q24 :)
                   exact Transfer.doneClose _ _ q26); clear n p; intro capture p n)
  exact_mod_cast Nat.le_self_pow p.ne' n

theorem flex_one : flex 1 = 1 := by unfold flex; (suffices q0 : ∀ (capture : ℕ), @Eq ℝ (@HPow.hPow ℝ ℕ ℝ _ (@Nat.cast ℝ _ (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) capture) 1 from (by
                                                     set_option backward.isDefEq.respectTransparency false in
                                                     have q4 := @instPowHy._proof_1 ℝ ℕ NPow.toPow (hnatCast 1) wind
                                                     have q14 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 1) :);
                                                       have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast 1) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast 1) _ (fun i =>
                                                       Nat.cast 1) (@Transfer.Prog.models_empty q1) q6 :); have q12 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 wind q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                       (fixed ℕ) _ wind _ q2 q7 q3 :); have q9 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q8) (@Transfer.tr_std q1 ℝ 1) :); have q11 := (Transfer.finish _ _ q9 (fun
                                                       (q10 : ShelfModel.Sample) => q0 (q2 q10)) :); (Transfer.doneBase q1 _ q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q12 :)
                                                     exact Transfer.doneClose _ _ q14); intro capture); simp
theorem flex_zero : flex 0 = 0 := by
  have p : wind ≠ 0 := by (set_option backward.isDefEq.respectTransparency false in
                           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                           let q4 : (Hy ℝ) := hnatCast idx
                           let q5 := q4 ^ 800000000
                           let q6 : (Hy ℝ) := hnatCast wind
                           have q7 := Tropic.X.Map.eq q3 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal wind 0
                           have q11 := Tropic.Op.aliasEq q3 (hnatCast 0) (Tropic.Step.zero q3) Cash.NSARules.nat_zero
                           have q12 := @Cash.Proof.mzr (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)))
                           have q13 := Tropic.X.NF.scale q3 (Tropic.Step.zero q3) (hnatCast 0) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q3)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q3)) 0 1 0 0 rfl q11 rfl q12
                           let q14 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))
                           have q15 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) q14)
                           have q16 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q6 (hnatCast 0)) (Tropic.X.NF.atom q3 q6) q13 q15
                           have q18 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q19 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q22 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q23 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) q14)
                           have q24 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q22 q23
                           have q25 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q6 q5) (Tropic.X.NF.atom q3 q6) (Tropic.X.NF.atom q3 q5) q24
                           have q26 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q3 q6 q5) wind_cast)
                           have q27 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                             (Tropic.X.NF.setup q3))))
                           have q28 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q19 q27
                           have q34 := fun (q1 : ¬wind ≠ 0) => have q9 := (fun (q8 : ¬wind = 0) => q1 (Iff.mpr (Iff.refl (¬wind = 0)) q8) :); have q10 := (@Iff.mp _ (Tropic.Good q3 false false (Tropic.Op.sub q3 q6 (hnatCast 0))) q7
                             (Classical.byContradiction q9) :); have q17 := (Tropic.X.D.good _ _ q6 _ _ _ q16 (Tropic.Step.of_zero _ _ true q10) :); have q20 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q17 q18)
                             (Tropic.X.NF.atom q3 q6) q19 :); have q21 := (Tropic.X.D.good q3 true q5 true q6 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) q14) (Tropic.X.NF.atom q3 q6) q20 :);
                             have q29 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q21 q18) (Tropic.X.D.good _ _ q5 _ _ _ q25 q26) q28 :); have q30 := (Tropic.X.D.doneNeg _ _ _ _ _ q29 (Tropic.X.NF.atom q3 q5) q22 :);
                             have q31 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even q3 q4 q5 400000000 rfl) q30 :); have q32 := (@Iff.mp (Tropic.Good q3 false false q5) (Tropic.Good q3 false false q4)
                             (Tropic.Step.pow_zero_link q3 q4 q5 799999999 rfl) q31 :); (@Iff.mp (0 < q4) (¬Tropic.Good q3 true true q4) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q4) (@And.left _ _ idx_growth)
                                                                                           (Tropic.Step.of_zero q3 q4 true q32) :)
                           exact Classical.byContradiction q34)
  unfold flex; (suffices q0 : ∀ (capture : ℕ), (@Not (@Eq ℕ capture (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0))) → @Eq ℝ (@HPow.hPow ℝ ℕ ℝ _ (@Nat.cast ℝ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0)) capture) 0 from (by
                   set_option backward.isDefEq.respectTransparency false in
                   have q7 := @instPowHy._proof_1 ℝ ℕ NPow.toPow (hnatCast 0) wind
                   have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 wind q2) => have q4 := (Transfer.tr_eq _ _ _ _ _ _ q3 (@Transfer.tr_std q1 ℕ 0) :); have q15 := (fun (q5 : Reidx q1)
                     (q6 : ∀ (i : ShelfModel.Sample), ¬q2 (q5.run i) = 0) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q5.stage) (@Transfer.tr_std q5.stage ℕ 0) :);
                     have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast 0) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast 0) _ (fun i => Nat.cast 0)
                     (@Transfer.Prog.models_empty q5.stage) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ wind _ (fun i => q2 (q5.run i)) q10 (Rep.reidx q3 q5) :); have q12 := (Transfer.tr_eq _ _ _ _ _ _
                     (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q11) (@Transfer.tr_std q5.stage ℝ 0) :); have q14 := (Transfer.finish _ _ q12 (fun (q13 : ShelfModel.Sample) => q0 _ (q6 q13)) :); (Transfer.doneBase q5.stage _ q14 :) :);
                     (Transfer.dischargeProof _ _ _ p _ (Transfer.tr_not _ _ q4) q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :)
                   exact Transfer.doneClose _ _ q19); clear p; intro capture p); simp [p]

theorem flex_mul (m n) : flex (m*n) = flex m * flex n := by
  unfold flex; (suffices q0 : ∀ (m n capture : ℕ), HPow.hPow (α := ℝ) (Nat.cast (m * n)) capture = HPow.hPow (α := ℝ) (Nat.cast m) capture * HPow.hPow (α := ℝ) (Nat.cast n) capture from (by
                   set_option backward.isDefEq.respectTransparency false in
                   have q8 := @instPowHy._proof_1 ℝ ℕ NPow.toPow (hnatCast (m * n)) wind
                   have q16 := @instMulHy._proof_1 ℝ Real.instMul ((hnatCast m ^ wind : (Hy ℝ)) :) ((hnatCast n ^ wind : (Hy ℝ)) :)
                   have q17 := @instPowHy._proof_1 ℝ ℕ NPow.toPow (hnatCast m) wind
                   have q22 := @instPowHy._proof_1 ℝ ℕ NPow.toPow (hnatCast n) wind
                   have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q2
                     (@Transfer.Prog.models_empty q1) q3 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast m) _ q9 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast m) _
                     (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q18 :); have q34 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q9 q5 :);
                     have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat m n) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (m * n) _ (fun i => q2 i * q4 i)
                     (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (m * n)) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                     (hnatCast (m * n)) _ (fun i => Nat.cast (q2 i * q4 i)) (@Transfer.Prog.models_empty q1) q13 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 (@Transfer.Prog.models_empty q1) q5 :);
                     have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q4 i))
                     (@Transfer.Prog.models_empty q1) q24 :); have q32 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 wind q6) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ wind _ q6 q14 q7 :);
                     have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ wind _ q6 q19 q7 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((hnatCast m ^ wind : (Hy ℝ)) :) _ ((fun i => Nat.cast
                     (q2 i) ^ q6 i : (ShelfModel.Sample → ℝ)) :) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q20) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ wind _ q6 q25 q7 :);
                     have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((hnatCast n ^ wind : (Hy ℝ)) :) _ ((fun i => Nat.cast (q4 i) ^ q6 i : (ShelfModel.Sample → ℝ)) :) q21 (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q26) :);
                     have q28 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q15) (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q27) :); have q30 := (fun (q29 : ShelfModel.Sample) => q0 (q2 q29) (q4 q29) (q6 q29) :);
                     (Transfer.doneBase q1 _ (Transfer.finish _ _ q28 q30) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q34 :) :);
                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q36 :)
                   exact Transfer.doneClose _ _ q38); clear m n; intro m n capture); simp [mul_pow]

theorem flex_mono {m n} (h : m ≤ n) : flex m ≤ flex n := by
  unfold flex; (suffices q0 : ∀ {m n : ℕ}, m ≤ n → ∀ (capture : ℕ), HPow.hPow (α := ℝ) (Nat.cast m) capture ≤ HPow.hPow (α := ℝ) (Nat.cast n) capture from (by
                   set_option backward.isDefEq.respectTransparency false in
                   have q13 := @instPowHy._proof_1 ℝ ℕ NPow.toPow (hnatCast m) wind
                   have q19 := @instPowHy._proof_1 ℝ ℕ NPow.toPow (hnatCast n) wind
                   have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q2
                     (@Transfer.Prog.models_empty q1) q3 :); have q32 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q6 q5 :);
                     have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :); have q31 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) ≤ q4 (q9.run i)) => have q14 := (Transfer.Prog.models_push _
                     (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast m) _ q14 :);
                     have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast m) _ (fun i => Nat.cast (q2 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q15 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                     (fixed ℕ) _ n _ (fun i => q4 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q20 :);
                     have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q4 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q21 :); have q29 := (fun (q11 : ShelfModel.Sample → ℕ)
                     (q12 : Rep q9.stage wind q11) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ wind _ q11 q16 q12 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                     ((hnatCast m ^ wind : (Hy ℝ)) :) _ ((fun i => Nat.cast (q2 (q9.run i)) ^ q11 i : (ShelfModel.Sample → ℝ)) :) (@Transfer.Prog.models_empty q9.stage) (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q17) :);
                     have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ wind _ q11 q22 q12 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((hnatCast n ^ wind : (Hy ℝ)) :) _ ((fun i => Nat.cast (q4
                     (q9.run i)) ^ q11 i : (ShelfModel.Sample → ℝ)) :) q18 (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q23) :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q24 :); have q27 := (fun
                     (q26 : ShelfModel.Sample) => q0 (q10 q26) (q11 q26) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q25 q27) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℕ) q29 :) :);
                     (Transfer.dischargeProof _ _ _ h _ q8 q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q34 :)
                   exact Transfer.doneClose _ _ q36); clear m n h; intro m n h capture); gcongr

theorem flex_div (n : ℕˢ) : flex (n/4) * 1000000 ≤ flex n := by
  have a : 1000000 ≤ flex 4 := by
    have p : 10 ≤ wind := by (set_option backward.isDefEq.respectTransparency false in
                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                              let q6 := Tropic.Step.two q5
                              let q7 := Tropic.Step.one q5
                              have q9 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                              have q10 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) q9 rfl
                              have q11 := Tropic.X.NF.scale q5 q7 10 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨10, 0, 0⟩)
                                (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) 0 10 9 0 rfl (Tropic.Op.castRow q5 10) (Tropic.X.NF.one q5) q10
                              have q14 := fun (q3 : ¬Tropic.Cmp q5 q6 10 q7) => have q8 := (Tropic.X.D.small _ false _ false q7 _ (Tropic.X.NF.one q5) q3 :); have q12 := (Tropic.X.D.donePos _ _ _ _
                                (Tropic.X.D.scale _ _ _ _ _ _ _ _ q8 q10) q11 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 10) (Tropic.Step.of_zero _ _ true q12) :)
                              have q17 := fun (q15 : Tropic.Good q5 false false 10) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 10) (Tropic.Step.of_zero _ _ true q15)
                              have q18 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q14) q17
                              let q19 : (Hy ℝ) := hnatCast idx
                              let q20 := q19 ^ 800000000
                              have q21 := Tropic.spot_intro q5 ({ base := 3200000003, env := Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q19) fun h => q20) }) 0 q7 3200000003 rfl rfl
                              have q22 := Tropic.Mag.ofUnit _ _ q6 _ (Tropic.Mag.ofOne _ _ _ q21)
                              have q25 := fun (q23 : Tropic.Good q5 false false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q5 true true q19) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q19) (@And.left _ _ idx_growth)
                                (Tropic.Step.of_zero q5 q19 true q23)
                              have q26 := Tropic.spot_intro q5 ({ base := 3200000003, env := Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q19) fun h => q20) }) 1 q19 3200000003 rfl rfl
                              have q27 := Tropic.spot_intro q5 ({ base := 3200000003, env := Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q19) fun h => q20) }) 2 q20 3200000003 rfl rfl
                              have q28 := Tropic.Mag.ofPow _ _ _ _ q26 _ _ q27 _ (@Eq.refl (Hy ℝ) q20) q25
                              have q29 := Tropic.Mag.ofUnit _ _ q6 _ (Tropic.Mag.negUnit _ _ _ q28)
                              have q30 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q22 799999999) _ q29
                              have q31 := Tropic.Mag.strong _ _ q6 _ _ _ q21 _ _ q26 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ idx_growth))) q18
                              have q33 := Tropic.Step.pow_zero_link q5 q19 q20 799999999 rfl
                              have q35 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 9, 0⟩) (⟨1, 0, 0⟩) (⟨0, 9, 0⟩) q9 rfl
                              have q36 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q37 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast wind) (nat_lit 1) (@Cash.Proof.eps
                                (Hy ℝ) (Tropic.X.NF.setup q5))))
                              have q38 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q36 q37
                              have q39 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 (hnatCast wind) q20) (Tropic.X.NF.atom q5 (hnatCast wind)) (Tropic.X.NF.atom q5 q20) q38
                              have q40 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q20) wind_cast)
                              have q41 := Tropic.Op.subRow q5 (hnatCast 10) (hnatCast wind)
                              have q42 := Tropic.Op.aliasEq q5 (hnatCast 10) 10 (@Cash.NSARules.nat_num _ q2)
                              have q43 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) q9 rfl
                              have q44 := Tropic.X.NF.scale q5 10 (hnatCast 10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨10, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5)
                                (⟨10, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) 0 1 0 0 rfl q42 q11 q43
                              have q45 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast wind) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩)
                                (⟨1, 0, 0⟩) rfl
                              have q46 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨10, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                              have q47 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q45 q46
                              have q48 := Tropic.X.NF.sub _ _ _ _ _ _ _ q41 q44 (Tropic.X.NF.atom q5 (hnatCast wind)) q47
                              have q49 := Tropic.Op.subRow q5 (Tropic.Op.sub q5 (hnatCast 10) (hnatCast wind)) q7
                              have q50 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)) (⟨9, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) rfl
                              have q51 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨10, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf (Hy ℝ)
                                (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast wind) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                              have q52 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q50 q51
                              have q53 := Tropic.X.NF.sub _ _ _ _ _ _ _ q49 q48 (Tropic.X.NF.one q5) q52
                              have q54 := Tropic.X.Map.gap q5 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal 10 wind rfl
                              have q59 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast wind) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩)
                                (⟨0, 1, 0⟩) rfl
                              have q60 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨9, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                              have q61 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨9, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ)
                                (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))
                              have q62 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q60 q59 q61
                              have q64 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)) (⟨0, 9, 0⟩) (⟨9, 0, 0⟩) rfl
                              have q65 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                (Tropic.X.NF.setup q5))))
                              have q66 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q64 q65
                              have q76 := fun (q73 : Tropic.Good q5 false false q20) => have q74 := (Tropic.Step.of_zero q5 q19 true (@Iff.mp _ _ q33 q73) :);
                                (@Iff.mp (0 < q19) (¬Tropic.Good q5 true true q19) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q19) (@And.left _ _ idx_growth) q74 :)
                              have q79 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q19 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ idx_growth))
                              have q80 := Tropic.checked q5 ({ base := 3200000003, env := Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q19) fun h => q20) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 3200000003 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3200000003 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 3200000003 0)) 799999999)
                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 3200000003 1)) 800000000) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3200000003 2)))))) (Tropic.Pack.plus (Tropic.Pack.times
                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3200000003 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3200000003 0)))) 799999999) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3200000003 0))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3200000003 2))))))) 3200000003 rfl rfl
                              have q82 := fun (q1 : ¬10 ≤ wind) => have q57 := (fun (q55 : Tropic.Good q5 true true (Tropic.Op.sub q5 (hnatCast 10) (hnatCast wind))) => q1 (@Iff.mpr _ _ (@Tropic.X.Map.weak q5 _ _ _ _) q55) :);
                                have q58 := (Tropic.X.D.good _ true q20 false _ _ q53 (Tropic.X.Gap.pos _ _ q54 q57) :); have q63 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q20 _ _ _ q39 q40) q58 q62 :); have q72 := (fun
                                (q32 : ¬Tropic.Cmp q5 q6 q20 q7) => have q34 := (Tropic.X.D.small _ true _ true q7 _ (Tropic.X.NF.one q5) q32 :); have q67 := (Tropic.X.D.plus _ _ _ _ _ _
                                (Tropic.X.D.scale _ _ _ _ _ _ _ _ q34 q35) q63 q66 :); have q68 := (Tropic.X.D.doneNeg _ _ _ _ _ q67 (Tropic.X.NF.atom q5 q20) q36 :); have q69 := (Tropic.Step.sign_zero _ _
                                (Tropic.Step.pow_even q5 q19 q20 400000000 rfl) q68 :); have q70 := (@Iff.mp (Tropic.Good q5 false false q20) (Tropic.Good q5 false false q19) q33 q69 :); (@Iff.mp (0 < q19) (¬Tropic.Good q5 true true q19)
                                (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q19) (@And.left _ _ idx_growth) (Tropic.Step.of_zero q5 q19 true q70) :) :); have q77 := (Tropic.Mag.weak _ _ _ _ _ _ q27 _ _ q21 (Classical.byContradiction q72) q76
                                (Tropic.Mag.rootMark q5 q6) :); have q78 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q31 799999999) _ q77 :); have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ q26 q79 q18 _
                                (Tropic.Mag.plus _ _ _ _ q30 _ q78) q80 :); (Tropic.Mag.finish _ _ q81 :)
                              exact Classical.byContradiction q82)
    unfold flex; (suffices q0 : ∀ (capture : ℕ), Nat.cast (nat_lit 10) ≤ capture → Nat.cast (nat_lit 1000000) ≤ HPow.hPow (α := ℝ) (Nat.cast (Nat.cast (nat_lit 4))) capture from (by
                     set_option backward.isDefEq.respectTransparency false in
                     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                     have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                     have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                     have q13 := @instPowHy._proof_1 ℝ ℕ NPow.toPow (hnatCast 4) wind
                     have q25 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 10 _ (fun i => Nat.cast 10) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 10)) :);
                       have q23 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 wind q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ wind _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                       ρ.1.2 ≤ ρ.2) _ _ q6 :); have q22 := (fun (q8 : Reidx q1) (q9 : ∀ (i : ShelfModel.Sample), Nat.cast 10 ≤ q2 (q8.run i)) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1000000 _ (fun i =>
                       Nat.cast 1000000) (@Transfer.Prog.models_empty q8.stage) (@Transfer.tr_std q8.stage ℝ (Nat.cast 1000000)) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 4 _ (fun i => Nat.cast 4)
                       (@Transfer.Prog.models_empty q8.stage) (@Transfer.tr_std q8.stage ℕ (Nat.cast 4)) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast 4) _ q14 :);
                       have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast 4) _ (fun i => Nat.cast (Nat.cast 4)) (@Transfer.Prog.models_empty q8.stage) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                       (fixed ℕ) _ wind _ (fun i => q2 (q8.run i)) q16 (Rep.reidx q3 q8) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((hnatCast 4 ^ wind : (Hy ℝ)) :) _ ((fun i => Nat.cast (Nat.cast 4) ^ q2
                       (q8.run i) : (ShelfModel.Sample → ℝ)) :) q11 (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q17) :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q18 :); have q21 := (Transfer.finish _ _ q19 (fun
                       (q20 : ShelfModel.Sample) => q0 _ (q9 q20)) :); (Transfer.doneBase q8.stage _ q21 :) :); (Transfer.dischargeProof _ _ _ p _ q7 q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q23 :)
                     exact Transfer.doneClose _ _ q25); clear p; intro capture p); push_cast; exact le_trans (by norm_num)
      (pow_le_pow_right₀ (by norm_num) p)
  exact le_trans (mul_le_mul_of_nonneg_left a (by (set_option backward.isDefEq.respectTransparency false in
                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   have q4 := Tropic.spot_intro ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 })
                                                     ({ base := 7, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 } 0 (fun h =>
                                                          Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 } (hnatCast (n / 4)) (flex (n / 4)))
                                                          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 } 1 (fun h => flex (n / 4)) fun h => hnatCast (n / 4)) }) 2 (hnatCast
                                                     (n / 4)) 7 rfl rfl
                                                   have q5 := Tropic.Lin.ofGood _ _ true (flex (n / 4)) false _ _ q4 (trop_hnatCast (n / 4))
                                                   have q6 := Tropic.spot_intro ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 })
                                                     ({ base := 7, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 } 0 (fun h =>
                                                          Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 } (hnatCast (n / 4)) (flex (n / 4)))
                                                          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 } 1 (fun h => flex (n / 4)) fun h => hnatCast (n / 4)) }) 0
                                                     (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 } (hnatCast (n / 4)) (flex (n / 4))) 7 rfl rfl
                                                   have q7 := Tropic.Op.leSub ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }) (hnatCast (n / 4)) (flex (n / 4))
                                                   have q8 := @Iff.mp _ (Tropic.Good { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 } true true
                                                     (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 } (hnatCast (n / 4)) (flex (n / 4)))) q7 (flex_ge (n / 4))
                                                   have q9 := Tropic.Lin.ofGood _ _ _ (flex (n / 4)) _ _ _ q6 q8
                                                   have q10 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 2)) q5 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q9
                                                   have q11 := Tropic.Op.subRow ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }) (hnatCast (n / 4)) (flex (n / 4))
                                                   have q12 := Tropic.Lin.radd _ _ _ _ q6 _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) _ _ q4 q11
                                                   have q13 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true (flex (n / 4)) _ q12) _ q10
                                                   have q15 := fun (q1 : ¬0 ≤ flex (n / 4)) => Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) _ q13 0 (@Tropic.checked _ _ _ 7 rfl rfl) q1
                                                   exact Classical.byContradiction q15)))
    (by rw [← flex_mul]; exact flex_mono (by (suffices q0 : ∀ (n : ℕ), n / Nat.cast (nat_lit 4) * Nat.cast (nat_lit 4) ≤ n from (by
                                                 set_option backward.isDefEq.respectTransparency false in
                                                 have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                 have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                                   (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 4 _ (fun i => Nat.cast 4) q5 (@Transfer.tr_std q1 ℕ (Nat.cast 4)) :);
                                                   have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@instDivHy._proof_1 ℕ Nat.instDiv n 4) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n / 4) _ (fun i =>
                                                   q2 i / Nat.cast 4) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 4 _ (fun i => Nat.cast 4) q8 (@Transfer.tr_std q1 ℕ
                                                   (Nat.cast 4)) :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat (n / 4) 4) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                                   (n / 4 * 4) _ (fun i => q2 i / Nat.cast 4 * Nat.cast 4) (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 q11 q3 :);
                                                   have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q12 :); have q15 := (Transfer.finish _ _ q13 (fun (q14 : ShelfModel.Sample) => q0 (q2 q14)) :);
                                                   (Transfer.doneBase q1 _ q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q16 :)
                                                 exact Transfer.doneClose _ _ q18); clear n; intro n); exact Nat.div_mul_le_self ..))

theorem flex_exp (n : ℕˢ) (h : (0:ℝˢ) < n) :
    flex n = hexp (wind * hlog n) := by
  unfold flex; (suffices q0 : ∀ (x3 : ℕ), (@LT.lt ℝ _ 0 (Nat.cast x3)) → ∀ (capture : ℕ), Nat.cast x3 ^ capture = Real.exp (Nat.cast capture * Real.log (Nat.cast x3)) from (by
                   set_option backward.isDefEq.respectTransparency false in
                   let q7 : (Hy ℝ) := hnatCast n
                   let q19 := hnatCast wind * hlog q7
                   have q20 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast wind) (hlog q7)
                   have q36 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q34 := (fun
                     (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
                     (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q5 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q7 _ (fun i => Nat.cast (q2 i)) q4 q6 :); have q9 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                     ρ.1.2 < ρ.2) _ _ q8 :); have q33 := (fun (q10 : Reidx q1) (q11 : ∀ (i : ShelfModel.Sample), @LT.lt ℝ _ 0 (Nat.cast (q2 (q10.run i)))) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2
                     (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q14 :); have q16 := (Transfer.Prog.models_push _
                     (fun ρ => ℝ) (fixed ℝ) _ q7 _ (fun i => Nat.cast (q2 (q10.run i))) (@Transfer.Prog.models_empty q10.stage) q15 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q7) _ q16 :); have q31 := (fun
                     (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q10.stage wind q12) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ wind _ q12 q16 q13 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
                     (@instPowHy._proof_1 ℝ ℕ NPow.toPow q7 wind) _ q17 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ wind _ q12 (@Transfer.Prog.models_empty q10.stage) q13 :);
                     have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast wind) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast wind) _ (fun i => Nat.cast (q12 i))
                     (@Transfer.Prog.models_empty q10.stage) q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog q7) _ (fun i => Real.log (Nat.cast (q2 (q10.run i)))) q23 q24 :);
                     have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q19 _ (fun i => Nat.cast (q12 i) * Real.log (Nat.cast (q2 (q10.run i)))) (@Transfer.Prog.models_empty q10.stage)
                     (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q25) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q19) _ q26 :); have q29 := (fun (q28 : ShelfModel.Sample) => q0 _ (q11 q28) (q12 q28) :);
                     have q30 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ (hexp q19) _ _ q18 q27) q29 :); (Transfer.doneBase q10.stage _ q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage Type ℕ) q31 :) :);
                     (Transfer.dischargeProof _ _ _ h _ q9 q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q34 :)
                   exact Transfer.doneClose _ _ q36); clear n h; intro n h capture)
  rw [Real.exp_nat_mul,Real.exp_log h]

theorem flex_bank : 1 ≺ₐ[ledgerD.v] flex bank := by
  rw [flex_exp bank (by (set_option backward.isDefEq.respectTransparency false in
                         let q2 := Slack 700000000
                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                         have q5 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (hnatCast bank) q2) (Tropic.fork q4 1 (fun h => q2) fun h => hnatCast bank) }) 0 (Tropic.Op.sub q4
                           (hnatCast bank) q2) 7 rfl rfl
                         have q6 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (hnatCast bank) q2) (Tropic.fork q4 1 (fun h => q2) fun h => hnatCast bank) }) 1 q2 7 rfl rfl
                         have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (hnatCast bank) q2) (Tropic.fork q4 1 (fun h => q2) fun h => hnatCast bank) }) 2 (hnatCast bank) 7 rfl rfl
                         have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q4 (hnatCast bank) q2)
                         have q9 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzNeg _ _ _ q8)
                         have q13 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q2) base_cast)
                         have q16 := fun (q1 : @Not (@LT.lt (NSA.Obj.El (fixed ℝ)) _ 0 (hnatCast bank))) => have q11 := (fun (q10 : ¬Tropic.Good q4 true true (hnatCast bank)) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ _) q10) :);
                           have q12 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q7 (Classical.byContradiction q11) :); have q14 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q12 (Tropic.Pack.spot (Nat.pow 7 0))
                           (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q5 q13) :); (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (hnatCast bank) q2) (Tropic.fork q4 1 (fun h => q2) fun h =>
                                                                            hnatCast bank) }) true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus
                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Lin.plus _ _ _ _ _ q9 _ q14) 0 (@Tropic.checked q4 _ _ 7 rfl rfl)
                                                                            (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q2) (@And.left _ _ (@Slack_growth _))) :)
                         exact Classical.byContradiction q16)),show (bank:ℝˢ) = Slack 700000000 from rfl]
  have a := hexp_gap (hlog (Q 510000000)) (wind * hlog (Slack 700000000))
    (by rw [hlog_Q,Q_exp]; (set_option backward.isDefEq.respectTransparency false in
                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                            let q3 := Q 510000000
                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                            have q6 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => 2) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => Tropic.Op.sub q5 2 q3) fun h => q3) }) 0 2 11 rfl rfl
                            have q7 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => 2) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => Tropic.Op.sub q5 2 q3) fun h => q3) }) 1
                              (Tropic.Step.one q5) 11 rfl rfl
                            have q8 := Tropic.Lin.rscale _ _ _ _ q6 _ _ q7 _ _ (Tropic.Op.castRow q5 2)
                            have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 2 _ 11 rfl rfl) q3 _ (@Tropic.spot_intro q5 _ 3 q3 11 rfl rfl) _ _ q6 (@Tropic.Op.subRow q5 _ q3))
                            have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ q9
                            have q11 := @Iff.mp _ (¬Tropic.Cmp q5 (Tropic.Step.two q5) q3 (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                            have q12 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q7 q11) 2
                            have q16 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => 2) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => Tropic.Op.sub q5 2 q3) fun h => q3) }) 2
                              (Tropic.Op.sub q5 2 q3) 11 rfl rfl
                            have q20 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => 2) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => Tropic.Op.sub q5 2 q3) fun h =>
                              q3) }) 3 q3 11 rfl rfl
                            have q21 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => 2) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => Tropic.Op.sub q5 2 q3) fun h => q3) })
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                              (Nat.pow 11 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))))
                              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) 2) (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 11 3))) 1))) 11 rfl rfl
                            have q22 := @Iff.mp (0 < q3) (¬Tropic.Good q5 true true q3) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q3) (@And.left _ _ (@Q_large _))
                            have q24 := fun (q1 : ¬2 ≤ q3) => have q15 := (fun (q13 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 2 q3)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q3) (@Tropic.Step.sign_cover q5 _ q13)) :);
                              have q17 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q16 (Classical.byContradiction q15) :); have q18 := (Tropic.Lin.plus _ _ _ _ _ q12 (Tropic.Pack.spot (Nat.pow 11 2)) q17 :); have q19 := (Tropic.Lin.plus _ _ _ _ _
                              (Tropic.Lin.ofZero _ _ true q3 _ q10) _ q18 :); (Tropic.Lin.finish q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => 2) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h =>
                                                                                 Tropic.Op.sub q5 2 q3) fun h => q3) }) true q3 true (Tropic.Pack.spot (Nat.pow 11 3)) q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))))
                                                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                 (Nat.pow 11 0)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) 2) (Tropic.Pack.spot
                                                                                 (Nat.pow 11 2)))) q19 0 q21 q22 :)
                            exact Classical.byContradiction q24)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                       let q2 : (Hy ℝ) := hnatCast wind
                                                                       let q3 := hlog (Slack 700000000)
                                                                       let q4 := q2 * q3
                                                                       let q5 : (Hy ℝ) := hnatCast idx
                                                                       let q6 := q5 ^ 800000000
                                                                       have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                       let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                                       let q9 := Tropic.Step.one q8
                                                                       let q10 := hlog (Q 510000000)
                                                                       let q11 := q5 ^ 700000000
                                                                       let q12 := q10 / q11
                                                                       let q13 := chainLog 510000000
                                                                       let q14 := Tropic.Op.inv q8 q11
                                                                       let q15 := hlog (Q 0)
                                                                       let q16 : (Tropic.Basis q8) := { base := 2800000013, env := Tropic.fork q8 8 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => Tropic.Op.sub q8 q2 q6)
                                                                                                          fun h => q6) (Tropic.fork q8 2 (fun h => q2) fun h => q3)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q9) fun h => q3 + 1)
                                                                                                          (Tropic.fork q8 6 (fun h => Tropic.Op.sub q8 (q3 + 1) q12) (Tropic.fork q8 7 (fun h => q12) fun h => q13)))) (Tropic.fork q8 13
                                                                         (Tropic.fork q8 10 (Tropic.fork q8 9 (fun h => q5) fun h => q11) (Tropic.fork q8 11 (fun h => q14) (Tropic.fork q8 12 (fun h => q10) fun h => Tropic.Step.cost q8 q5)))
                                                                         (Tropic.fork q8 15 (Tropic.fork q8 14 (fun h => q15) fun h => Tropic.Step.cost q8 (chainLog 0)) (Tropic.fork q8 16 (fun h => chainLog 0) (Tropic.fork q8 17 (fun h =>
                                                                         Tropic.Op.sub q8 q10 q13) fun h => Tropic.Op.sub q8 q15 (chainLog 0))))) }
                                                                       have q17 := Tropic.spot_intro q8 q16 0 (Tropic.Op.sub q8 q2 q6) 2800000013 rfl rfl
                                                                       have q18 := Tropic.Lin.radd _ _ _ _ q17 _ _ (Tropic.spot_intro q8 q16 1 q6 2800000013 rfl rfl) _ _ (Tropic.spot_intro q8 q16 2 q2 2800000013 rfl rfl)
                                                                         (Tropic.Op.subRow q8 q2 q6)
                                                                       have q19 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzNeg _ _ _ q18)
                                                                       have q22 := Tropic.spot_intro q8 q16 7 q12 2800000013 rfl rfl
                                                                       have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q16 q3 _ (@Tropic.spot_intro q8 q16 3 q3 2800000013 rfl rfl) q9 _
                                                                         (@Tropic.spot_intro q8 q16 4 q9 2800000013 rfl rfl) _ _ (@Tropic.spot_intro q8 q16 5 _ 2800000013 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg q8 q16 _
                                                                         (@Tropic.Lin.radd q8 q16 _ _ (@Tropic.spot_intro q8 q16 6 _ 2800000013 rfl rfl) q12 _ q22 _ _ (@Tropic.spot_intro q8 q16 5 _ 2800000013 rfl rfl)
                                                                         (@Tropic.Op.subRow q8 _ q12)))
                                                                       let q25 := Tropic.Step.two q8
                                                                       have q26 := Tropic.spot_intro q8 q16 8 q13 2800000013 rfl rfl
                                                                       have q29 := fun (q27 : Tropic.Good q8 false false q9) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q27)
                                                                       have q30 := Tropic.spot_intro q8 q16 10 q11 2800000013 rfl rfl
                                                                       let q32 := Tropic.Step.zero q8
                                                                       have q34 := fun (q31 : Tropic.Good q8 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q8 true true q5) (Tropic.Op.ltNot q8 q32 q5) (@And.left _ _ idx_growth)
                                                                         (Tropic.Step.of_zero q8 q5 true q31)
                                                                       have q35 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q8 q16 9 q5 2800000013 rfl rfl) _ _ q30 _ rfl q34
                                                                       let q36 := Tropic.Mag.join q8 (chainLog 0) q5
                                                                       have q37 := Tropic.spot_intro q8 q16 11 q14 2800000013 rfl rfl
                                                                       have q41 := fun (q38 : Tropic.Good q8 false false q11) => have q39 := (Tropic.Step.of_zero q8 q5 true (@Iff.mp _ _
                                                                         (@Tropic.Step.pow_zero_link q8 q5 q11 699999999 rfl) q38) :);
                                                                         (@Iff.mp (0 < q5) (¬Tropic.Good q8 true true q5) (Tropic.Op.ltNot q8 q32 q5) (@And.left _ _ idx_growth) q39 :)
                                                                       have q42 := Tropic.Mag.ofUnit _ _ q36 _ (Tropic.Mag.ofInv _ _ _ _ q30 _ _ q37 rfl q41)
                                                                       have q43 := Tropic.spot_intro q8 q16 12 q10 2800000013 rfl rfl
                                                                       have q46 := fun (q44 : Tropic.Good q8 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q8 true true q10) (Tropic.Op.ltNot q8 q32 q10) (@And.left _ _ (@logQ_large _))
                                                                         (Tropic.Step.of_zero q8 q10 true q44)
                                                                       have q50 := fun (q47 : Tropic.Good q8 false false q14) => have q48 := (Tropic.Step.of_zero q8 q5 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q8 q5 q11 699999999 rfl)
                                                                         (@Iff.mp _ _ (@Tropic.Step.inv_good q8 q11 q14 rfl _ _) q47)) :);
                                                                         (@Iff.mp (0 < q5) (¬Tropic.Good q8 true true q5) (Tropic.Op.ltNot q8 q32 q5) (@And.left _ _ idx_growth) q48 :)
                                                                       have q51 := Tropic.Step.prod_nz q8 q10 q14 q12 (Tropic.Op.divRow q8 q10 q11) q46 q50
                                                                       have q52 := Tropic.Mag.ofMul _ _ _ _ q43 _ _ q37 _ _ q22 (Tropic.Op.divRow q8 q10 q11) q51
                                                                       have q53 := Tropic.Mag.ofUnit _ _ q36 _ (Tropic.Mag.negUnit _ _ _ q52)
                                                                       have q54 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q36 _ q35) _ (Tropic.Mag.plus _ _ _ _ q42 _ q53)
                                                                       have q55 := Tropic.spot_intro q8 q16 13 (Tropic.Step.cost q8 q5) 2800000013 rfl rfl
                                                                       have q56 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q8 q36)
                                                                       have q57 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q55 q56) 700000000
                                                                       have q58 := Tropic.Mag.plus _ _ _ _ q57 _ (@Tropic.Mag.times q8 q16 q36 _ (@Tropic.Mag.weak q8 q16 q36 q25 q5 _
                                                                         (Tropic.spot_intro q8 q16 9 q5 2800000013 rfl rfl) _ _ q55 (@Tropic.Step.cost_lb q8 q5) q34 (@Tropic.Mag.twoMark q8 q36)) 700000000)
                                                                       have q60 := Tropic.Lin.ofZero _ _ false q13 _ (@Tropic.Lin.rzNeg q8 q16 _ (@Tropic.Lin.radd q8 q16 _ _
                                                                         (@Tropic.spot_intro q8 q16 17 _ 2800000013 rfl rfl) q13 _ q26 q10 _ q43 (@Tropic.Op.subRow q8 q10 q13)))
                                                                       have q61 := Tropic.spot_intro q8 q16 17 (Tropic.Op.sub q8 q10 q13) 2800000013 rfl rfl
                                                                       have q62 := @Iff.mp _ (Tropic.Good q8 false false (Tropic.Op.sub q8 q10 q13)) (Tropic.Op.eqSub q8 q10 q13) (chainLog_def 510000000)
                                                                       have q64 := @Nat.le_of_ble_eq_true (Nat.succ 0) 510000000 rfl
                                                                       have q65 := @Iff.mp _ (¬Tropic.Cmp q8 (chainLog 0) q13 q9) (@Iff.refl _) (chainLog_gap q64)
                                                                       have q67 := fun (q59 : ¬Tropic.Cmp q8 q25 q13 q10) => have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 12)))
                                                                         (Tropic.Lin.ofSmall _ _ false _ true _ _ q43 q59) (Tropic.Pack.spot (Nat.pow 2800000013 17)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q61 q62) :);
                                                                         (Tropic.Lin.finish q8 q16 false q13 true (Tropic.Pack.spot (Nat.pow 2800000013 8)) q26 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.spot (Nat.pow 2800000013 17)) (Tropic.Pack.spot (Nat.pow 2800000013 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 12)))))
                                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 12))) (Tropic.Pack.spot (Nat.pow 2800000013 17)))) (Tropic.Lin.plus _ _ _ _ _ q60 _ q63) 0
                                                                            (@Tropic.checked q8 q16 _ 2800000013 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q65) :)
                                                                       have q68 := Tropic.Mag.weak _ _ _ _ _ _ q26 _ _ q43 (Classical.byContradiction q67) (Tropic.Step.cmp_z _ _ _ _ q65) (Tropic.Mag.twoMark q8 q36)
                                                                       have q71 := Tropic.checked q8 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000013 8)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                         (Nat.pow 2800000013 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2800000013 9)) 700000000)
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000013 10)) (Tropic.Pack.spot
                                                                         (Nat.pow 2800000013 11))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000013 12)) (Tropic.Pack.spot (Nat.pow 2800000013 11)))
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 7))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                         (Nat.pow 2800000013 13))) 700000000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000013 13)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                         (Nat.pow 2800000013 9)))) 700000000)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000013 12)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                         (Nat.pow 2800000013 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000013 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                         (Nat.pow 2800000013 7)))))))) 2800000013 rfl rfl
                                                                       have q73 := Tropic.spot_intro q8 q16 14 q15 2800000013 rfl rfl
                                                                       have q74 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q16 4 q9 2800000013 rfl rfl)
                                                                       have q75 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q36)
                                                                       have q76 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q16 15 _ 2800000013 rfl rfl) q75
                                                                       have q77 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q36 _ q74) _ q76
                                                                       have q78 := Tropic.spot_intro q8 q16 16 (chainLog 0) 2800000013 rfl rfl
                                                                       have q80 := Tropic.spot_intro q8 q16 18 (Tropic.Op.sub q8 q15 (chainLog 0)) 2800000013 rfl rfl
                                                                       have q81 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q15 _) (@chainLog_def _))
                                                                       have q85 := fun (q79 : ¬Tropic.Promo q8 true q15 (chainLog 0)) => have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 16)))
                                                                         (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q78 q79) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 18))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q80 q81) :);
                                                                         have q83 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q16 _ q15 _ (@Tropic.Lin.radd q8 q16 _ _
                                                                         (@Tropic.spot_intro q8 q16 18 _ 2800000013 rfl rfl) _ _ q78 q15 _ q73 (@Tropic.Op.subRow q8 q15 _))) _ q82 :);
                                                                         (Tropic.Lin.finish q8 q16 true q15 true (Tropic.Pack.spot (Nat.pow 2800000013 14)) q73 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                            (Nat.pow 2800000013 18)) (Tropic.Pack.spot (Nat.pow 2800000013 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 14)))) (Tropic.Pack.plus
                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 18))))) q83 0
                                                                            (@Tropic.checked q8 q16 _ 2800000013 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q8 q32 q15) (@And.left _ _ (@logQ_large _))) :)
                                                                       have q86 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q85)
                                                                       have q89 := fun (q87 : Tropic.Good q8 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q8 true true q15) (Tropic.Op.ltNot q8 q32 q15) (@And.left _ _ (@logQ_large _))
                                                                         (Tropic.Step.of_zero q8 q15 true q87)
                                                                       have q90 := Tropic.Mag.weak _ _ _ q25 _ _ q78 _ _ (@Tropic.spot_intro q8 q16 15 _ 2800000013 rfl rfl) (Tropic.Step.cost_lb q8 (chainLog 0))
                                                                         (Tropic.Step.cmp_link _ q25 _ _ q86 q89) (Tropic.Mag.twoMark q8 q36)
                                                                       have q91 := Tropic.Mag.weak _ _ _ q25 _ _ q73 _ _ q78 q86 q89 (Tropic.Mag.twoMark q8 q36)
                                                                       have q92 := Tropic.Mag.plus _ _ _ _ q77 _ (Tropic.Mag.plus _ _ _ _ q90 _ q91)
                                                                       have q93 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q16 4 q9 2800000013 rfl rfl) _ _ q73 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                                         (@And.right _ _ idx_growth))) q29 _ q92 (@Tropic.checked q8 q16 _ 2800000013 rfl rfl)
                                                                       have q95 := fun (q24 : Tropic.Cmp q8 q25 q12 q9) => have q69 := (Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ (Tropic.spot_intro q8 q16 4 q9 2800000013 rfl rfl) q24 q51
                                                                         (Tropic.Mag.twoMark q8 q36) :); have q70 := (Tropic.Mag.plus _ _ _ _ q58 _ (Tropic.Mag.plus _ _ _ _ q68 _ q69) :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                         (Tropic.spot_intro q8 q16 4 q9 2800000013 rfl rfl) _ _ q26 q65 q29 _ (Tropic.Mag.plus _ _ _ _ q54 _ q70) q71 :);
                                                                         (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q72 q93) :)
                                                                       have q96 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q16 4 q9 2800000013 rfl rfl) q95
                                                                       have q97 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q23) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 4))) q96
                                                                       have q101 := fun (q99 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 (q3 + 1) q12)) => Iff.mp (@Tropic.Op.ltNot q8 q12 _) (@And.right _ _ (@ln_Slack_bound _))
                                                                         (@Iff.mpr _ _ (@Tropic.Op.leSub q8 _ q12) (@Tropic.Step.sign_cover q8 _ q99))
                                                                       have q102 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q8 q16 6 _ 2800000013 rfl rfl) (Classical.byContradiction q101)
                                                                       have q107 := fun (q105 : ¬Tropic.Good q8 true false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q8 true true q10) (Tropic.Op.ltNot q8 q32 q10) (@And.left _ _
                                                                         (@logQ_large _)) (Tropic.Step.sign_cover _ _ q105)
                                                                       have q108 := Tropic.Step.prod_sign q8 q10 q14 q12 (Tropic.Op.divRow q8 q10 q11) false false (Classical.byContradiction q107) (@Iff.mpr _ _
                                                                         (@Tropic.Step.inv_good q8 q11 q14 rfl _ _) (@Tropic.Step.pow_even q8 q5 q11 350000000 rfl))
                                                                       have q110 := fun (q104 : Tropic.Good q8 true true q12) => Tropic.Step.prod_nz q8 q10 q14 q12 (Tropic.Op.divRow q8 q10 q11) q46 q50 (Tropic.Step.sign_zero _ _ q108 q104)
                                                                       have q112 := fun (q21 : ¬Tropic.Promo q8 true q12 q3) => have q98 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q16 3 q3 2800000013 rfl rfl) q21 :);
                                                                         have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 3))) q98 (Tropic.Pack.spot (Nat.pow 2800000013 6)) q102 :);
                                                                         (Tropic.Lin.finish q8 q16 true q12 true (Tropic.Pack.spot (Nat.pow 2800000013 7)) q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000013 3)) (Tropic.Pack.spot (Nat.pow 2800000013 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 5))))
                                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000013 6)) (Tropic.Pack.spot (Nat.pow 2800000013 7))) (Tropic.Pack.swap
                                                                            (Tropic.Pack.spot (Nat.pow 2800000013 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 2800000013 3))) (Tropic.Pack.spot (Nat.pow 2800000013 6)))) (Tropic.Lin.plus _ _ _ _ _ q97 _ q103) 0 (@Tropic.checked q8 q16 _ 2800000013 rfl rfl) q110 :)
                                                                       have q113 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q112)
                                                                       have q116 := fun (q114 : ¬Tropic.Good q8 true false q3) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q112) (Tropic.Step.sign_cover _ _ q114)
                                                                       have q117 := Tropic.Step.prod_sign q8 q2 q3 q4 rfl false false (trop_hnatCast wind) (Classical.byContradiction q116)
                                                                       have q126 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q2 q6) wind_cast)
                                                                       have q131 := fun (q128 : Tropic.Good q8 true true q6) => have q129 := (Tropic.Step.of_zero q8 q5 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q8 q5 q6 799999999 rfl)
                                                                         (@Tropic.Step.sign_zero q8 q6 (@Tropic.Step.pow_even q8 q5 q6 400000000 rfl) q128)) :);
                                                                         (@Iff.mp (0 < q5) (¬Tropic.Good q8 true true q5) (Tropic.Op.ltNot q8 q32 q5) (@And.left _ _ idx_growth) q129 :)
                                                                       have q133 := fun (q1 : ¬0 < q4) => have q120 := (fun (q118 : ¬Tropic.Good q8 true true q4) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q8 q32 q4) q118) :);
                                                                         have q121 := (Tropic.Step.sign_zero _ _ q117 (Classical.byContradiction q120) :); have q123 := (fun (q20 : ¬Tropic.Good q8 false false q2) =>
                                                                         Tropic.Step.prod_nz q8 q2 q3 q4 rfl q20 (Tropic.Step.cmp_link _ q25 _ _ q113 q51) q121 :); have q124 := (Tropic.Step.of_zero q8 q2 true
                                                                         (Classical.byContradiction q123) :); have q125 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q8 q16 2 q2 2800000013 rfl rfl) q124 :);
                                                                         have q127 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 2))) q125 (Tropic.Pack.spot (Nat.pow 2800000013 0))
                                                                         (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q17 q126) :); (Tropic.Lin.finish q8 q16 true q6 true (Tropic.Pack.spot (Nat.pow 2800000013 1))
                                                                                                                            (@Tropic.spot_intro _ _ 1 _ 2800000013 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000013 0)) (Tropic.Pack.spot (Nat.pow 2800000013 1)))
                                                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                            (Nat.pow 2800000013 2))) (Tropic.Pack.spot (Nat.pow 2800000013 0)))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q127) 0
                                                                                                                            (@Tropic.checked q8 q16 _ 2800000013 rfl rfl) q131 :)
                                                                       exact Classical.byContradiction q133)) (by 
                                               (set_option backward.isDefEq.respectTransparency false in
                                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                let q3 := hlog (Q 510000000)
                                                let q4 := hlog (Slack 700000000)
                                                let q5 := hnatCast wind * q4
                                                have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                let q9 := Tropic.Step.one q8
                                                have q11 := fun (q6 : Tropic.Good q8 false false q9) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q6)
                                                let q12 := Tropic.Step.two q8
                                                let q13 : (Hy ℝ) := hnatCast idx
                                                let q14 := q13 ^ 800000000
                                                let q15 := q13 ^ 700000000
                                                let q16 := Tropic.Op.inv q8 q15
                                                let q17 := q3 / q15
                                                let q18 := chainLog 510000000
                                                let q19 := hlog (Q 0)
                                                let q20 : (Tropic.Basis q8) := { base := 2800000013, env := Tropic.fork q8 9 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => q13) (Tropic.fork q8 2 (fun h =>
                                                                                   hnatCast wind) (Tropic.fork q8 3 (fun h => q4) fun h => q5))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q3) fun h => q14) (Tropic.fork q8 7 (fun h =>
                                                                                   q15) (Tropic.fork q8 8 (fun h => q16) fun h => q17)))) (Tropic.fork q8 14 (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => Tropic.Op.sub q8
                                                  (hnatCast wind) q14) fun h => q4 + 1) (Tropic.fork q8 12 (fun h => Tropic.Op.sub q8 (q4 + 1) q17) (Tropic.fork q8 13 (fun h => q18) fun h => Tropic.Step.cost q8 q13))) (Tropic.fork q8 16
                                                  (Tropic.fork q8 15 (fun h => q19) fun h => Tropic.Step.cost q8 (chainLog 0)) (Tropic.fork q8 17 (fun h => chainLog 0) (Tropic.fork q8 18 (fun h => Tropic.Op.sub q8 q3 q18) fun h =>
                                                  Tropic.Op.sub q8 q19 (chainLog 0))))) }
                                                have q21 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q20 0 q9 2800000013 rfl rfl)
                                                have q22 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q12 _ q21) 100000000
                                                have q23 := Tropic.spot_intro q8 q20 2 (hnatCast wind) 2800000013 rfl rfl
                                                have q25 := Tropic.spot_intro q8 q20 6 q14 2800000013 rfl rfl
                                                have q26 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 10 _ 2800000013 rfl rfl) q14 _ q25 _ _ q23
                                                  (@Tropic.Op.subRow q8 _ q14)))
                                                have q27 := Tropic.spot_intro q8 q20 10 (Tropic.Op.sub q8 (hnatCast wind) q14) 2800000013 rfl rfl
                                                have q28 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 _ q14) wind_cast)
                                                let q31 := Tropic.Step.zero q8
                                                have q34 := fun (q30 : Tropic.Good q8 true true q14) => have q32 := (Tropic.Step.of_zero q8 q13 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q8 q13 q14 799999999 rfl)
                                                  (@Tropic.Step.sign_zero q8 q14 (@Tropic.Step.pow_even q8 q13 q14 400000000 rfl) q30)) :);
                                                  (@Iff.mp (0 < q13) (¬Tropic.Good q8 true true q13) (Tropic.Op.ltNot q8 q31 q13) (@And.left _ _ idx_growth) q32 :)
                                                have q36 := fun (q24 : ¬Tropic.Cmp q8 q12 q14 (hnatCast wind)) => have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 2)))
                                                  (Tropic.Lin.ofSmall _ _ true _ true _ _ q23 q24) (Tropic.Pack.spot (Nat.pow 2800000013 10)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q27 q28) :);
                                                  (Tropic.Lin.finish q8 q20 true q14 true (Tropic.Pack.spot (Nat.pow 2800000013 6)) q25 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 2800000013 10)) (Tropic.Pack.spot (Nat.pow 2800000013 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 2800000013 2))) (Tropic.Pack.spot (Nat.pow 2800000013 10)))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q29) 0 (@Tropic.checked q8 q20 _ 2800000013 rfl rfl) q34 :)
                                                have q40 := fun (q37 : Tropic.Good q8 false false q14) => have q38 := (Tropic.Step.of_zero q8 q13 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q8 q13 q14 799999999 rfl) q37) :);
                                                  (@Iff.mp (0 < q13) (¬Tropic.Good q8 true true q13) (Tropic.Op.ltNot q8 q31 q13) (@And.left _ _ idx_growth) q38 :)
                                                have q41 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q40
                                                have q43 := Tropic.spot_intro q8 q20 9 q17 2800000013 rfl rfl
                                                have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q20 q4 _ (Tropic.spot_intro q8 q20 3 q4 2800000013 rfl rfl) q9 _ (Tropic.spot_intro q8 q20 0 q9 2800000013 rfl rfl) _ _
                                                  (@Tropic.spot_intro q8 q20 11 _ 2800000013 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 12 _ 2800000013 rfl rfl) q17 _ q43 _ _
                                                  (@Tropic.spot_intro q8 q20 11 _ 2800000013 rfl rfl) (@Tropic.Op.subRow q8 _ q17)))
                                                have q46 := Tropic.spot_intro q8 q20 13 q18 2800000013 rfl rfl
                                                have q47 := Tropic.spot_intro q8 q20 1 q13 2800000013 rfl rfl
                                                have q48 := Tropic.spot_intro q8 q20 7 q15 2800000013 rfl rfl
                                                have q51 := fun (q49 : Tropic.Good q8 false false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q8 true true q13) (Tropic.Op.ltNot q8 q31 q13) (@And.left _ _ idx_growth)
                                                  (Tropic.Step.of_zero q8 q13 true q49)
                                                let q52 := Tropic.Mag.join q8 (chainLog 0) q13
                                                have q53 := Tropic.Mag.ofUnit _ _ q52 _ (Tropic.Mag.ofPow _ _ _ _ q47 _ _ q48 _ rfl q51)
                                                have q54 := Tropic.spot_intro q8 q20 8 q16 2800000013 rfl rfl
                                                have q58 := fun (q55 : Tropic.Good q8 false false q15) => have q56 := (Tropic.Step.of_zero q8 q13 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q8 q13 q15 699999999 rfl) q55) :);
                                                  (@Iff.mp (0 < q13) (¬Tropic.Good q8 true true q13) (Tropic.Op.ltNot q8 q31 q13) (@And.left _ _ idx_growth) q56 :)
                                                have q59 := Tropic.Mag.ofUnit _ _ q52 _ (Tropic.Mag.ofInv _ _ _ _ q48 _ _ q54 rfl q58)
                                                have q62 := fun (q60 : Tropic.Good q8 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q8 true true q3) (Tropic.Op.ltNot q8 q31 q3) (@And.left _ _ (@logQ_large _))
                                                  (Tropic.Step.of_zero q8 q3 true q60)
                                                have q66 := fun (q63 : Tropic.Good q8 false false q16) => have q64 := (Tropic.Step.of_zero q8 q13 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q8 q13 q15 699999999 rfl) (@Iff.mp _ _
                                                  (@Tropic.Step.inv_good q8 q15 q16 rfl _ _) q63)) :); (@Iff.mp (0 < q13) (¬Tropic.Good q8 true true q13) (Tropic.Op.ltNot q8 q31 q13) (@And.left _ _ idx_growth) q64 :)
                                                have q67 := Tropic.Step.prod_nz q8 q3 q16 q17 (Tropic.Op.divRow q8 q3 q15) q62 q66
                                                have q68 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q20 5 q3 2800000013 rfl rfl) _ _ q54 _ _ q43 (Tropic.Op.divRow q8 q3 q15) q67
                                                have q69 := Tropic.Mag.ofUnit _ _ q52 _ (Tropic.Mag.negUnit _ _ _ q68)
                                                have q70 := Tropic.Mag.plus _ _ _ _ q53 _ (Tropic.Mag.plus _ _ _ _ q59 _ q69)
                                                have q71 := Tropic.spot_intro q8 q20 14 (Tropic.Step.cost q8 q13) 2800000013 rfl rfl
                                                have q72 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q8 q52)
                                                have q73 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q71 q72) 700000000
                                                have q74 := Tropic.Mag.plus _ _ _ _ q73 _ (@Tropic.Mag.times q8 q20 q52 _ (@Tropic.Mag.weak q8 q20 q52 q12 q13 _ q47 _ _ q71 (@Tropic.Step.cost_lb q8 q13) q51
                                                  (@Tropic.Mag.twoMark q8 q52)) 700000000)
                                                have q76 := Tropic.Lin.ofZero _ _ false q18 _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 18 _ 2800000013 rfl rfl) q18 _ q46 q3 _
                                                  (Tropic.spot_intro q8 q20 5 q3 2800000013 rfl rfl) (@Tropic.Op.subRow q8 q3 q18)))
                                                have q78 := Tropic.spot_intro q8 q20 18 (Tropic.Op.sub q8 q3 q18) 2800000013 rfl rfl
                                                have q79 := @Iff.mp _ (Tropic.Good q8 false false (Tropic.Op.sub q8 q3 q18)) (Tropic.Op.eqSub q8 q3 q18) (chainLog_def 510000000)
                                                have q81 := @Nat.le_of_ble_eq_true (Nat.succ 0) 510000000 rfl
                                                have q82 := @Iff.mp _ (¬Tropic.Cmp q8 (chainLog 0) q18 q9) (@Iff.refl _) (chainLog_gap q81)
                                                have q84 := fun (q75 : ¬Tropic.Cmp q8 q12 q18 q3) => have q77 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q20 5 q3 2800000013 rfl rfl) q75 :);
                                                  have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 5))) q77 (Tropic.Pack.spot (Nat.pow 2800000013 18))
                                                  (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q78 q79) :); (Tropic.Lin.finish q8 q20 false q18 true (Tropic.Pack.spot (Nat.pow 2800000013 13)) q46 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000013 18)) (Tropic.Pack.spot (Nat.pow 2800000013 13))) (Tropic.Pack.swap
                                                                                                     (Tropic.Pack.spot (Nat.pow 2800000013 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 5)))
                                                                                                     (Tropic.Pack.spot (Nat.pow 2800000013 18)))) (Tropic.Lin.plus _ _ _ _ _ q76 _ q80) 0 (@Tropic.checked q8 q20 _ 2800000013 rfl rfl)
                                                                                                     (Tropic.Step.cmp_z _ _ _ _ q82) :)
                                                have q85 := Tropic.Mag.weak _ _ _ _ _ _ q46 _ _ (Tropic.spot_intro q8 q20 5 q3 2800000013 rfl rfl) (Classical.byContradiction q84) (Tropic.Step.cmp_z _ _ _ _ q82) (Tropic.Mag.twoMark q8 q52)
                                                have q88 := Tropic.checked q8 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000013 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 0)))) (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2800000013 1)) 700000000) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 7)))) (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000013 7)) (Tropic.Pack.spot (Nat.pow 2800000013 8))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                  (Nat.pow 2800000013 5)) (Tropic.Pack.spot (Nat.pow 2800000013 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 14))) 700000000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000013 14)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 2800000013 1)))) 700000000)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000013 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 13))))
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000013 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 9)))))))) 2800000013 rfl rfl
                                                have q90 := Tropic.spot_intro q8 q20 15 q19 2800000013 rfl rfl
                                                have q91 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q52)
                                                have q92 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q20 16 _ 2800000013 rfl rfl) q91
                                                have q93 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q52 _ q21) _ q92
                                                have q94 := Tropic.spot_intro q8 q20 17 (chainLog 0) 2800000013 rfl rfl
                                                have q96 := Tropic.spot_intro q8 q20 19 (Tropic.Op.sub q8 q19 (chainLog 0)) 2800000013 rfl rfl
                                                have q97 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q19 _) (@chainLog_def _))
                                                have q101 := fun (q95 : ¬Tropic.Promo q8 true q19 (chainLog 0)) => have q98 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 17)))
                                                  (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q94 q95) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 19))) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q96 q97) :);
                                                  have q99 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q20 _ q19 _ (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 19 _ 2800000013 rfl rfl) _ _ q94 q19 _ q90
                                                  (@Tropic.Op.subRow q8 q19 _))) _ q98 :); (Tropic.Lin.finish q8 q20 true q19 true (Tropic.Pack.spot (Nat.pow 2800000013 15)) q90 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                              (Tropic.Pack.spot (Nat.pow 2800000013 19)) (Tropic.Pack.spot (Nat.pow 2800000013 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                              (Nat.pow 2800000013 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                              (Nat.pow 2800000013 19))))) q99 0 (@Tropic.checked q8 q20 _ 2800000013 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q8 q31 q19) (@And.left _ _
                                                  (@logQ_large _))) :)
                                                have q102 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q101)
                                                have q105 := fun (q103 : Tropic.Good q8 false false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q8 true true q19) (Tropic.Op.ltNot q8 q31 q19) (@And.left _ _ (@logQ_large _))
                                                  (Tropic.Step.of_zero q8 q19 true q103)
                                                have q106 := Tropic.Mag.weak _ _ _ q12 _ _ q94 _ _ (@Tropic.spot_intro q8 q20 16 _ 2800000013 rfl rfl) (Tropic.Step.cost_lb q8 (chainLog 0)) (Tropic.Step.cmp_link _ q12 _ _ q102 q105)
                                                  (Tropic.Mag.twoMark q8 q52)
                                                have q107 := Tropic.Mag.weak _ _ _ q12 _ _ q90 _ _ q94 q102 q105 (Tropic.Mag.twoMark q8 q52)
                                                have q108 := Tropic.Mag.plus _ _ _ _ q93 _ (Tropic.Mag.plus _ _ _ _ q106 _ q107)
                                                have q109 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 0 q9 2800000013 rfl rfl) _ _ q90 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ idx_growth))) q11 _ q108
                                                  (@Tropic.checked q8 q20 _ 2800000013 rfl rfl)
                                                have q111 := fun (q45 : Tropic.Cmp q8 q12 q17 q9) => have q86 := (Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ (Tropic.spot_intro q8 q20 0 q9 2800000013 rfl rfl) q45 q67 (Tropic.Mag.twoMark q8 q52) :);
                                                  have q87 := (Tropic.Mag.plus _ _ _ _ q74 _ (Tropic.Mag.plus _ _ _ _ q85 _ q86) :); have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                  (Tropic.spot_intro q8 q20 0 q9 2800000013 rfl rfl) _ _ q46 q82 q11 _ (Tropic.Mag.plus _ _ _ _ q70 _ q87) q88 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q89 q109) :)
                                                have q112 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q20 0 q9 2800000013 rfl rfl) q111
                                                have q113 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q44) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 0))) q112
                                                have q117 := fun (q115 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 (q4 + 1) q17)) => Iff.mp (@Tropic.Op.ltNot q8 q17 _) (@And.right _ _ (@ln_Slack_bound _)) (@Iff.mpr _ _
                                                  (@Tropic.Op.leSub q8 _ q17) (@Tropic.Step.sign_cover q8 _ q115))
                                                have q118 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q8 q20 12 _ 2800000013 rfl rfl) (Classical.byContradiction q117)
                                                have q123 := fun (q121 : ¬Tropic.Good q8 true false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q8 true true q3) (Tropic.Op.ltNot q8 q31 q3) (@And.left _ _ (@logQ_large _))
                                                  (Tropic.Step.sign_cover _ _ q121)
                                                have q124 := Tropic.Step.prod_sign q8 q3 q16 q17 (Tropic.Op.divRow q8 q3 q15) false false (Classical.byContradiction q123) (@Iff.mpr _ _ (@Tropic.Step.inv_good q8 q15 q16 rfl _ _)
                                                  (@Tropic.Step.pow_even q8 q13 q15 350000000 rfl))
                                                have q126 := fun (q120 : Tropic.Good q8 true true q17) => Tropic.Step.prod_nz q8 q3 q16 q17 (Tropic.Op.divRow q8 q3 q15) q62 q66 (Tropic.Step.sign_zero _ _ q124 q120)
                                                have q128 := fun (q42 : ¬Tropic.Promo q8 true q17 q4) => have q114 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q20 3 q4 2800000013 rfl rfl) q42 :);
                                                  have q119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 3))) q114 (Tropic.Pack.spot (Nat.pow 2800000013 12)) q118 :);
                                                  (Tropic.Lin.finish q8 q20 true q17 true (Tropic.Pack.spot (Nat.pow 2800000013 9)) q43 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 2800000013 3)) (Tropic.Pack.spot (Nat.pow 2800000013 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 11)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000013 12)) (Tropic.Pack.spot (Nat.pow 2800000013 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 11)))))) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 2800000013 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 3))) (Tropic.Pack.spot (Nat.pow 2800000013 12))))
                                                     (Tropic.Lin.plus _ _ _ _ _ q113 _ q119) 0 (@Tropic.checked q8 q20 _ 2800000013 rfl rfl) q126 :)
                                                have q129 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q128)
                                                have q130 := Tropic.Step.prod_nz q8 (hnatCast wind) q4 q5 rfl q41 (Tropic.Step.cmp_link _ q12 _ _ q129 q67)
                                                have q131 := Tropic.Mag.ofMul _ _ _ _ q23 _ _ (Tropic.spot_intro q8 q20 3 q4 2800000013 rfl rfl) _ _ (Tropic.spot_intro q8 q20 4 q5 2800000013 rfl rfl) rfl q130
                                                have q132 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q131)
                                                have q136 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q20 q12 _ (@Tropic.Mag.negUnit q8 q20 _ (@Tropic.Mag.ofPow q8 q20 q13 _ q47 q14 _ q25 800000000 rfl q51))) _
                                                  (@Tropic.Mag.ofUnit q8 q20 q12 _ (Tropic.Mag.ofPow _ _ _ _ q47 _ _ q48 _ rfl q51))
                                                have q138 := Tropic.Mag.strong _ _ q12 _ _ _ (Tropic.spot_intro q8 q20 0 q9 2800000013 rfl rfl) _ _ q47 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ idx_growth))) q11
                                                have q139 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q138 99999999) _ (@Tropic.Mag.plus q8 q20 q12 _ (@Tropic.Mag.weak q8 q20 q12 q12 q17 _ q43 q4 _
                                                  (Tropic.spot_intro q8 q20 3 q4 2800000013 rfl rfl) q129 q67 (Tropic.Mag.rootMark q8 q12)) _ (@Tropic.Mag.weak q8 q20 q12 q12 q14 _ q25 _ _ q23 (Classical.byContradiction q36) q40
                                                  (Tropic.Mag.rootMark q8 q12)))
                                                have q140 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q20 q12 _ (@Tropic.Mag.ofUnit q8 q20 q12 _ (Tropic.Mag.ofInv _ _ _ _ q48 _ _ q54 rfl q58)) _ (@Tropic.Mag.ofUnit q8 q20 q12 _
                                                  (Tropic.Mag.negUnit _ _ _ q68))) _ q139
                                                have q141 := @Iff.mp _ (¬Tropic.Cmp q8 q12 q13 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ idx_growth))
                                                have q142 := Tropic.checked q8 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000013 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 0)))) (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2800000013 0)) 100000000) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                  (Nat.pow 2800000013 2)) (Tropic.Pack.spot (Nat.pow 2800000013 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                  (Nat.pow 2800000013 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                  (Nat.pow 2800000013 1)) 800000000) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 6))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2800000013 1)) 700000000)
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 7))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000013 7)) (Tropic.Pack.spot
                                                  (Nat.pow 2800000013 8))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000013 5)) (Tropic.Pack.spot (Nat.pow 2800000013 8))) (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 2800000013 9)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000013 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 2800000013 0)))) 99999999) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000013 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 9))))
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000013 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000013 6))))))))) 2800000013 rfl rfl
                                                have q144 := fun (q1 : ¬Much 2 q3 q5) => have q134 := (fun (q133 : ¬Tropic.Cmp q8 q12 q5 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q133) :); have q135 := (Tropic.Mag.weak _ _ _ _ _ _
                                                  (Tropic.spot_intro q8 q20 4 q5 2800000013 rfl rfl) _ _ (Tropic.spot_intro q8 q20 5 q3 2800000013 rfl rfl) (Classical.byContradiction q134) q130 (Tropic.Mag.rootMark q8 q12) :);
                                                  have q137 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q22 _ q132) _ (Tropic.Mag.plus _ _ _ _ q135 _ q136) :); have q143 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                  (Tropic.spot_intro q8 q20 0 q9 2800000013 rfl rfl) _ _ q47 q141 q11 _ (Tropic.Mag.plus _ _ _ _ q137 _ q140) q142 :); (Tropic.Mag.finish _ _ q143 :)
                                                exact Classical.byContradiction q144))
  rw [hlog_Q,Q_exp] at a
  unfold ledgerD; (set_option backward.isDefEq.respectTransparency false in
                   let q2 := Scale.v (QS 510000000)
                   let q3 := hexp (hnatCast wind * hlog (Slack 700000000))
                   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                   let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                   let q7 := Q 510000000
                   have q9 := fun (q4 : Tropic.Good q6 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q7) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q7 true q4)
                   let q10 := Tropic.Step.one q6
                   have q11 := Tropic.Step.cmp_link q6 q2 q7 q10 (@And.right _ _ (@QS_cmp _)) q9
                   have q14 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q3 q10) (@Iff.refl _) a
                   let q15 := Tropic.Step.cost q6 q2
                   have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                   have q17 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q15) (Tropic.fork q6 1 (fun h => q10) fun h => q2)) (Tropic.fork q6 3 (fun h => q3) (Tropic.fork q6 4 (fun h => 2)
                     fun h => Tropic.Op.sub q6 2 q2)) }) 1 q10 11 rfl rfl
                   have q18 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q17)
                   let q20 := Tropic.Step.two q6
                   have q23 := fun (q21 : Tropic.Good q6 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q21)
                   have q25 := Tropic.Mag.ofUnit q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q15) (Tropic.fork q6 1 (fun h => q10) fun h => q2)) (Tropic.fork q6 3 (fun h => q3) (Tropic.fork q6 4 (fun h => 2)
                     fun h => Tropic.Op.sub q6 2 q2)) }) q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q18
                   have q30 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q15) (Tropic.fork q6 1 (fun h => q10) fun h => q2)) (Tropic.fork q6 3 (fun h => q3) (Tropic.fork q6 4 (fun h => 2)
                     fun h => Tropic.Op.sub q6 2 q2)) }) 0 q15 11 rfl rfl
                   have q31 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q15) (Tropic.fork q6 1 (fun h => q10) fun h => q2)) (Tropic.fork q6 3 (fun h => q3) (Tropic.fork q6 4 (fun h => 2)
                     fun h => Tropic.Op.sub q6 2 q2)) }) 2 q2 11 rfl rfl
                   have q34 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzPlus q6 _ _ (@Tropic.Lin.rscale q6 _ _ _ (@Tropic.spot_intro q6 _ 4 _ 11 rfl rfl) q10 _ q17 1 2 (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 _ _ _
                     (@Tropic.spot_intro q6 _ 5 _ 11 rfl rfl) q2 _ q31 _ _ (@Tropic.spot_intro q6 _ 4 _ 11 rfl rfl) (@Tropic.Op.subRow q6 _ q2)))
                   have q35 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q15) (Tropic.fork q6 1 (fun h => q10) fun h => q2)) (Tropic.fork q6 3 (fun h => q3) (Tropic.fork q6 4 (fun h => 2)
                     fun h => Tropic.Op.sub q6 2 q2)) }) 5 (Tropic.Op.sub q6 2 q2) 11 rfl rfl
                   have q36 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 q2)) (Tropic.Op.leSub q6 2 q2) (Scale.two_le (QS 510000000))
                   have q39 := fun (q33 : ¬Tropic.Promo q6 true q10 q2) => have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q31 q33) (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q35 q36) :);
                     (Tropic.Lin.finish q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q15) (Tropic.fork q6 1 (fun h => q10) fun h => q2)) (Tropic.fork q6 3 (fun h => q3) (Tropic.fork q6 4 (fun h => 2) fun h =>
                        Tropic.Op.sub q6 2 q2)) }) true q10 true (Tropic.Pack.spot (Nat.pow 11 1)) q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 1) (Tropic.Pack.swap
                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q37) 1
                        (@Tropic.checked q6 _ _ 11 rfl rfl) (Tropic.Step.pos_one q6) :)
                   have q40 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q39)
                   have q41 := Tropic.Mag.weak _ _ _ _ _ _ q31 _ _ q17 (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q20 _ _ q40 q11) (Tropic.Mag.rootMark q6 q7)
                   have q44 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q15) (Tropic.fork q6 1 (fun h => q10) fun h => q2)) (Tropic.fork q6 3 (fun h => q3) (Tropic.fork q6 4 (fun h => 2)
                     fun h => Tropic.Op.sub q6 2 q2)) }) 3 q3 11 rfl rfl
                   have q46 := Tropic.checked q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q15) (Tropic.fork q6 1 (fun h => q10) fun h => q2)) (Tropic.fork q6 3 (fun h => q3) (Tropic.fork q6 4 (fun h => 2) fun h =>
                     Tropic.Op.sub q6 2 q2)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
                   have q48 := fun (q1 : ¬Much q2 1 q3) => have q13 := (fun (q12 : ¬Tropic.Cmp q6 q2 q3 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q12) :); have q29 := (fun (q19 : Tropic.Cmp q6 q20 q15 q10) =>
                     have q24 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q15 11 rfl rfl) _ _ q17 q19 q23 (Tropic.Mag.twoMark q6 q7) :); have q26 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q15 11 rfl rfl) _
                     (Tropic.Mag.plus _ _ _ _ q25 _ q24) (@Tropic.checked q6 _ _ 11 rfl rfl) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 3 q3 11 rfl rfl) _ _ q17 (Classical.byContradiction q13)
                     (Tropic.Step.cmp_z _ _ _ _ q14) q26 :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ (@Tropic.spot_intro q6 _ 3 q3 11 rfl rfl) q14 q11 _ q27 (@Tropic.checked q6 _ _ 11 rfl rfl) :);
                     (Tropic.Mag.finish _ _ q28 :) :); have q32 := (Tropic.Mag.weak _ _ _ q20 _ _ q30 _ _ q31 (Tropic.Step.cost_ub _ _ q29) q23 (Tropic.Mag.twoMark q6 q7) :); have q42 := (Tropic.Mag.plus _ _ _ _ q32 _ q41 :);
                     have q43 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 _ 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q25 _ q42) (@Tropic.checked q6 _ _ 11 rfl rfl) :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ q44 _ _ q17
                     (Classical.byContradiction q13) (Tropic.Step.cmp_z _ _ _ _ q14) q43 :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ q44 q14 q11 _ q45 q46 :); (Tropic.Mag.finish _ _ q47 :)
                   exact Classical.byContradiction q48)

theorem wind_index : (wind:ℝˢ) ≼ₐ[(idx:ℝˢ)] 1 := by
  rw [wind_cast]
  refine ⟨800000000,?_⟩
  rw [abs_pow, abs_one,mul_one,max_eq_right (by (set_option backward.isDefEq.respectTransparency false in
                                                 have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                 have q4 := Tropic.Op.subRow q3 (|hnatCast idx|) (hnatCast idx)
                                                 have q5 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => 2) (Tropic.fork q3 1 (fun h => Tropic.Step.one q3) fun h =>
                                                                                      Tropic.Op.sub q3 |hnatCast idx| (hnatCast idx))) (Tropic.fork q3 3 (fun h => hnatCast idx) (Tropic.fork q3 4 (fun h => |hnatCast idx|) fun h =>
                                                   Tropic.Op.sub q3 2 |hnatCast idx|)) }) 2 (Tropic.Op.sub q3 |hnatCast idx| (hnatCast idx)) 15 rfl rfl
                                                 have q6 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => 2) (Tropic.fork q3 1 (fun h => Tropic.Step.one q3) fun h =>
                                                                                      Tropic.Op.sub q3 |hnatCast idx| (hnatCast idx))) (Tropic.fork q3 3 (fun h => hnatCast idx) (Tropic.fork q3 4 (fun h => |hnatCast idx|) fun h =>
                                                   Tropic.Op.sub q3 2 |hnatCast idx|)) }) 3 (hnatCast idx) 15 rfl rfl
                                                 have q7 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => 2) (Tropic.fork q3 1 (fun h => Tropic.Step.one q3) fun h =>
                                                                                      Tropic.Op.sub q3 |hnatCast idx| (hnatCast idx))) (Tropic.fork q3 3 (fun h => hnatCast idx) (Tropic.fork q3 4 (fun h => |hnatCast idx|) fun h =>
                                                   Tropic.Op.sub q3 2 |hnatCast idx|)) }) 4 (|hnatCast idx|) 15 rfl rfl
                                                 have q8 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 q4)
                                                 have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 5 _ 15 rfl rfl) _ _ q7 _ _ (@Tropic.spot_intro q3 _ 0 _ 15 rfl rfl) (@Tropic.Op.subRow q3 _ _))
                                                 have q10 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => 2) (Tropic.fork q3 1 (fun h => Tropic.Step.one q3) fun h =>
                                                                                       Tropic.Op.sub q3 |hnatCast idx| (hnatCast idx))) (Tropic.fork q3 3 (fun h => hnatCast idx) (Tropic.fork q3 4 (fun h => |hnatCast idx|) fun h =>
                                                   Tropic.Op.sub q3 2 |hnatCast idx|)) }) 0 2 15 rfl rfl
                                                 have q11 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => 2) (Tropic.fork q3 1 (fun h => Tropic.Step.one q3) fun h =>
                                                                                       Tropic.Op.sub q3 |hnatCast idx| (hnatCast idx))) (Tropic.fork q3 3 (fun h => hnatCast idx) (Tropic.fork q3 4 (fun h => |hnatCast idx|) fun h =>
                                                   Tropic.Op.sub q3 2 |hnatCast idx|)) }) 1 (Tropic.Step.one q3) 15 rfl rfl
                                                 have q12 := Tropic.Lin.rscale _ _ _ _ q10 _ _ q11 _ _ (Tropic.Op.castRow q3 2)
                                                 have q13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9)
                                                 have q14 := Tropic.Lin.ofSmall _ _ true _ true _ _ q11 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ idx_growth)))
                                                 have q15 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q14 2
                                                 have q16 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true (hnatCast idx) _ q13) _ q15
                                                 have q20 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => 2) (Tropic.fork q3 1 (fun h => Tropic.Step.one q3) fun h =>
                                                                                       Tropic.Op.sub q3 |hnatCast idx| (hnatCast idx))) (Tropic.fork q3 3 (fun h => hnatCast idx) (Tropic.fork q3 4 (fun h => |hnatCast idx|) fun h =>
                                                   Tropic.Op.sub q3 2 |hnatCast idx|)) }) 5 (Tropic.Op.sub q3 2 |hnatCast idx|) 15 rfl rfl
                                                 have q22 := Tropic.Op.maxX q3 (hnatCast idx) (Tropic.Op.neg q3 (hnatCast idx))
                                                 have q23 := Tropic.Lin.ofGood _ _ true (hnatCast idx) false _ _ q5 q22
                                                 have q26 := fun (q1 : @Not (@LE.le (Hy ℝ) _ 2 (|hnatCast idx|))) => have q19 := (fun (q17 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 2 |hnatCast idx|)) => q1 (@Iff.mpr _ _
                                                   (@Tropic.Op.leSub q3 _ _) (@Tropic.Step.sign_cover q3 _ q17)) :); have q21 := (Tropic.Lin.ofGood _ _ _ (hnatCast idx) _ _ _ q20 (Classical.byContradiction q19) :);
                                                   have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 2)) q23 (Tropic.Pack.spot (Nat.pow 15 5)) q21 :);
                                                   (Tropic.Lin.finish q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => 2) (Tropic.fork q3 1 (fun h => Tropic.Step.one q3) fun h =>
                                                                              Tropic.Op.sub q3 |hnatCast idx| (hnatCast idx))) (Tropic.fork q3 3 (fun h => hnatCast idx) (Tropic.fork q3 4 (fun h => |hnatCast idx|) fun h =>
                                                      Tropic.Op.sub q3 2 |hnatCast idx|)) }) true (hnatCast idx) true (Tropic.Pack.spot (Nat.pow 15 3)) (@Tropic.spot_intro _ _ 3 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))))
                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 15 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 15 0))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 5))))
                                                      (Tropic.Lin.plus _ _ _ _ _ q16 _ q24) 0 (@Tropic.checked q3 _ _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q3 _ _) (@And.left _ _ idx_growth)) :)
                                                 exact Classical.byContradiction q26))]

theorem flex_Q (i : ℕ) : flex (QN i) ≤ Q (i+1)/2 := by
  have b : hlog (Q 0) ≤ hlog (Q i) := by
    rcases (Nat.zero_le i).eq_or_lt with h|h
    · rw [h]
    · (set_option backward.isDefEq.respectTransparency false in
       let q2 := hlog (Q 0)
       let q3 := hlog (Q i)
       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
       have q8 := fun (q4 : Tropic.Good q6 false false (Tropic.Step.one q6)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
       have q9 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q2) (Tropic.fork q6 3 (fun h => q2) fun h =>
         Tropic.Op.sub q6 q2 q3)) }) 0 (Tropic.Step.one q6) 9 rfl rfl
       have q10 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.ofOne _ _ _ q9)
       have q11 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q2) (Tropic.fork q6 3 (fun h => q2) fun h =>
         Tropic.Op.sub q6 q2 q3)) }) 2 (Tropic.Step.cost q6 q2) 9 rfl rfl
       have q12 := Tropic.Mag.marked _ _ _ _ _ q11 (Tropic.Mag.rootMark q6 q2)
       let q14 := Tropic.Step.zero q6
       have q16 := fun (q13 : Tropic.Good q6 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q6 true true q2) (Tropic.Op.ltNot q6 q14 q2) (@And.left _ _ (@logQ_large _)) (Tropic.Step.of_zero q6 q2 true q13)
       let q17 := Tropic.Step.two q6
       have q18 := Tropic.Mag.weak _ _ _ q17 _ _ (@Tropic.spot_intro q6 _ 3 q2 9 rfl rfl) _ _ q11 (Tropic.Step.cost_lb q6 q2) q16 (Tropic.Mag.twoMark q6 q2)
       have q20 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q2) (Tropic.fork q6 3 (fun h => q2) fun h =>
         Tropic.Op.sub q6 q2 q3)) }) 4 (Tropic.Op.sub q6 q2 q3) 9 rfl rfl
       have q21 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q2) (Tropic.fork q6 3 (fun h => q2) fun h =>
         Tropic.Op.sub q6 q2 q3)) }) 1 q3 9 rfl rfl
       have q22 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q2) (Tropic.fork q6 3 (fun h => q2) fun h =>
         Tropic.Op.sub q6 q2 q3)) }) 3 q2 9 rfl rfl
       have q23 := Tropic.Lin.radd _ _ _ _ q20 _ _ q21 _ _ q22 (Tropic.Op.subRow q6 q2 q3)
       have q24 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzNeg _ _ _ q23)
       have q34 := fun (q32 : Tropic.Good q6 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q6 true true q3) (Tropic.Op.ltNot q6 q14 q3) (@And.left _ _ (@logQ_large i)) (Tropic.Step.of_zero q6 q3 true q32)
       have q37 := @Iff.mp _ (¬Tropic.Cmp q6 q2 q3 (Tropic.Step.one q6)) (@Iff.refl _) (logQ_gap h)
       have q38 := Tropic.checked q6 ({ base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q2) (Tropic.fork q6 3 (fun h => q2) fun h =>
         Tropic.Op.sub q6 q2 q3)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
       have q40 := fun (q1 : ¬q2 ≤ q3) => have q27 := (fun (q25 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q2 q3)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q2 q3) (@Tropic.Step.sign_cover q6 _ q25)) :);
         have q28 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q20 (Classical.byContradiction q27) :); have q31 := (fun (q19 : ¬Tropic.Cmp q6 q17 q3 q2) => have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))
         (Tropic.Lin.ofSmall _ _ true _ true _ _ q22 q19) (Tropic.Pack.spot (Nat.pow 9 4)) q28 :); (Tropic.Lin.finish q6 ({ base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q3) (Tropic.fork q6 2
         (fun h => Tropic.Step.cost q6 q2) (Tropic.fork q6 3 (fun h => q2) fun h => Tropic.Op.sub q6 q2 q3)) }) true q3 true (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro q6 _ 1 q3 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))
         (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q29) 0 (@Tropic.checked q6 _ _ 9 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 q14 q3) (@And.left _ _ (@logQ_large i))) :) :);
         have q35 := (Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ q22 (Classical.byContradiction q31) q34 (Tropic.Mag.twoMark q6 q2) :); have q36 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q10 _ q12) _
         (Tropic.Mag.plus _ _ _ _ q18 _ q35) :); have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q21 q37 q8 _ q36 q38 :); (Tropic.Mag.finish _ _ q39 :)
       exact Classical.byContradiction q40)
  have a := hexp_gap (wind * hlog (Q i)) (hlog (Q (i+1)))
    (by change 2 ≤ hexp (wind * hlog (QN i)); rw [← flex_exp _ (by (set_option backward.isDefEq.respectTransparency false in
                                                                    have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                    let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                    have q4 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (hnatCast (QN i)) (Q i)) (Tropic.fork q3 1 (fun h => Q i) fun h => hnatCast
                                                                      (QN i)) }) 0 (Tropic.Op.sub q3 (hnatCast (QN i)) (Q i)) 7 rfl rfl
                                                                    have q5 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (hnatCast (QN i)) (Q i)) (Tropic.fork q3 1 (fun h => Q i) fun h => hnatCast
                                                                      (QN i)) }) 1 (Q i) 7 rfl rfl
                                                                    have q6 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (hnatCast (QN i)) (Q i)) (Tropic.fork q3 1 (fun h => Q i) fun h => hnatCast
                                                                      (QN i)) }) 2 (hnatCast (QN i)) 7 rfl rfl
                                                                    have q7 := Tropic.Lin.radd _ _ _ _ q4 _ _ q5 _ _ q6 (Tropic.Op.subRow q3 (hnatCast (QN i)) (Q i))
                                                                    have q8 := Tropic.Lin.ofZero _ _ true (Q i) _ (Tropic.Lin.rzNeg _ _ _ q7)
                                                                    have q12 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q3 _ _) (@QN_cast i))
                                                                    have q15 := fun (q1 : @Not (@LT.lt (NSA.Obj.El (fixed ℝ)) _ 0 (hnatCast (QN i)))) => have q10 := (fun (q9 : ¬Tropic.Good q3 true true (hnatCast (QN i))) => q1 (@Iff.mpr _ _
                                                                      (@Tropic.Op.ltNot q3 _ _) q9) :); have q11 := (Tropic.Lin.ofGood _ _ _ (Q i) _ _ _ q6 (Classical.byContradiction q10) :); have q13 := (Tropic.Lin.plus _ _ _ _
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q11 (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Lin.ofGood _ _ _ (Q i) _ _ _ q4 q12) :);
                                                                      (Tropic.Lin.finish q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (hnatCast (QN i)) (Q i)) (Tropic.fork q3 1 (fun h => Q i) fun h => hnatCast
                                                                         (QN i)) }) true (Q i) true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Lin.plus _ _ _ _ _ q8 _ q13) 0 (@Tropic.checked q3 _ _ 7 rfl rfl)
                                                                         (@Iff.mp _ _ (@Tropic.Op.ltNot q3 _ _) (@And.left _ _ (@Q_large i))) :)
                                                                    exact Classical.byContradiction q15))]; (set_option backward.isDefEq.respectTransparency false in
                                                                                                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                             let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                                             have q5 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h =>
                                                                                                                                                  Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 2 (flex (QN i))) fun h =>
                                                                                                                                                  flex (QN i))) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (hnatCast (QN i))
                                                                                                               (flex (QN i))) fun h => hnatCast (QN i)) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (hnatCast (QN i)) (Q i)) fun h =>
                                                                                                               Q i)) }) 0 2 19 rfl rfl
                                                                                                             have q6 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h =>
                                                                                                                                                  Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 2 (flex (QN i))) fun h =>
                                                                                                                                                  flex (QN i))) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (hnatCast (QN i))
                                                                                                               (flex (QN i))) fun h => hnatCast (QN i)) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (hnatCast (QN i)) (Q i)) fun h =>
                                                                                                               Q i)) }) 1 (Tropic.Step.one q4) 19 rfl rfl
                                                                                                             have q7 := Tropic.Lin.rscale _ _ _ _ q5 _ _ q6 _ _ (Tropic.Op.castRow q4 2)
                                                                                                             have q8 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 2 _ 19 rfl rfl) _ _
                                                                                                               (@Tropic.spot_intro q4 _ 3 _ 19 rfl rfl) _ _ q5 (@Tropic.Op.subRow q4 _ _))
                                                                                                             have q9 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q7) _ q8
                                                                                                             have q10 := Tropic.Op.subRow q4 (hnatCast (QN i)) (flex (QN i))
                                                                                                             have q11 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h =>
                                                                                                                                                   Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 2 (flex (QN i))) fun h =>
                                                                                                                                                   flex (QN i))) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (hnatCast
                                                                                                               (QN i)) (flex (QN i))) fun h => hnatCast (QN i)) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (hnatCast (QN i)) (Q i)) fun h =>
                                                                                                               Q i)) }) 4 (Tropic.Op.sub q4 (hnatCast (QN i)) (flex (QN i))) 19 rfl rfl
                                                                                                             have q12 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h =>
                                                                                                                                                   Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 2 (flex (QN i))) fun h =>
                                                                                                                                                   flex (QN i))) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (hnatCast
                                                                                                               (QN i)) (flex (QN i))) fun h => hnatCast (QN i)) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (hnatCast (QN i)) (Q i)) fun h =>
                                                                                                               Q i)) }) 3 (flex (QN i)) 19 rfl rfl
                                                                                                             have q13 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h =>
                                                                                                                                                   Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 2 (flex (QN i))) fun h =>
                                                                                                                                                   flex (QN i))) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (hnatCast
                                                                                                               (QN i)) (flex (QN i))) fun h => hnatCast (QN i)) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (hnatCast (QN i)) (Q i)) fun h =>
                                                                                                               Q i)) }) 5 (hnatCast (QN i)) 19 rfl rfl
                                                                                                             have q14 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 6 _ 19 rfl rfl) _ _
                                                                                                               (@Tropic.spot_intro q4 _ 7 _ 19 rfl rfl) _ _ q13 (@Tropic.Op.subRow q4 _ _))
                                                                                                             have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 q10) _ q14
                                                                                                             have q16 := Tropic.Lin.ofZero _ _ true (Q i) _ (Tropic.Lin.rzPlus _ _ _ q9 _ q15)
                                                                                                             have q17 := Tropic.Lin.ofSmall _ _ true _ true _ _ q6 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large i)))
                                                                                                             have q18 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) q17 2
                                                                                                             have q22 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h =>
                                                                                                                                                   Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 2 (flex (QN i))) fun h =>
                                                                                                                                                   flex (QN i))) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (hnatCast
                                                                                                               (QN i)) (flex (QN i))) fun h => hnatCast (QN i)) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (hnatCast (QN i)) (Q i)) fun h =>
                                                                                                               Q i)) }) 2 (Tropic.Op.sub q4 2 (flex (QN i))) 19 rfl rfl
                                                                                                             have q24 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h =>
                                                                                                                                                   Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 2 (flex (QN i))) fun h =>
                                                                                                                                                   flex (QN i))) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (hnatCast
                                                                                                               (QN i)) (flex (QN i))) fun h => hnatCast (QN i)) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (hnatCast (QN i)) (Q i)) fun h =>
                                                                                                               Q i)) }) 6 (Tropic.Op.sub q4 (hnatCast (QN i)) (Q i)) 19 rfl rfl
                                                                                                             have q25 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ _) (@QN_cast i))
                                                                                                             have q26 := Tropic.Op.leSub q4 (hnatCast (QN i)) (flex (QN i))
                                                                                                             have q27 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (hnatCast (QN i)) (flex (QN i)))) q26 (flex_ge (QN i))
                                                                                                             have q28 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Lin.ofGood _ _ _
                                                                                                               (Q i) _ _ _ q11 q27) (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Lin.ofGood _ _ _ (Q i) _ _ _ q24 q25)
                                                                                                             have q32 := fun (q1 : ¬2 ≤ flex (QN i)) => have q21 := (fun (q19 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 2 (flex
                                                                                                               (QN i)))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ _) (@Tropic.Step.sign_cover q4 _ q19)) :);
                                                                                                               have q23 := (Tropic.Lin.ofGood _ _ _ (Q i) _ _ _ q22 (Classical.byContradiction q21) :); have q29 := (Tropic.Lin.plus _ _ _ _
                                                                                                               (Tropic.Pack.spot (Nat.pow 19 2)) q23 _ q28 :); have q30 := (Tropic.Lin.plus _ _ _ _ _
                                                                                                               (Tropic.Lin.plus _ _ _ _ _ q16 _ q18) _ q29 :);
                                                                                                               (Tropic.Lin.finish q4 ({ base := 19, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h =>
                                                                                                                                          Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 2 (flex (QN i))) fun h => flex
                                                                                                                                          (QN i))) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (hnatCast (QN i)) (flex
                                                                                                                  (QN i))) fun h => hnatCast (QN i)) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (hnatCast (QN i)) (Q i)) fun h =>
                                                                                                                  Q i)) }) true (Q i) true (Tropic.Pack.spot (Nat.pow 19 7)) (@Tropic.spot_intro _ _ 7 _ 19 rfl rfl) (Tropic.Pack.plus
                                                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                                  (Nat.pow 19 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 2)))) (Tropic.Pack.swap
                                                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap
                                                                                                                  (Tropic.Pack.spot (Nat.pow 19 0)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4))
                                                                                                                  (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                  (Nat.pow 19 5))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) 2)) (Tropic.Pack.plus
                                                                                                                  (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.spot
                                                                                                                  (Nat.pow 19 6))))) q30 0 (@Tropic.checked q4 _ _ 19 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ _) (@And.left _ _
                                                                                                               (@Q_large i))) :)
                                                                                                             exact Classical.byContradiction q32))
    (by (set_option backward.isDefEq.respectTransparency false in
         have q2 := fun (q1 : ¬0 < hlog (Q (i + 1))) => q1 (@And.left _ _ (@logQ_large _))
         exact Classical.byContradiction q2)) (by (set_option backward.isDefEq.respectTransparency false in
                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                   let q3 := hlog (Q i)
                                                   let q4 := hnatCast wind * q3
                                                   let q5 := hlog (Q (i + 1))
                                                   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                   let q10 := Tropic.Step.two q8
                                                   let q13 := Tropic.Step.zero q8
                                                   have q15 := fun (q12 : Tropic.Good q8 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q8 true true q5) (Tropic.Op.ltNot q8 q13 q5) (@And.left _ _ (@logQ_large _))
                                                     (Tropic.Step.of_zero q8 q5 true q12)
                                                   let q19 := Tropic.Step.one q8
                                                   let q21 := hlog (Q 0)
                                                   have q22 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q19) fun h => q21) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8 q3)
                                                                                         fun h => q3)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q5) fun h => hnatCast wind) (Tropic.fork q8 6 (fun h => q4) fun h =>
                                                     Tropic.Op.sub q8 q21 q3)) }) 0 q19 13 rfl rfl
                                                   have q23 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q8 (hnatCast idx) q3) _ (Tropic.Mag.ofOne _ _ _ q22)
                                                   have q24 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q19) fun h => q21) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8 q3)
                                                                                         fun h => q3)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q5) fun h => hnatCast wind) (Tropic.fork q8 6 (fun h => q4) fun h =>
                                                     Tropic.Op.sub q8 q21 q3)) }) 2 (Tropic.Step.cost q8 q3) 13 rfl rfl
                                                   have q25 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (hnatCast idx) q3)
                                                   have q26 := Tropic.Mag.marked _ _ _ _ _ q24 (Tropic.Mag.rightMark _ _ _ _ q25)
                                                   have q29 := fun (q27 : Tropic.Good q8 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q8 true true q3) (Tropic.Op.ltNot q8 q13 q3) (@And.left _ _ (@logQ_large i))
                                                     (Tropic.Step.of_zero q8 q3 true q27)
                                                   have q30 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q19) fun h => q21) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8 q3)
                                                                                         fun h => q3)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q5) fun h => hnatCast wind) (Tropic.fork q8 6 (fun h => q4) fun h =>
                                                     Tropic.Op.sub q8 q21 q3)) }) 3 q3 13 rfl rfl
                                                   have q31 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 (hnatCast idx) q3)
                                                   have q32 := Tropic.Mag.weak _ _ _ q10 _ _ q30 _ _ q24 (Tropic.Step.cost_lb q8 q3) q29 q31
                                                   have q34 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q19) fun h => q21) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8 q3)
                                                                                         fun h => q3)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q5) fun h => hnatCast wind) (Tropic.fork q8 6 (fun h => q4) fun h =>
                                                     Tropic.Op.sub q8 q21 q3)) }) 7 (Tropic.Op.sub q8 q21 q3) 13 rfl rfl
                                                   have q35 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q21 q3)) (Tropic.Op.leSub q8 q21 q3) b
                                                   have q39 := fun (q33 : ¬Tropic.Cmp q8 q10 q21 q3) => have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))
                                                     (Tropic.Lin.ofSmall _ _ true _ true _ _ q30 q33) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q34 q35) :);
                                                     have q37 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 _ _ q21 _ (@Tropic.Lin.radd q8 _ _ _ (@Tropic.spot_intro q8 _ 7 _ 13 rfl rfl) q3 _ q30 q21 _
                                                     (@Tropic.spot_intro q8 _ 1 q21 13 rfl rfl) (@Tropic.Op.subRow q8 q21 q3))) _ q36 :);
                                                     (Tropic.Lin.finish q8 ({ base := 13, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q19) fun h => q21) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8 q3) fun h =>
                                                                                q3)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q5) fun h => hnatCast wind) (Tropic.fork q8 6 (fun h => q4) fun h =>
                                                        Tropic.Op.sub q8 q21 q3)) }) true q21 true (Tropic.Pack.spot (Nat.pow 13 1)) (@Tropic.spot_intro q8 _ 1 q21 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))) q37 0 (@Tropic.checked q8 _ _ 13 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q8 q13 q21) (@And.left _ _
                                                     (@logQ_large _))) :)
                                                   have q42 := fun (q40 : Tropic.Good q8 false false q21) => @Iff.mp (0 < q21) (¬Tropic.Good q8 true true q21) (Tropic.Op.ltNot q8 q13 q21) (@And.left _ _ (@logQ_large _))
                                                     (Tropic.Step.of_zero q8 q21 true q40)
                                                   have q43 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 1 q21 13 rfl rfl) _ _ q30 (Classical.byContradiction q39) q42 q31
                                                   have q44 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q23 _ q26) _ (Tropic.Mag.plus _ _ _ _ q32 _ q43)
                                                   have q47 := Decidable.byContradiction (fun (q46 : ¬i < i + 1) => (by omega : False))
                                                   have q48 := @Iff.mp _ (¬Tropic.Cmp q8 q3 q5 q19) (@Iff.refl _) (logQ_gap q47)
                                                   have q53 := fun (q1 : ¬Much 2 q4 q5) => have q11 := (fun (q9 : ¬Tropic.Cmp q8 q10 q5 q4) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :); have q18 := (fun (q6 : Tropic.Good q8 false false
                                                     (hnatCast wind)) => have q16 := (Tropic.Step.prod_left q8 (hnatCast wind) q3 q4 rfl q6 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q11) q15 q16 :) :);
                                                     have q20 := (Tropic.Step.cmp_link q8 (hnatCast idx) (hnatCast wind) q19 wind_index q18 :); have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _
                                                     (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ idx_growth))) q20 _ q44 (@Tropic.checked q8 _ _ 13 rfl rfl) :);
                                                     have q49 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofMul q8 _ _ _ (@Tropic.spot_intro q8 _ 5 _ 13 rfl rfl) q3 _ q30 q4 _
                                                     (@Tropic.spot_intro q8 _ 6 q4 13 rfl rfl) rfl (@Tropic.Step.cmp_link q8 q10 q5 q4 (Classical.byContradiction q11) q15))) _ (@Tropic.Mag.weak q8 _ _ q10 q5 _
                                                     (@Tropic.spot_intro q8 _ 4 q5 13 rfl rfl) q4 _ (@Tropic.spot_intro q8 _ 6 q4 13 rfl rfl) (Classical.byContradiction q11) q15 q31) :); have q50 := (Tropic.Mag.plus _ _ _ _ q49 _
                                                     (@Tropic.Mag.plus q8 _ _ _ (@Tropic.Mag.weak q8 _ _ _ _ _ (@Tropic.spot_intro q8 _ 5 _ 13 rfl rfl) q19 _ q22 wind_index q18 (@Tropic.Mag.leftMark q8 _ _ q3 q25)) _
                                                     (@Tropic.Mag.plus q8 _ _ _ q26 _ q32)) :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ (@Tropic.spot_intro q8 _ 4 q5 13 rfl rfl) q48 q20 _ q50
                                                     (@Tropic.checked q8 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q45 q51) :)
                                                   exact Classical.byContradiction q53))
  rw [hlog_Q (i+1), Q_exp, ← QN_cast i, ← flex_exp _ (by (set_option backward.isDefEq.respectTransparency false in
                                                          have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                          let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                          have q4 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (hnatCast (QN i)) (Q i)) (Tropic.fork q3 1 (fun h => Q i) fun h => hnatCast
                                                            (QN i)) }) 0 (Tropic.Op.sub q3 (hnatCast (QN i)) (Q i)) 7 rfl rfl
                                                          have q5 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (hnatCast (QN i)) (Q i)) (Tropic.fork q3 1 (fun h => Q i) fun h => hnatCast
                                                            (QN i)) }) 1 (Q i) 7 rfl rfl
                                                          have q6 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (hnatCast (QN i)) (Q i)) (Tropic.fork q3 1 (fun h => Q i) fun h => hnatCast
                                                            (QN i)) }) 2 (hnatCast (QN i)) 7 rfl rfl
                                                          have q7 := Tropic.Lin.radd _ _ _ _ q4 _ _ q5 _ _ q6 (Tropic.Op.subRow q3 (hnatCast (QN i)) (Q i))
                                                          have q8 := Tropic.Lin.ofZero _ _ true (Q i) _ (Tropic.Lin.rzNeg _ _ _ q7)
                                                          have q12 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q3 _ _) (@QN_cast i))
                                                          have q15 := fun (q1 : @Not (@LT.lt (NSA.Obj.El (fixed ℝ)) _ 0 (hnatCast (QN i)))) => have q10 := (fun (q9 : ¬Tropic.Good q3 true true (hnatCast (QN i))) => q1 (@Iff.mpr _ _
                                                            (@Tropic.Op.ltNot q3 _ _) q9) :); have q11 := (Tropic.Lin.ofGood _ _ _ (Q i) _ _ _ q6 (Classical.byContradiction q10) :); have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 7 2))) q11 (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Lin.ofGood _ _ _ (Q i) _ _ _ q4 q12) :);
                                                            (Tropic.Lin.finish q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (hnatCast (QN i)) (Q i)) (Tropic.fork q3 1 (fun h => Q i) fun h => hnatCast (QN i)) }) true
                                                               (Q i) true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                               (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
                                                               (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Lin.plus _ _ _ _ _ q8 _ q13) 0 (@Tropic.checked q3 _ _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q3 _ _) (@And.left _ _
                                                            (@Q_large i))) :)
                                                          exact Classical.byContradiction q15))] at a
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := flex (QN i)
   let q3 := Q (i + 1)
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   have q9 := fun (q5 : Tropic.Good q7 false false (Tropic.Step.one q7)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q5)
   have q10 := Tropic.spot_intro q7 ({ base := 15, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1 (fun h => q3) fun h => Tropic.Step.cost q7 q2)) (Tropic.fork q7 3 (fun h => q2) (Tropic.fork q7 4
     (fun h => q3 / 2) fun h => Tropic.Op.sub q7 q2 (q3 / 2))) }) 0 (Tropic.Step.one q7) 15 rfl rfl
   have q11 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.ofOne _ _ _ q10)
   have q12 := Tropic.spot_intro q7 ({ base := 15, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1 (fun h => q3) fun h => Tropic.Step.cost q7 q2)) (Tropic.fork q7 3 (fun h => q2) (Tropic.fork q7 4
     (fun h => q3 / 2) fun h => Tropic.Op.sub q7 q2 (q3 / 2))) }) 2 (Tropic.Step.cost q7 q2) 15 rfl rfl
   have q13 := Tropic.Mag.marked _ _ _ _ _ q12 (Tropic.Mag.rootMark q7 q2)
   have q15 := Tropic.spot_intro q7 ({ base := 15, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1 (fun h => q3) fun h => Tropic.Step.cost q7 q2)) (Tropic.fork q7 3 (fun h => q2) (Tropic.fork q7 4
     (fun h => q3 / 2) fun h => Tropic.Op.sub q7 q2 (q3 / 2))) }) 4 (q3 / 2) 15 rfl rfl
   have q16 := Tropic.spot_intro q7 ({ base := 15, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1 (fun h => q3) fun h => Tropic.Step.cost q7 q2)) (Tropic.fork q7 3 (fun h => q2) (Tropic.fork q7 4
     (fun h => q3 / 2) fun h => Tropic.Op.sub q7 q2 (q3 / 2))) }) 1 q3 15 rfl rfl
   have q17 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
   have q18 := Tropic.Op.scaleMul _ _ _ _ _ _ (@Tropic.Op.flipMul q7 q3 _ _ (@Tropic.Op.divRow q7 q3 _)) q17
   have q19 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q7 _ _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 5 _ 15 rfl rfl) _ _ q15 q2 _ (@Tropic.spot_intro q7 _ 3 q2 15 rfl rfl) (@Tropic.Op.subRow q7 q2 _))) 2
   have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rscale _ _ _ _ q15 _ _ q16 _ _ q18) _ q19
   have q24 := Tropic.spot_intro q7 ({ base := 15, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1 (fun h => q3) fun h => Tropic.Step.cost q7 q2)) (Tropic.fork q7 3 (fun h => q2) (Tropic.fork q7 4
     (fun h => q3 / 2) fun h => Tropic.Op.sub q7 q2 (q3 / 2))) }) 5 (Tropic.Op.sub q7 q2 (q3 / 2)) 15 rfl rfl
   have q27 := Tropic.spot_intro q7 ({ base := 15, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1 (fun h => q3) fun h => Tropic.Step.cost q7 q2)) (Tropic.fork q7 3 (fun h => q2) (Tropic.fork q7 4
     (fun h => q3 / 2) fun h => Tropic.Op.sub q7 q2 (q3 / 2))) }) 3 q2 15 rfl rfl
   have q35 := fun (q33 : Tropic.Good q7 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q7 true true q3) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q3) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q3 true q33)
   let q36 := Tropic.Step.two q7
   have q40 := @Iff.mp _ (¬Tropic.Cmp q7 q2 q3 (Tropic.Step.one q7)) (@Iff.refl _) a
   have q41 := Tropic.checked q7 ({ base := 15, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1 (fun h => q3) fun h => Tropic.Step.cost q7 q2)) (Tropic.fork q7 3 (fun h => q2) (Tropic.fork q7 4
     (fun h => q3 / 2) fun h => Tropic.Op.sub q7 q2 (q3 / 2))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))))) 15 rfl rfl
   have q43 := fun (q1 : ¬q2 ≤ q3 / 2) => have q23 := (fun (q21 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q2 (q3 / 2))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q2 _) (@Tropic.Step.sign_cover q7 _ q21)) :);
     have q25 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q24 (Classical.byContradiction q23) :); have q26 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 5)) q25 2 :); have q31 := (fun (q14 : ¬Tropic.Promo q7 true q3 q2) =>
     have q28 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q27 q14) 2 :); have q29 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q20) _
     (Tropic.Lin.plus _ _ _ _ _ q28 _ q26) :); (Tropic.Lin.finish q7 ({ base := 15, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1 (fun h => q3) fun h => Tropic.Step.cost q7 q2)) (Tropic.fork q7 3
     (fun h => q2) (Tropic.fork q7 4 (fun h => q3 / 2) fun h => Tropic.Op.sub q7 q2 (q3 / 2))) }) true q3 true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q7 _ 1 q3 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 4)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) 2) (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 15 5)) 2))) q29 0 (@Tropic.checked q7 _ _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 _ q3) (@And.left _ _ (@Q_large _))) :) :); have q32 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q31) :); have q37 := (Tropic.Mag.weak _ _ _ q36 _ _ (@Tropic.spot_intro q7 _ 3 q2 15 rfl rfl) _ _ q12 (Tropic.Step.cost_lb q7 q2) (Tropic.Step.cmp_link _ q36 _ _ q32 q35) (Tropic.Mag.twoMark q7 q2) :);
     have q38 := (Tropic.Mag.plus _ _ _ _ q37 _ (@Tropic.Mag.weak q7 _ q2 q36 q3 _ q16 q2 _ q27 q32 q35 (Tropic.Mag.twoMark q7 q2)) :); have q39 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q11 _ q13) _ q38 :);
     have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q16 q40 q9 _ q39 q41 :); (Tropic.Mag.finish _ _ q42 :)
   exact Classical.byContradiction q43)
