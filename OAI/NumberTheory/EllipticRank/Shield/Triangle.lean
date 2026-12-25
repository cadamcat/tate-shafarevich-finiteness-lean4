-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Shield.Stencil

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas
set_option synthInstance.maxSize 4096

section
variable {G : Scale} {κ : Sig G} {C : HX G κ} {X : C.Obj} {f : X.End} {V : X.Sub}

lemma invariant_set (h : f.Bijective) (r : f.image V ≤ V) :
    f.image V = V :=
  Obj.Sub.eq_of_le_of_dim_ge r (h.1.dim_image _).ge

lemma mem_invariant (h : f.Bijective) (r : f.image V ≤ V) {x : X.El ⊤} :
    f x ∈ₕ V ↔ x ∈ₕ V := by
  simpa only [invariant_set h r] using (h.1.apply_mem_image (x := x) (U := V))

end

namespace Deck
variable {plain : Bool} {z : Plates plain} [HIdx z.L] (t : Deck z)

abbrev W := (t.w : ℤˢ) • (1 : zMat z.L)

lemma front_W : z.front t.W = z.natMat t.w := by
  unfold W
  (suffices q0 : ∀ (capture : Type) (capture_1 : StationField) (capture_2 : Nat) (capture_3 : DecidableEq capture), @Eq (Matrix capture capture capture_1.K) (@Matrix.map capture capture Int capture_1.K (@HSMul.hSMul Int
     (Matrix capture capture Int) (Matrix capture capture Int) (@instHSMul Int (Matrix capture capture Int) (@Matrix.smul capture capture Int Int (@instSMulOfMul Int Int.instMul))) (@Nat.cast Int instNatCastInt capture_2) (@OfNat.ofNat
     (Matrix capture capture Int) (nat_lit 1) (@One.toOfNat1 (Matrix capture capture Int) (@Matrix.one capture Int capture_3 (@MulZeroClass.toZero Int (@instMulZeroClassOfSemiring Int Int.instSemiring)) (@AddMonoidWithOne.toOne Int
     (@AddGroupWithOne.toAddMonoidWithOne Int (@Ring.toAddGroupWithOne Int Int.instRing))))))) (@DFunLike.coe (@RingHom Int capture_1.K (@Semiring.toNonAssocSemiring Int Int.instSemiring) (@NonAssocRing.toNonAssocSemiring capture_1.K
     (@NonAssocCommRing.toNonAssocRing capture_1.K (@CommRing.toNonAssocCommRing capture_1.K (@Field.toCommRing capture_1.K capture_1.field))))) Int (fun (x : Int) => capture_1.K) (@RingHom.instFunLike Int capture_1.K
     (@Semiring.toNonAssocSemiring Int Int.instSemiring) (@NonAssocRing.toNonAssocSemiring capture_1.K (@NonAssocCommRing.toNonAssocRing capture_1.K (@CommRing.toNonAssocCommRing capture_1.K
     (@Field.toCommRing capture_1.K capture_1.field))))) (@Int.castRingHom capture_1.K (@NonAssocCommRing.toNonAssocRing capture_1.K (@CommRing.toNonAssocCommRing capture_1.K (@Field.toCommRing capture_1.K capture_1.field))))))
     (@HSMul.hSMul capture_1.K (Matrix capture capture capture_1.K) (Matrix capture capture capture_1.K) (@instHSMul capture_1.K (Matrix capture capture capture_1.K) (@Matrix.smul capture capture capture_1.K capture_1.K
     (@instSMulOfMul capture_1.K (@Distrib.toMul capture_1.K (@instDistribOfSemiring capture_1.K (@DivisionSemiring.toSemiring capture_1.K (@Semifield.toDivisionSemiring capture_1.K (@Field.toSemifield capture_1.K capture_1.field))))))))
     (@Nat.cast capture_1.K (@AddMonoidWithOne.toNatCast capture_1.K (@AddGroupWithOne.toAddMonoidWithOne capture_1.K (@Ring.toAddGroupWithOne capture_1.K (@DivisionRing.toRing capture_1.K
     (@Field.toDivisionRing capture_1.K capture_1.field))))) capture_2) (@OfNat.ofNat (Matrix capture capture capture_1.K) (nat_lit 1) (@One.toOfNat1 (Matrix capture capture capture_1.K) (@Matrix.one capture capture_1.K (fun
     (a b : capture) => Classical.propDecidable (@Eq capture a b)) (@MulZeroClass.toZero capture_1.K (@instMulZeroClassOfSemiring capture_1.K (@DivisionSemiring.toSemiring capture_1.K (@Semifield.toDivisionSemiring capture_1.K
     (@Field.toSemifield capture_1.K capture_1.field))))) (@AddMonoidWithOne.toOne capture_1.K (@AddGroupWithOne.toAddMonoidWithOne capture_1.K (@Ring.toAddGroupWithOne capture_1.K (@DivisionRing.toRing capture_1.K
     (@Field.toDivisionRing capture_1.K capture_1.field))))))))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := GermKit.U.standard Type
      let q5 := z.toParams
      let q6 := q5.L
      let q9 := fixed StationField
      let q10 := q5.k
      let q16 := DecEqObj q6
      let q17 := @HSMul.hSMul (Hy ℤ) (NSA.Obj.El (zMat q6)) (NSA.Obj.El (zMat q6)) _ (hnatCast t.w) 1
      let q18 := Params.squareInt q5 q17
      have q19 := @HMatrix.instSMulHyEl._proof_1 q6 q6 ℤ ℤ instSMulOfMul (hnatCast t.w) 1
      have q25 := @HMatrix.instOneElOfZero._proof_1 q6 ℤ qi1 instMulZeroClassOfSemiring.toZero Int.instRing.toAddGroupWithOne.toOne
      let q34 := NF.nn q10 t.w
      have q56 := fun (q1 : ShelfModel.Stage) => have q54 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q6 q2) => have q52 := (fun (q7 : ShelfModel.Sample → StationField) (q8 : Rep q1 q10 q7) => have q50 := (fun
        (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q1 t.w q11) => have q48 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → DecidableEq (q2 (q13.run i))) (q15 : Rep q13.stage (I := q16) (α := fun (i : ShelfModel.Sample) =>
        DecidableEq (q2 (q13.run i))) idxDec q14) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t.w _ (fun i => q11 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q12 q13) :);
        have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt t.w) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => q2 (q13.run i)) (@Transfer.Prog.models_empty q13.stage)
        (@Rep.reidx q1 q4 _ _ q2 q3 q13) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => q2 (q13.run i)) q22 (@Rep.reidx q1 q4 _ _ q2 q3 q13) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
        (fixed ℤ) _ (hnatCast t.w) _ (fun i => Nat.cast (q11 (q13.run i))) q23 q21 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) q16 _ idxDec _ q14 q22 q15 :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ℤ) (HMatrix q6 q6 ℤ) _ 1 _ (fun i => 1) q24 (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q26) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5.L _ (fun i => q2 (q13.run i))
        (@Transfer.Prog.models_empty q13.stage) (@Rep.reidx q1 q4 _ _ q2 q3 q13) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ℤ) (zMat q6) _ q17 _ (fun (i : ShelfModel.Sample) => @HSMul.hSMul ℤ (Matrix (q2
        (q13.run i)) (q2 (q13.run i)) ℤ) (Matrix (q2 (q13.run i)) (q2 (q13.run i)) ℤ) _ (Nat.cast (q11 (q13.run i))) 1) q28 (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q27) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _
        (Params.squareInt._proof_1 q5 q17) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => StationField) q9 _ q5.k _ (fun i => q7 (q13.run i)) q28 (@Rep.reidx q1 q9 _ _ q7 q8 q13) :);
        have q32 := (@Transfer.Prog.models_push q13.stage ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℤ) (Params.intSquare q5) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) q9
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q6) q10) q18 (fun i => ⟨⟨PUnit.unit, q2 (q13.run i)⟩, q7 (q13.run i)⟩) (fun (i : ShelfModel.Sample) => @HSMul.hSMul ℤ (Matrix (q2 (q13.run i)) (q2 (q13.run i)) ℤ)
        (Matrix (q2 (q13.run i)) (q2 (q13.run i)) ℤ) _ (Nat.cast (q11 (q13.run i))) 1) q31 q30 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.fromInt._proof_1 q5 q18) _ q32 :); have q35 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q9 _ q10 _ (fun i => q7 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (@Rep.reidx q1 q9 _ _ q7 q8 q13) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => q2 (q13.run i)) q35
        (@Rep.reidx q1 q4 _ _ q2 q3 q13) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => q2 (q13.run i)) q36 (Rep.reidx q3 q13) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.nn._proof_1 q10 t.w) _
        (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q35 (Rep.reidx q12 q13)) :); have q39 := (@Transfer.Prog.models_push q13.stage ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => ρ.1.1.2.K) (NF.K q10)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q9 Transfer.Prog.empty q10) q6) q6) q34 (fun i => ⟨⟨⟨PUnit.unit, q7 (q13.run i)⟩, q2 (q13.run i)⟩, q2 (q13.run i)⟩) (fun i => Nat.cast (q11 (q13.run i))) q37 q38 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _
        (NF.instOneElMat._proof_1 q10 q6) _ (@Transfer.Prog.models_push _ _ _ q9 _ q10 _ _ q22 (@Rep.reidx q1 q9 _ _ q7 q8 q13)) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K)
        (NF.mat q10 q6 q6) _ 1 _ (fun (i : ShelfModel.Sample) => @OfNat.ofNat (Matrix (q2 (q13.run i)) (q2 (q13.run i)) (q7 (q13.run i)).K) 1 (@One.toOfNat1 (Matrix (q2 (q13.run i)) (q2 (q13.run i)) (q7 (q13.run i)).K) (@Matrix.one (q2
        (q13.run i)) ((q7 (q13.run i)).K) (fun a b => Classical.propDecidable (a = b)) _ _))) q39 q40 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instSMulElKMat._proof_1 q10 q6 q6 q34 1) _ q41 :); have q43 := (Transfer.tr_eq _ _
        (Params.front q5 q17) (Params.natMat q5 t.w) _ _ q33 q42 :); have q46 := (fun (q44 : ShelfModel.Sample) => q0 (q2 (q13.run q44)) (q7 (q13.run q44)) (q11 (q13.run q44)) (q14 q44) :); (Transfer.doneBase q13.stage _
        (Transfer.finish _ _ q43 q46) :) :); (Transfer.discharge _ _ q16 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ q6 _ q2 (@Transfer.Prog.models_empty q1) q3)) q48 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q52 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q54 :)
      exact Transfer.doneClose _ _ q56); intro capture capture capture capture)
  ext
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> simp

variable [Pages z] {s : Slot} {m : Mode} (hs : z.Live s) (hm : z.Valid m)
include hs hm

lemma W_lane (A) :
    (t.lane s m t.W).comp (t.lane s m A) = (t.lane s m A).comp (t.lane s m t.W) := by
  rw [← t.lane_mul hs hm, ← t.lane_mul hs hm]
  congr 1
  unfold W
  (suffices q0 : ∀ (capture : Type), ∀ (x12 : Fintype capture), ∀ (x13 : ℕ), ∀ (x14 : DecidableEq capture), ∀ (x15 : Matrix capture capture ℤ), @Eq (Matrix capture capture ℤ) (@HMul.hMul (Matrix capture capture ℤ) (Matrix capture capture ℤ)
     (Matrix capture capture ℤ) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid capture capture capture ℤ _ instDistribOfSemiring.toMul Int.instSemiring.toAddCommMonoid) (@HSMul.hSMul ℤ (Matrix capture capture ℤ) (Matrix capture capture ℤ)
     (@instHSMul ℤ (Matrix capture capture ℤ) Matrix.smul) (Nat.cast x13) 1) x15) (@HMul.hMul (Matrix capture capture ℤ) (Matrix capture capture ℤ) (Matrix capture capture ℤ)
     (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid capture capture capture ℤ _ instDistribOfSemiring.toMul Int.instSemiring.toAddCommMonoid) x15 (@HSMul.hSMul ℤ (Matrix capture capture ℤ) (Matrix capture capture ℤ) (@instHSMul ℤ
     (Matrix capture capture ℤ) Matrix.smul) (Nat.cast x13) 1)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _
      let q4 := z.L
      let q8 := FintObj q4
      let q20 := @HSMul.hSMul (Hy ℤ) (NSA.Obj.El (zMat q4)) (NSA.Obj.El (zMat q4)) _ (hnatCast t.w) 1
      have q21 := @HMatrix.mul._proof_1 q4 q4 q4 ℤ Int.instSemiring qi1 q20 A
      have q26 := @HMatrix.instSMulHyEl._proof_1 q4 q4 ℤ ℤ instSMulOfMul (hnatCast t.w) 1
      have q30 := @HMatrix.instOneElOfZero._proof_1 q4 ℤ qi1 instMulZeroClassOfSemiring.toZero Int.instRing.toAddGroupWithOne.toOne
      let q32 := HMatrix q4 q4 ℤ
      have q36 := @HMatrix.mul._proof_1 q4 q4 q4 ℤ Int.instSemiring qi1 A q20
      have q52 := fun (q1 : ShelfModel.Stage) => have q50 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q48 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Fintype (q2 (q5.run i))) (q7 : Rep q5.stage (I := q8)
        (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q5.run i))) idxFin q6) => have q46 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q5.stage t.w q9) => have q44 := (fun (q11 : Reidx q5.stage)
        (q12 : (i : ShelfModel.Sample) → DecidableEq (q2 (q5.run (q11.run i)))) (q13 : Rep q11.stage (I := DecEqObj q4) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q5.run (q11.run i)))) idxDec q12) =>
        have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q5.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q5) q11) :);
        have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q5.run (q11.run i))) q14 (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q5) q11) :); have q16 := (Transfer.Prog.rep_readType _
        (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q15 :); have q43 := (fun (q17 : Reidx q11.stage) (q18 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run (q11.run (q17.run i)))) (q2 (q5.run (q11.run (q17.run i)))) ℤ) (q19 : Rep q17.stage A q18) =>
        have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q5.run (q11.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx q1 _ _ _ q2 q3 q5) q11) q17) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q5.run (q11.run (q17.run i)))) q22 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx q1 _ _ _ q2 q3 q5) q11) q17) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q5.run (q11.run (q17.run i)))) q23 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx q1 _ _ _ q2 q3 q5) q11) q17) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) q8 _ idxFin _ (fun i => q6 (q11.run (q17.run i))) q24 (Rep.reidx (Rep.reidx q7 q11) q17) :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t.w _ (fun i => q9 (q11.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q10 q11) q17) :);
        have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt t.w) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast t.w) _ (fun i => Nat.cast (q9 (q11.run
        (q17.run i)))) q23 q28 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ q30 _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q22 (@Rep.reidx _ _ _ _ q12 q13 q17)) :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ℤ) q32 _ 1 _ (fun i => 1) q29 q31 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q32 _ q20 _ (fun (i : ShelfModel.Sample) => @HSMul.hSMul ℤ (Matrix (q2 (q5.run (q11.run
        (q17.run i)))) (q2 (q5.run (q11.run (q17.run i)))) ℤ) (Matrix (q2 (q5.run (q11.run (q17.run i)))) (q2 (q5.run (q11.run (q17.run i)))) ℤ) _ (Nat.cast (q9 (q11.run (q17.run i)))) 1) q25 (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q33) :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q32 _ A _ q18 q34 q19 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ q36 _ (@Transfer.Prog.models_push _ _ _ q32 _ q20 _ _
        (@Transfer.Prog.models_push _ _ _ q32 _ A _ q18 q25 q19) (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q33)) :); have q38 := (Transfer.tr_eq _ _ (q20 * A) (A * q20) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q35) q37 :); have q41 := (fun
        (q39 : ShelfModel.Sample) => q0 (q2 (q5.run (q11.run (q17.run q39)))) (q6 (q11.run (q17.run q39))) (q9 (q11.run (q17.run q39))) (q12 (q17.run q39)) (q18 q39) :); (Transfer.doneBase q17.stage _ (Transfer.finish _ _ q38 q41) :) :);
        (Transfer.discharge _ _ (zMat q4) _ _ q16 q43 :) :); (Transfer.discharge _ _ (DecEqObj q4) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 _ _ _ q2 q3 q5))) q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage Type ℕ) q46 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3)) q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q50 :)
      exact Transfer.doneClose _ _ q52); clear A; intro capture capture capture capture A)
  rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

lemma W_bij : (t.lane s m t.W).Bijective := by
  rw [lane,t.front_W]
  exact z.natY_bij_of_digit hs t.has hm t.positive (by (set_option backward.isDefEq.respectTransparency false in
                                                        rename_i qi1 _
                                                        let q2 := z.toSettings
                                                        let q3 := Scale.v q2.G
                                                        have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                        let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                        let q7 := Tropic.Step.one q6
                                                        let q8 := hintCast (hnatCast (Plates.hdigit t.p t.w)) * HPrime.log t.p / hnatCast q2.n
                                                        let q10 := q2.bar
                                                        have q11 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q10 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                        have q12 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q10 q7 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q11)
                                                        let q14 := Tropic.Step.cost q6 q3
                                                        let q15 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q14) fun h => q7) (Tropic.fork q6 2 (fun h => q3) fun h => q8) }
                                                        have q16 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q15 1 q7 7 rfl rfl)
                                                        let q17 := Scale.v q2.sharp
                                                        have q18 := Tropic.Mag.ofUnit _ _ q17 _ (Tropic.Mag.negUnit _ _ _ q16)
                                                        let q20 := Tropic.Step.two q6
                                                        have q21 := Tropic.Mag.ofUnit _ _ q20 _ (Tropic.Mag.negUnit _ _ _ q16)
                                                        have q22 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                        have q23 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.h) q3 q7) (@Iff.refl _) (And.right (And.right q22))
                                                        have q24 := Tropic.Step.cmp_link _ q20 _ _ (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q23)
                                                        have q28 := Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q6 q15 2 q3 7 rfl rfl) _ _ (Tropic.spot_intro q6 q15 0 q14 7 rfl rfl) (Tropic.Step.cost_lb q6 q3)
                                                          (Tropic.Step.cmp_z _ _ _ _ q23) (Tropic.Mag.rootMark q6 q20)
                                                        have q30 := @Iff.mp _ (¬Tropic.Cmp q6 q20 q3 q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
                                                        have q31 := Tropic.checked q6 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus
                                                          (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 7 2))))))) 7 rfl rfl
                                                        have q33 := fun (q19 : Tropic.Cmp q6 q20 q14 q7) => have q25 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q14 7 rfl rfl) _ _
                                                          (Tropic.spot_intro q6 q15 1 q7 7 rfl rfl) q19 q24 (Tropic.Mag.rootMark q6 q20) :); have q26 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q14 7 rfl rfl) _
                                                          (Tropic.Mag.plus _ _ _ _ q21 _ q25) (@Tropic.checked q6 q15 _ 7 rfl rfl) :); have q27 := (Tropic.Mag.marked q6 q15 q20 q3 (Tropic.Pack.spot (Nat.pow 7 0))
                                                          (Tropic.spot_intro q6 q15 0 q14 7 rfl rfl) q26 :); have q29 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q16) _ (Tropic.Mag.plus _ _ _ _ q27 _ q28) :);
                                                          have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 1 q7 7 rfl rfl) _ _ (Tropic.spot_intro q6 q15 2 q3 7 rfl rfl) q30 q12 _ q29 q31 :);
                                                          (Tropic.Mag.finish _ _ q32 :)
                                                        have q34 := Tropic.Mag.weak q6 q15 q17 q20 q14 (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.spot_intro q6 q15 0 q14 7 rfl rfl) q3 (Tropic.Pack.spot (Nat.pow 7 2))
                                                          (Tropic.spot_intro q6 q15 2 q3 7 rfl rfl) (Tropic.Step.cost_ub _ _ q33) q24 (Tropic.Mag.twoMark q6 q17)
                                                        have q35 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q15 2 q3 7 rfl rfl) _ _ (Tropic.spot_intro q6 q15 1 q7 7 rfl rfl) (@And.right _ _ (@Settings.on_sharp q2))
                                                          (Tropic.Step.cmp_z _ _ _ _ q23) (Tropic.Mag.rootMark q6 q17)
                                                        have q36 := Tropic.Mag.plus _ _ _ _ q18 _ (Tropic.Mag.plus _ _ _ _ q34 _ q35)
                                                        have q37 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 _ 7 rfl rfl) _ q36 (@Tropic.checked q6 q15 _ 7 rfl rfl)
                                                        have q39 := @Iff.mp _ (¬Tropic.Cmp q6 q17 q7 q8) (@Iff.refl _) (@charge plain z qi1 t)
                                                        have q40 := Tropic.checked q6 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Pack.plus
                                                          (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                                                        have q42 := fun (q1 : ¬Much q3 (Params.fare z.toParams t.p (hnatCast (Plates.hdigit t.p t.w))) 1) => have q9 := (fun (q4 : ¬Tropic.Cmp q6 q3 q7 q8) => q1 (@Iff.mpr _ _
                                                          (@Iff.refl _) q4) :); have q13 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q9) q12 :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _
                                                          (Tropic.spot_intro q6 q15 1 q7 7 rfl rfl) _ _ (Tropic.spot_intro q6 q15 3 q8 7 rfl rfl) (Classical.byContradiction q9) q12 q37 :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                          (Tropic.spot_intro q6 q15 3 q8 7 rfl rfl) _ _ (Tropic.spot_intro q6 q15 1 q7 7 rfl rfl) q39 q13 _ q38 q40 :); (Tropic.Mag.finish _ _ q41 :)
                                                        exact Classical.byContradiction q42))

lemma FE :
    (t.lane s m t.F).comp (t.lane s m t.E) = t.lane s m t.W := by
  rw [← t.lane_mul hs hm, t.undo]

lemma F_bij : (t.lane s m t.F).Bijective :=
  Hom.Bijective.of_comp_outer (g := t.lane s m t.E)
    (by rw [t.FE hs hm]; exact t.W_bij hs hm)

lemma E_bij : (t.lane s m t.E).Bijective :=
  Hom.Bijective.of_comp_inner (f := t.lane s m t.F)
    (by rw [t.FE hs hm]; exact t.W_bij hs hm)

lemma NB :
    (t.lane s m t.N).comp (t.lane s m t.B) = t.lane s m t.W := by
  rw [← t.lane_mul hs hm, t.inverse]

lemma N_bij : (t.lane s m t.N).Bijective :=
  Hom.Bijective.of_comp_outer (g := t.lane s m t.B)
    (by rw [t.NB hs hm]; exact t.W_bij hs hm)

lemma B_bij : (t.lane s m t.B).Bijective :=
  Hom.Bijective.of_comp_inner (f := t.lane s m t.N)
    (by rw [t.NB hs hm]; exact t.W_bij hs hm)

lemma EU :
    (t.lane s m t.E).comp (t.lane s m t.U) = t.lane s m t.N := by
  rw [← t.lane_mul hs hm, t.factor]

lemma U_bij : (t.lane s m t.U).Bijective :=
  Hom.Bijective.of_comp_inner (f := t.lane s m t.E)
    (by rw [t.EU hs hm]; exact t.N_bij hs hm)

lemma BN :
    (t.lane s m t.B).comp (t.lane s m t.N) = t.lane s m t.W := by
  ext x
  apply (t.N_bij hs hm).1
  rw [← Hom.comp_apply, ← Hom.comp_apply (t.lane s m t.N) (t.lane s m t.W),
    ← Hom.comp_assoc, t.NB hs hm, t.W_lane hs hm]

variable (a : Stencil)

lemma U_zero {i j : a.I} (h : hval j < hval i) :
    (t.P a s m i).comp ((t.lane s m t.U).comp (t.P a s m j)) = 0 := by
  unfold P proj
  rw [← t.lane_mul hs hm, ← t.lane_mul hs hm, ← t.lane_zero hs hm]
  congr 1
  have tri := t.upper
  have mono : ∀ u v, u ≤ v → a.bucket u ≤ a.bucket v := fun _ _ e => a.bucket_mono e
  (suffices q0 : ∀ (capture : ℕ), ∀ {x17 : Fin capture}, ∀ {x18 : Fin capture}, (x17.val < x18.val) → ∀ (x20 : Type), ∀ (x21 : Matrix x20 x20 ℤ), ∀ (x22 : x20 → ℕ), (∀ (i j : x20), x21 i j ≠ 0 → x22 i ≤ x22 j) → ∀ (x24 : ℕ → ℕ), (∀ (u v : ℕ), u ≤ v → x24 u ≤ x24 v) → ∀ (x26 : Fintype x20), ∀ (x27 : DecidableEq x20), @Eq
     (Matrix x20 x20 ℤ) (@HMul.hMul (Matrix x20 x20 ℤ) (Matrix x20 x20 ℤ) (Matrix x20 x20 ℤ) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x20 x20 x20 ℤ _ instDistribOfSemiring.toMul Int.instSemiring.toAddCommMonoid) (Matrix.diagonal
     fun s => if ((fun k => decide (x24 k = x18.val)) ∘ x22) s = true then 1 else 0) (@HMul.hMul (Matrix x20 x20 ℤ) (Matrix x20 x20 ℤ) (Matrix x20 x20 ℤ)
     (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x20 x20 x20 ℤ _ instDistribOfSemiring.toMul Int.instSemiring.toAddCommMonoid) x21 (Matrix.diagonal fun s => if ((fun k => decide (x24 k = x17.val)) ∘ x22) s = true then 1 else 0))) 0 from
     (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _
      let q22 := z.L
      let q29 := zMat q22
      let q36 := Line q22
      let q80 := FintObj q22
      let q84 := DecEqObj q22
      let q85 := tile t a i
      let q86 := HMatrix q22 q22 ℤ
      let q87 := tile t a j
      let q88 := t.U * zMask q87
      have q89 := @HMatrix.mul._proof_1 q22 q22 q22 ℤ Int.instSemiring qi1 (zMask q85) q88
      have q94 := @select._proof_1 q22 t.index (Stencil.switch a i)
      let q107 := Swatch q22
      have q112 := @HMatrix.mul._proof_1 q22 q22 q22 ℤ Int.instSemiring qi1 t.U (zMask q87)
      have q115 := @select._proof_1 q22 t.index (Stencil.switch a j)
      have q126 := @HMatrix.instZeroEl._proof_1 q22 q22 ℤ instMulZeroClassOfSemiring.toZero
      have q151 := fun (q1 : ShelfModel.Stage) => have q149 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 a.n q2) => have q147 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i))) (q6 : Rep q4.stage j q5) =>
        have q145 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Fin (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage i q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a.n _ (fun i => q2 (q4.run
        (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin a.n) _ j _ (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :);
        have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 a.n j) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q5 (q7.run i)).val)
        (@Transfer.Prog.models_empty q7.stage) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin a.n) _ i _ q8 q10 q9 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 a.n i) _ q14 :);
        have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q8 i).val) q13 q15 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q16 :); have q144 := (fun (q18 : Reidx q7.stage)
        (q19 : ∀ (i : ShelfModel.Sample), (q5 (q7.run (q18.run i))).val < (q8 (q18.run i)).val) => have q142 := (fun (q20 : ShelfModel.Sample → Type) (q21 : Rep q18.stage q22 q20) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q22 _ q20 (@Transfer.Prog.models_empty q18.stage) q21 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ q20 q23 q21 :);
        have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q24 :); have q141 := (fun (q26 : Reidx q18.stage) (q27 : (i : ShelfModel.Sample) → Matrix (q20 (q26.run i)) (q20 (q26.run i)) ℤ)
        (q28 : Rep q26.stage t.U q27) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q26.run i)) (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx _ _ _ _ q20 q21 q26) :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q30 (@Transfer.tr_std q26.stage Type ℕ) :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :);
        have q140 := (fun (q33 : Reidx q26.stage) (q34 : (i : ShelfModel.Sample) → q20 (q26.run (q33.run i)) → ℕ) (q35 : Rep q33.stage t.index q34) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ z.L _ (fun i => q20 (q26.run (q33.run i))) (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q20 q21 q26) q33) :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.2 ρ.2 ℤ) q29 _ t.U _ (fun i => q27 (q33.run i)) q37 (Rep.reidx q28 q33) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℕ) q36 _ t.index _ q34 q38 q35 :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∀ (i j : ρ.1.1.2), ρ.1.2 i j ≠ 0 → ρ.2 i ≤ ρ.2 j) _ _ q39 :); have q139 := (fun (q41 : Reidx q33.stage) (q42 : ∀ (i : ShelfModel.Sample) (i_1 j : q20 (q26.run (q33.run (q41.run i)))), q27 (q33.run (q41.run i)) i_1 j ≠ 0 → q34
        (q41.run i) i_1 ≤ q34 (q41.run i) j) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q41.stage) (@Transfer.tr_std q41.stage Type ℕ) :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q43 (@Transfer.tr_std q41.stage Type ℕ) :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q44 :);
        have q97 := (Rep.reidx (@Rep.reidx _ _ _ a.n _ (@Rep.reidx _ _ _ a.n _ (@Rep.reidx _ _ _ a.n _ (Rep.reidx (Rep.reidx q3 q4) q7) q18) q26) q33) q41 :); have q100 := (Rep.reidx (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _
        (@Rep.reidx _ _ _ i q8 q9 q18) q26) q33) q41 :); have q116 := (Rep.reidx (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j _ (Rep.reidx q6 q7) q18) q26) q33) q41 :); have q137 := (fun (q46 : ShelfModel.Sample → ℕ → ℕ)
        (q47 : Rep q41.stage a.bucket q46) => have q70 := (fun (q48 : NSA.Obj.El (fixed ℕ)) (q49 : Reidx q41.stage) (q50 : ShelfModel.Sample → ℕ) (q51 : Rep q49.stage q48 q50) => have q68 := (fun (q52 : NSA.Obj.El (fixed ℕ))
        (q53 : Reidx q49.stage) (q54 : ShelfModel.Sample → ℕ) (q55 : Rep q53.stage q52 q54) => have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q48 _ (fun i => q50 (q53.run i)) (@Transfer.Prog.models_empty q53.stage)
        (Rep.reidx q51 q53) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q52 _ q54 q56 q55 :); have q58 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q57 :); have q59 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q53.stage) (@Transfer.tr_std q53.stage Type ℕ) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q59 (@Transfer.tr_std q53.stage Type ℕ) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) (fixed ℕ)) _ a.bucket _ (fun i => q46 (q49.run
        (q53.run i))) q60 (Rep.reidx (Rep.reidx q47 q49) q53) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ q48 _ (fun i => q50 (q53.run i)) q61 (Rep.reidx q51 q53) :);
        have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) (fixed ℕ) a.bucket q48) _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval a.bucket q48) _ (fun i => q46 (q49.run (q53.run i))
        (q50 (q53.run i))) (@Transfer.Prog.models_empty q53.stage) q63 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) (fixed ℕ) a.bucket q52) _ (@Transfer.Prog.models_push _ _ _ _ _ q52 _ q54 q61 q55) :);
        have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval a.bucket q52) _ (fun i => q46 (q49.run (q53.run i)) (q54 i)) q64 q65 :); have q67 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q66 :);
        (Transfer.tr_arrow _ _ _ _ q58 q67 :) :); (Transfer.tr_all _ _ (fun v => q48 ≤ v → ieval a.bucket q48 ≤ ieval a.bucket v) (fun i v => q50 i ≤ v → q46 (q49.run i) (q50 i) ≤ q46 (q49.run i) v)
        (@Transfer.tr_std q49.stage Type ℕ) q68 :) :); have q71 := (Transfer.tr_all _ _ (fun u => ∀ (v : NSA.Obj.El (fixed ℕ)), u ≤ v → ieval a.bucket u ≤ ieval a.bucket v) (fun i u => ∀ (v : ℕ), u ≤ v → q46 i u ≤ q46 i v)
        (@Transfer.tr_std q41.stage Type ℕ) q70 :); have q136 := (fun (q72 : Reidx q41.stage) (q73 : ∀ (i : ShelfModel.Sample) (u v : ℕ), u ≤ v → q46 (q72.run i) u ≤ q46 (q72.run i) v) => have q74 := (Rep.reidx (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q20 q21 q26) q33) q41) q72 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q26.run (q33.run (q41.run (q72.run i)))))
        (@Transfer.Prog.models_empty q72.stage) q74 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => Fintype ρ.2) _ _ q75 :); have q135 := (fun (q77 : Reidx q72.stage) (q78 : (i : ShelfModel.Sample) → Fintype (q20 (q26.run (q33.run
        (q41.run (q72.run (q77.run i))))))) (q79 : Rep q77.stage (I := q80) (α := fun (i : ShelfModel.Sample) => Fintype (q20 (q26.run (q33.run (q41.run (q72.run (q77.run i))))))) idxFin q78) => have q133 := (fun (q81 : Reidx q77.stage)
        (q82 : (i : ShelfModel.Sample) → DecidableEq (q20 (q26.run (q33.run (q41.run (q72.run (q77.run (q81.run i)))))))) (q83 : Rep q81.stage (I := q84) (α := fun (i : ShelfModel.Sample) => DecidableEq (q20 (q26.run (q33.run (q41.run
        (q72.run (q77.run (q81.run i)))))))) idxDec q82) => have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q26.run (q33.run (q41.run (q72.run (q77.run (q81.run i)))))))
        (@Transfer.Prog.models_empty q81.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q74 q77) q81) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q26.run (q33.run
        (q41.run (q72.run (q77.run (q81.run i))))))) q90 (Rep.reidx (@Rep.reidx _ _ _ _ _ q74 q77) q81) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q26.run (q33.run (q41.run
        (q72.run (q77.run (q81.run i))))))) q91 (Rep.reidx (@Rep.reidx _ _ _ _ _ q74 q77) q81) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) q80 _ idxFin _ (fun i => q78 (q81.run i)) q92
        (@Rep.reidx _ q80 _ _ q78 q79 q81) :); have q95 := (Rep.reidx (Rep.reidx (Rep.reidx q47 q72) q77) q81 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ℕ) (Line (fixed ℕ)) _ a.bucket _ (fun i => q46 (q72.run (q77.run
        (q81.run i)))) (@Transfer.Prog.models_empty q81.stage) q95 :); have q98 := (Rep.reidx (Rep.reidx (Rep.reidx q97 q72) q77) q81 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a.n _ (fun i => q2 (q4.run (q7.run
        (q18.run (q26.run (q33.run (q41.run (q72.run (q77.run (q81.run i)))))))))) q96 q98 :); have q101 := (Rep.reidx (Rep.reidx (Rep.reidx q100 q72) q77) q81 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2)
        (Stencil.I a) _ i _ (fun i => q8 (q18.run (q26.run (q33.run (q41.run (q72.run (q77.run (q81.run i)))))))) q99 q101 :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (Stencil.switch._proof_1 a i) _ q102 :);
        have q104 := (Transfer.Prog.models_push _ (fun ρ => ℕ → Bool) Button _ (Stencil.switch a i) _ (fun i k => decide (q46 (q72.run (q77.run (q81.run i))) k = (q8 (q18.run (q26.run (q33.run (q41.run (q72.run (q77.run
        (q81.run i)))))))).val)) q90 q103 :); have q105 := (Rep.reidx (@Rep.reidx _ q36 _ t.index _ (@Rep.reidx _ q36 _ t.index _ (@Rep.reidx _ q36 _ t.index q34 q35 q41) q72) q77) q81 :); have q106 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ℕ) q36 _ t.index _ (fun i => q34 (q41.run (q72.run (q77.run (q81.run i))))) q104 q105 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) q84 _ idxDec _ q82 q90 q83 :);
        have q109 := (@Transfer.Prog.models_push q81.stage ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ => ρ.1.2 → Bool) q107 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq ρ.2) q84
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q22) idxDec) q85 (fun i => ⟨⟨PUnit.unit, q20 (q26.run (q33.run (q41.run (q72.run (q77.run (q81.run i))))))⟩, q82 i⟩) (fun i => (fun k =>
        decide (q46 (q72.run (q77.run (q81.run i))) k = (q8 (q18.run (q26.run (q33.run (q41.run (q72.run (q77.run (q81.run i)))))))).val)) ∘ q34 (q41.run (q72.run (q77.run (q81.run i))))) q108
        (Transfer.Prog.rep_read _ _ _ _ _ q94 _ q106) :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (@zMask._proof_1 q22 qi1 q85) _ q109 :); have q111 := (@Transfer.Prog.models_push q81.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q86 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) q80
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty q22) q22) q22) idxFin) (zMask q85) (fun i => ⟨⟨⟨⟨PUnit.unit, q20 (q26.run (q33.run (q41.run (q72.run (q77.run (q81.run i))))))⟩, q20 (q26.run (q33.run (q41.run (q72.run (q77.run
        (q81.run i))))))⟩, q20 (q26.run (q33.run (q41.run (q72.run (q77.run (q81.run i))))))⟩, q78 (q81.run i)⟩) (fun i => Matrix.diagonal fun s => if ((fun k => decide (q46 (q72.run (q77.run (q81.run i))) k = (q8 (q18.run (q26.run (q33.run
        (q41.run (q72.run (q77.run (q81.run i)))))))).val)) ∘ q34 (q41.run (q72.run (q77.run (q81.run i))))) s = true then 1 else 0) q93 q110 :); have q113 := (Rep.reidx (@Rep.reidx _ q29 _ t.U _ (@Rep.reidx _ q29 _ t.U _
        (@Rep.reidx _ q29 _ t.U _ (Rep.reidx q28 q33) q41) q72) q77) q81 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q86 _ t.U _ (fun i => q27 (q33.run (q41.run (q72.run (q77.run
        (q81.run i)))))) q93 q113 :); have q117 := (Rep.reidx (Rep.reidx (Rep.reidx q116 q72) q77) q81 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (Stencil.I a) _ j _ (fun i => q5 (q7.run (q18.run (q26.run (q33.run
        (q41.run (q72.run (q77.run (q81.run i))))))))) q99 q117 :); have q119 := (Transfer.Prog.rep_read _ _ _ _ _ (Stencil.switch._proof_1 a j) _ q118 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ℕ → Bool) Button _
        (Stencil.switch a j) _ (fun i k => decide (q46 (q72.run (q77.run (q81.run i))) k = (q5 (q7.run (q18.run (q26.run (q33.run (q41.run (q72.run (q77.run (q81.run i))))))))).val)) q90 q119 :); have q121 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → ℕ) q36 _ t.index _ (fun i => q34 (q41.run (q72.run (q77.run (q81.run i))))) q120 q105 :); have q122 := (@Transfer.Prog.models_push q81.stage ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ =>
        ρ.1.2 → Bool) q107 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq ρ.2) q84 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q22) idxDec) q87 (fun i => ⟨⟨PUnit.unit, q20
        (q26.run (q33.run (q41.run (q72.run (q77.run (q81.run i))))))⟩, q82 i⟩) (fun i => (fun k => decide (q46 (q72.run (q77.run (q81.run i))) k = (q5 (q7.run (q18.run (q26.run (q33.run (q41.run (q72.run (q77.run
        (q81.run i))))))))).val)) ∘ q34 (q41.run (q72.run (q77.run (q81.run i))))) q108 (Transfer.Prog.rep_read _ _ _ _ _ q115 _ q121) :); have q123 := (Transfer.Prog.rep_read _ _ _ _ _ (@zMask._proof_1 q22 qi1 q87) _ q122 :);
        have q124 := (@Transfer.Prog.models_push q81.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q86 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q86 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) q80
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty q22) q22) q22) idxFin) t.U) (zMask q87) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q20 (q26.run (q33.run (q41.run (q72.run (q77.run (q81.run i))))))⟩, q20 (q26.run (q33.run (q41.run (q72.run (q77.run
        (q81.run i))))))⟩, q20 (q26.run (q33.run (q41.run (q72.run (q77.run (q81.run i))))))⟩, q78 (q81.run i)⟩, q27 (q33.run (q41.run (q72.run (q77.run (q81.run i)))))⟩) (fun i => Matrix.diagonal fun s => if ((fun k => decide (q46 (q72.run
        (q77.run (q81.run i))) k = (q5 (q7.run (q18.run (q26.run (q33.run (q41.run (q72.run (q77.run (q81.run i))))))))).val)) ∘ q34 (q41.run (q72.run (q77.run (q81.run i))))) s = true then 1 else 0) q114 q123 :);
        have q125 := (@Transfer.Prog.models_push q81.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q86 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q86 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) q80
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty q22) q22) q22) idxFin) (zMask q85)) q88 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q20 (q26.run (q33.run (q41.run (q72.run (q77.run (q81.run i))))))⟩, q20 (q26.run (q33.run (q41.run (q72.run (q77.run
        (q81.run i))))))⟩, q20 (q26.run (q33.run (q41.run (q72.run (q77.run (q81.run i))))))⟩, q78 (q81.run i)⟩, Matrix.diagonal fun s => if ((fun k => decide (q46 (q72.run (q77.run (q81.run i))) k = (q8 (q18.run (q26.run (q33.run (q41.run
        (q72.run (q77.run (q81.run i)))))))).val)) ∘ q34 (q41.run (q72.run (q77.run (q81.run i))))) s = true then 1 else 0⟩) (fun i => q27 (q33.run (q41.run (q72.run (q77.run (q81.run i))))) * Matrix.diagonal fun s => if ((fun k => decide
        (q46 (q72.run (q77.run (q81.run i))) k = (q5 (q7.run (q18.run (q26.run (q33.run (q41.run (q72.run (q77.run (q81.run i))))))))).val)) ∘ q34 (q41.run (q72.run (q77.run (q81.run i))))) s = true then 1 else 0) q111
        (Transfer.Prog.rep_read _ _ _ _ _ q112 _ q124) :); have q127 := (Transfer.tr_eq _ _ (zMask q85 * q88) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q89 _ q125) (Transfer.Prog.rep_read _ _ _ _ _ q126 _ q91) :); have q131 := (fun
        (q128 : ShelfModel.Sample) => have q129 := (q19 (q26.run (q33.run (q41.run (q72.run (q77.run (q81.run q128)))))) :); (q0 _ q129 _ _ _ (q42 (q72.run (q77.run (q81.run q128)))) _ (q73 (q77.run (q81.run q128))) (q78 (q81.run q128))
        (q82 q128) :) :); (Transfer.doneBase q81.stage _ (Transfer.finish _ _ q127 q131) :) :); (Transfer.discharge _ _ q84 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q22 _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ _ q74 q77))) q133 :) :); (Transfer.discharge _ _ q80 _ _ q76 q135 :) :); (Transfer.dischargeProof _ _ _ mono _ q71 q136 :) :); (Transfer.dischargeFixed _ _ (Line
        (fixed ℕ)) _ _ q45 q137 :) :); (Transfer.dischargeProof _ _ _ tri _ q40 q139 :) :); (Transfer.discharge _ _ q36 _ _ q32 q140 :) :); (Transfer.discharge _ _ q29 _ _ q25 q141 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q18.stage (Type 1) Type) q142 :) :); (Transfer.dischargeProof _ _ _ h _ q17 q144 :) :); (Transfer.discharge _ _ (Stencil.I a) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ a.n q2 q3 q4))) q145 :) :); (Transfer.discharge _ _ (Stencil.I a) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q147 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q149 :)
      exact Transfer.doneClose _ _ q151); clear i j h tri mono; intro capture j i h capture capture capture tri capture mono capture capture)
  ext k l; simp; intro _ _; by_contra e
  have := mono _ _ (tri k l e); omega

lemma N_zero {i j : a.I} (h : hval i < hval j) :
    (t.P a s m i).comp ((t.lane s m t.N).comp (t.P a s m j)) = 0 := by
  unfold P proj
  rw [← t.lane_mul hs hm, ← t.lane_mul hs hm, ← t.lane_zero hs hm]
  congr 1
  have tri := t.lower
  have mono : ∀ u v, u ≤ v → a.bucket u ≤ a.bucket v := fun _ _ e => a.bucket_mono e
  (suffices q0 : ∀ (capture : ℕ), ∀ {x17 : Fin capture}, ∀ {x18 : Fin capture}, (x17.val < x18.val) → ∀ (x20 : Type), ∀ (x21 : Matrix x20 x20 ℤ), ∀ (x22 : x20 → ℕ), (∀ (i j : x20), x21 i j ≠ 0 → x22 j ≤ x22 i) → ∀ (x24 : ℕ → ℕ), (∀ (u v : ℕ), u ≤ v → x24 u ≤ x24 v) → ∀ (x26 : Fintype x20), ∀ (x27 : DecidableEq x20), @Eq
     (Matrix x20 x20 ℤ) (@HMul.hMul (Matrix x20 x20 ℤ) (Matrix x20 x20 ℤ) (Matrix x20 x20 ℤ) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x20 x20 x20 ℤ _ instDistribOfSemiring.toMul Int.instSemiring.toAddCommMonoid) (Matrix.diagonal
     fun s => if ((fun k => decide (x24 k = x17.val)) ∘ x22) s = true then 1 else 0) (@HMul.hMul (Matrix x20 x20 ℤ) (Matrix x20 x20 ℤ) (Matrix x20 x20 ℤ)
     (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x20 x20 x20 ℤ _ instDistribOfSemiring.toMul Int.instSemiring.toAddCommMonoid) x21 (Matrix.diagonal fun s => if ((fun k => decide (x24 k = x18.val)) ∘ x22) s = true then 1 else 0))) 0 from
     (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _
      let q22 := z.L
      let q29 := zMat q22
      let q36 := Line q22
      let q80 := FintObj q22
      let q84 := DecEqObj q22
      let q85 := tile t a i
      let q86 := HMatrix q22 q22 ℤ
      let q87 := tile t a j
      let q88 := t.N * zMask q87
      have q89 := @HMatrix.mul._proof_1 q22 q22 q22 ℤ Int.instSemiring qi1 (zMask q85) q88
      have q94 := @select._proof_1 q22 t.index (Stencil.switch a i)
      let q107 := Swatch q22
      have q112 := @HMatrix.mul._proof_1 q22 q22 q22 ℤ Int.instSemiring qi1 t.N (zMask q87)
      have q115 := @select._proof_1 q22 t.index (Stencil.switch a j)
      have q126 := @HMatrix.instZeroEl._proof_1 q22 q22 ℤ instMulZeroClassOfSemiring.toZero
      have q151 := fun (q1 : ShelfModel.Stage) => have q149 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 a.n q2) => have q147 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i))) (q6 : Rep q4.stage i q5) =>
        have q145 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Fin (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage j q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a.n _ (fun i => q2 (q4.run
        (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin a.n) _ i _ (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :);
        have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 a.n i) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q5 (q7.run i)).val)
        (@Transfer.Prog.models_empty q7.stage) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin a.n) _ j _ q8 q10 q9 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 a.n j) _ q14 :);
        have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q8 i).val) q13 q15 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q16 :); have q144 := (fun (q18 : Reidx q7.stage)
        (q19 : ∀ (i : ShelfModel.Sample), (q5 (q7.run (q18.run i))).val < (q8 (q18.run i)).val) => have q142 := (fun (q20 : ShelfModel.Sample → Type) (q21 : Rep q18.stage q22 q20) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q22 _ q20 (@Transfer.Prog.models_empty q18.stage) q21 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ q20 q23 q21 :);
        have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q24 :); have q141 := (fun (q26 : Reidx q18.stage) (q27 : (i : ShelfModel.Sample) → Matrix (q20 (q26.run i)) (q20 (q26.run i)) ℤ)
        (q28 : Rep q26.stage t.N q27) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q26.run i)) (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx _ _ _ _ q20 q21 q26) :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q30 (@Transfer.tr_std q26.stage Type ℕ) :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :);
        have q140 := (fun (q33 : Reidx q26.stage) (q34 : (i : ShelfModel.Sample) → q20 (q26.run (q33.run i)) → ℕ) (q35 : Rep q33.stage t.index q34) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ z.L _ (fun i => q20 (q26.run (q33.run i))) (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q20 q21 q26) q33) :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.2 ρ.2 ℤ) q29 _ t.N _ (fun i => q27 (q33.run i)) q37 (Rep.reidx q28 q33) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℕ) q36 _ t.index _ q34 q38 q35 :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∀ (i j : ρ.1.1.2), ρ.1.2 i j ≠ 0 → ρ.2 j ≤ ρ.2 i) _ _ q39 :); have q139 := (fun (q41 : Reidx q33.stage) (q42 : ∀ (i : ShelfModel.Sample) (i_1 j : q20 (q26.run (q33.run (q41.run i)))), q27 (q33.run (q41.run i)) i_1 j ≠ 0 → q34
        (q41.run i) j ≤ q34 (q41.run i) i_1) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q41.stage) (@Transfer.tr_std q41.stage Type ℕ) :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q43 (@Transfer.tr_std q41.stage Type ℕ) :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q44 :);
        have q97 := (Rep.reidx (@Rep.reidx _ _ _ a.n _ (@Rep.reidx _ _ _ a.n _ (@Rep.reidx _ _ _ a.n _ (Rep.reidx (Rep.reidx q3 q4) q7) q18) q26) q33) q41 :); have q100 := (Rep.reidx (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _
        (@Rep.reidx _ _ _ i _ (Rep.reidx q6 q7) q18) q26) q33) q41 :); have q116 := (Rep.reidx (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j q8 q9 q18) q26) q33) q41 :); have q137 := (fun (q46 : ShelfModel.Sample → ℕ → ℕ)
        (q47 : Rep q41.stage a.bucket q46) => have q70 := (fun (q48 : NSA.Obj.El (fixed ℕ)) (q49 : Reidx q41.stage) (q50 : ShelfModel.Sample → ℕ) (q51 : Rep q49.stage q48 q50) => have q68 := (fun (q52 : NSA.Obj.El (fixed ℕ))
        (q53 : Reidx q49.stage) (q54 : ShelfModel.Sample → ℕ) (q55 : Rep q53.stage q52 q54) => have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q48 _ (fun i => q50 (q53.run i)) (@Transfer.Prog.models_empty q53.stage)
        (Rep.reidx q51 q53) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q52 _ q54 q56 q55 :); have q58 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q57 :); have q59 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q53.stage) (@Transfer.tr_std q53.stage Type ℕ) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q59 (@Transfer.tr_std q53.stage Type ℕ) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) (fixed ℕ)) _ a.bucket _ (fun i => q46 (q49.run
        (q53.run i))) q60 (Rep.reidx (Rep.reidx q47 q49) q53) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ q48 _ (fun i => q50 (q53.run i)) q61 (Rep.reidx q51 q53) :);
        have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) (fixed ℕ) a.bucket q48) _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval a.bucket q48) _ (fun i => q46 (q49.run (q53.run i))
        (q50 (q53.run i))) (@Transfer.Prog.models_empty q53.stage) q63 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) (fixed ℕ) a.bucket q52) _ (@Transfer.Prog.models_push _ _ _ _ _ q52 _ q54 q61 q55) :);
        have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval a.bucket q52) _ (fun i => q46 (q49.run (q53.run i)) (q54 i)) q64 q65 :); have q67 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q66 :);
        (Transfer.tr_arrow _ _ _ _ q58 q67 :) :); (Transfer.tr_all _ _ (fun v => q48 ≤ v → ieval a.bucket q48 ≤ ieval a.bucket v) (fun i v => q50 i ≤ v → q46 (q49.run i) (q50 i) ≤ q46 (q49.run i) v)
        (@Transfer.tr_std q49.stage Type ℕ) q68 :) :); have q71 := (Transfer.tr_all _ _ (fun u => ∀ (v : NSA.Obj.El (fixed ℕ)), u ≤ v → ieval a.bucket u ≤ ieval a.bucket v) (fun i u => ∀ (v : ℕ), u ≤ v → q46 i u ≤ q46 i v)
        (@Transfer.tr_std q41.stage Type ℕ) q70 :); have q136 := (fun (q72 : Reidx q41.stage) (q73 : ∀ (i : ShelfModel.Sample) (u v : ℕ), u ≤ v → q46 (q72.run i) u ≤ q46 (q72.run i) v) => have q74 := (Rep.reidx (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q20 q21 q26) q33) q41) q72 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q26.run (q33.run (q41.run (q72.run i)))))
        (@Transfer.Prog.models_empty q72.stage) q74 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => Fintype ρ.2) _ _ q75 :); have q135 := (fun (q77 : Reidx q72.stage) (q78 : (i : ShelfModel.Sample) → Fintype (q20 (q26.run (q33.run
        (q41.run (q72.run (q77.run i))))))) (q79 : Rep q77.stage (I := q80) (α := fun (i : ShelfModel.Sample) => Fintype (q20 (q26.run (q33.run (q41.run (q72.run (q77.run i))))))) idxFin q78) => have q133 := (fun (q81 : Reidx q77.stage)
        (q82 : (i : ShelfModel.Sample) → DecidableEq (q20 (q26.run (q33.run (q41.run (q72.run (q77.run (q81.run i)))))))) (q83 : Rep q81.stage (I := q84) (α := fun (i : ShelfModel.Sample) => DecidableEq (q20 (q26.run (q33.run (q41.run
        (q72.run (q77.run (q81.run i)))))))) idxDec q82) => have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q26.run (q33.run (q41.run (q72.run (q77.run (q81.run i)))))))
        (@Transfer.Prog.models_empty q81.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q74 q77) q81) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q26.run (q33.run
        (q41.run (q72.run (q77.run (q81.run i))))))) q90 (Rep.reidx (@Rep.reidx _ _ _ _ _ q74 q77) q81) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q26.run (q33.run (q41.run
        (q72.run (q77.run (q81.run i))))))) q91 (Rep.reidx (@Rep.reidx _ _ _ _ _ q74 q77) q81) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) q80 _ idxFin _ (fun i => q78 (q81.run i)) q92
        (@Rep.reidx _ q80 _ _ q78 q79 q81) :); have q95 := (Rep.reidx (Rep.reidx (Rep.reidx q47 q72) q77) q81 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ℕ) (Line (fixed ℕ)) _ a.bucket _ (fun i => q46 (q72.run (q77.run
        (q81.run i)))) (@Transfer.Prog.models_empty q81.stage) q95 :); have q98 := (Rep.reidx (Rep.reidx (Rep.reidx q97 q72) q77) q81 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a.n _ (fun i => q2 (q4.run (q7.run
        (q18.run (q26.run (q33.run (q41.run (q72.run (q77.run (q81.run i)))))))))) q96 q98 :); have q101 := (Rep.reidx (Rep.reidx (Rep.reidx q100 q72) q77) q81 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2)
        (Stencil.I a) _ i _ (fun i => q5 (q7.run (q18.run (q26.run (q33.run (q41.run (q72.run (q77.run (q81.run i))))))))) q99 q101 :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (Stencil.switch._proof_1 a i) _ q102 :);
        have q104 := (Transfer.Prog.models_push _ (fun ρ => ℕ → Bool) Button _ (Stencil.switch a i) _ (fun i k => decide (q46 (q72.run (q77.run (q81.run i))) k = (q5 (q7.run (q18.run (q26.run (q33.run (q41.run (q72.run (q77.run
        (q81.run i))))))))).val)) q90 q103 :); have q105 := (Rep.reidx (@Rep.reidx _ q36 _ t.index _ (@Rep.reidx _ q36 _ t.index _ (@Rep.reidx _ q36 _ t.index q34 q35 q41) q72) q77) q81 :); have q106 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → ℕ) q36 _ t.index _ (fun i => q34 (q41.run (q72.run (q77.run (q81.run i))))) q104 q105 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) q84 _ idxDec _ q82 q90 q83 :);
        have q109 := (@Transfer.Prog.models_push q81.stage ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ => ρ.1.2 → Bool) q107 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq ρ.2) q84
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q22) idxDec) q85 (fun i => ⟨⟨PUnit.unit, q20 (q26.run (q33.run (q41.run (q72.run (q77.run (q81.run i))))))⟩, q82 i⟩) (fun i => (fun k =>
        decide (q46 (q72.run (q77.run (q81.run i))) k = (q5 (q7.run (q18.run (q26.run (q33.run (q41.run (q72.run (q77.run (q81.run i))))))))).val)) ∘ q34 (q41.run (q72.run (q77.run (q81.run i))))) q108
        (Transfer.Prog.rep_read _ _ _ _ _ q94 _ q106) :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (@zMask._proof_1 q22 qi1 q85) _ q109 :); have q111 := (@Transfer.Prog.models_push q81.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q86 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) q80
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty q22) q22) q22) idxFin) (zMask q85) (fun i => ⟨⟨⟨⟨PUnit.unit, q20 (q26.run (q33.run (q41.run (q72.run (q77.run (q81.run i))))))⟩, q20 (q26.run (q33.run (q41.run (q72.run (q77.run
        (q81.run i))))))⟩, q20 (q26.run (q33.run (q41.run (q72.run (q77.run (q81.run i))))))⟩, q78 (q81.run i)⟩) (fun i => Matrix.diagonal fun s => if ((fun k => decide (q46 (q72.run (q77.run (q81.run i))) k = (q5 (q7.run (q18.run (q26.run
        (q33.run (q41.run (q72.run (q77.run (q81.run i))))))))).val)) ∘ q34 (q41.run (q72.run (q77.run (q81.run i))))) s = true then 1 else 0) q93 q110 :); have q113 := (Rep.reidx (@Rep.reidx _ q29 _ t.N _ (@Rep.reidx _ q29 _ t.N _
        (@Rep.reidx _ q29 _ t.N _ (Rep.reidx q28 q33) q41) q72) q77) q81 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q86 _ t.N _ (fun i => q27 (q33.run (q41.run (q72.run (q77.run
        (q81.run i)))))) q93 q113 :); have q117 := (Rep.reidx (Rep.reidx (Rep.reidx q116 q72) q77) q81 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (Stencil.I a) _ j _ (fun i => q8 (q18.run (q26.run (q33.run (q41.run
        (q72.run (q77.run (q81.run i)))))))) q99 q117 :); have q119 := (Transfer.Prog.rep_read _ _ _ _ _ (Stencil.switch._proof_1 a j) _ q118 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ℕ → Bool) Button _ (Stencil.switch a j) _
        (fun i k => decide (q46 (q72.run (q77.run (q81.run i))) k = (q8 (q18.run (q26.run (q33.run (q41.run (q72.run (q77.run (q81.run i)))))))).val)) q90 q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ℕ) q36 _ t.index _ (fun i => q34 (q41.run (q72.run (q77.run (q81.run i))))) q120 q105 :); have q122 := (@Transfer.Prog.models_push q81.stage ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ => ρ.1.2 → Bool) q107
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq ρ.2) q84 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q22) idxDec) q87 (fun i => ⟨⟨PUnit.unit, q20 (q26.run (q33.run
        (q41.run (q72.run (q77.run (q81.run i))))))⟩, q82 i⟩) (fun i => (fun k => decide (q46 (q72.run (q77.run (q81.run i))) k = (q8 (q18.run (q26.run (q33.run (q41.run (q72.run (q77.run (q81.run i)))))))).val)) ∘ q34 (q41.run (q72.run
        (q77.run (q81.run i))))) q108 (Transfer.Prog.rep_read _ _ _ _ _ q115 _ q121) :); have q123 := (Transfer.Prog.rep_read _ _ _ _ _ (@zMask._proof_1 q22 qi1 q87) _ q122 :); have q124 := (@Transfer.Prog.models_push q81.stage
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q86 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q86 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) q80
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty q22) q22) q22) idxFin) t.N) (zMask q87) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q20 (q26.run (q33.run (q41.run (q72.run (q77.run (q81.run i))))))⟩, q20 (q26.run (q33.run (q41.run (q72.run (q77.run
        (q81.run i))))))⟩, q20 (q26.run (q33.run (q41.run (q72.run (q77.run (q81.run i))))))⟩, q78 (q81.run i)⟩, q27 (q33.run (q41.run (q72.run (q77.run (q81.run i)))))⟩) (fun i => Matrix.diagonal fun s => if ((fun k => decide (q46 (q72.run
        (q77.run (q81.run i))) k = (q8 (q18.run (q26.run (q33.run (q41.run (q72.run (q77.run (q81.run i)))))))).val)) ∘ q34 (q41.run (q72.run (q77.run (q81.run i))))) s = true then 1 else 0) q114 q123 :);
        have q125 := (@Transfer.Prog.models_push q81.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q86 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q86 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) q80
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty q22) q22) q22) idxFin) (zMask q85)) q88 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q20 (q26.run (q33.run (q41.run (q72.run (q77.run (q81.run i))))))⟩, q20 (q26.run (q33.run (q41.run (q72.run (q77.run
        (q81.run i))))))⟩, q20 (q26.run (q33.run (q41.run (q72.run (q77.run (q81.run i))))))⟩, q78 (q81.run i)⟩, Matrix.diagonal fun s => if ((fun k => decide (q46 (q72.run (q77.run (q81.run i))) k = (q5 (q7.run (q18.run (q26.run (q33.run
        (q41.run (q72.run (q77.run (q81.run i))))))))).val)) ∘ q34 (q41.run (q72.run (q77.run (q81.run i))))) s = true then 1 else 0⟩) (fun i => q27 (q33.run (q41.run (q72.run (q77.run (q81.run i))))) * Matrix.diagonal fun s => if
        ((fun k => decide (q46 (q72.run (q77.run (q81.run i))) k = (q8 (q18.run (q26.run (q33.run (q41.run (q72.run (q77.run (q81.run i)))))))).val)) ∘ q34 (q41.run (q72.run (q77.run (q81.run i))))) s = true then 1 else 0) q111
        (Transfer.Prog.rep_read _ _ _ _ _ q112 _ q124) :); have q127 := (Transfer.tr_eq _ _ (zMask q85 * q88) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q89 _ q125) (Transfer.Prog.rep_read _ _ _ _ _ q126 _ q91) :); have q131 := (fun
        (q128 : ShelfModel.Sample) => have q129 := (q19 (q26.run (q33.run (q41.run (q72.run (q77.run (q81.run q128)))))) :); (q0 _ q129 _ _ _ (q42 (q72.run (q77.run (q81.run q128)))) _ (q73 (q77.run (q81.run q128))) (q78 (q81.run q128))
        (q82 q128) :) :); (Transfer.doneBase q81.stage _ (Transfer.finish _ _ q127 q131) :) :); (Transfer.discharge _ _ q84 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q22 _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ _ q74 q77))) q133 :) :); (Transfer.discharge _ _ q80 _ _ q76 q135 :) :); (Transfer.dischargeProof _ _ _ mono _ q71 q136 :) :); (Transfer.dischargeFixed _ _ (Line
        (fixed ℕ)) _ _ q45 q137 :) :); (Transfer.dischargeProof _ _ _ tri _ q40 q139 :) :); (Transfer.discharge _ _ q36 _ _ q32 q140 :) :); (Transfer.discharge _ _ q29 _ _ q25 q141 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q18.stage (Type 1) Type) q142 :) :); (Transfer.dischargeProof _ _ _ h _ q17 q144 :) :); (Transfer.discharge _ _ (Stencil.I a) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ a.n q2 q3 q4))) q145 :) :); (Transfer.discharge _ _ (Stencil.I a) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q147 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q149 :)
      exact Transfer.doneClose _ _ q151); clear i j h tri mono; intro capture i j h capture capture capture tri capture mono capture capture)
  ext k l; simp; intro _ _; by_contra e
  have := mono _ _ (tri k l e); omega

variable [z.G.Small a.I]

lemma N_past (k : ℕˢ) :
    (t.lane s m t.N).image (past (t.P a s m) k) ≤ past (t.P a s m) k := by
  rw [Hom.image_le_iff]
  intro x hx
  rw [mem_past (by exact fun I => plot_fun fun J r x a => legal_auto (Y t s m) J) (by exact fun I => Plot.app (Plot.app (legal_P t a I) (legal_auto s I)) (legal_auto m I))] at hx ⊢
  intro i hi
  rw [← Hom.comp_apply, ← Obj.Sub.mem_bot]
  apply t.map_mem_of_P a hs hm
  intro j
  rw [Obj.Sub.mem_bot]
  rcases lt_or_ge (hval i) (hval j) with h | h
  · rw [← Hom.comp_apply, Hom.comp_assoc, t.N_zero hs hm a h]; simp
  · rw [hx j (h.trans_lt hi), Hom.apply_zero]

lemma W_past (k : ℕˢ) :
    (t.lane s m t.W).image (past (t.P a s m) k) ≤ past (t.P a s m) k := by
  rw [Hom.image_le_iff]
  intro x hx
  rw [mem_past (by exact fun I => plot_fun fun J r x a => legal_auto (Y t s m) J) (by exact fun I => Plot.app (Plot.app (legal_P t a I) (legal_auto s I)) (legal_auto m I))] at hx ⊢
  intro i hi
  rw [← Hom.comp_apply, ← t.W_lane hs hm, Hom.comp_apply, hx i hi, Hom.apply_zero]

lemma B_past (k : ℕˢ) (x : (t.Y s m).El ⊤) :
    (∀ i, hval i < k → t.P a s m i (t.lane s m t.B x) = 0) ↔
    ∀ i, hval i < k → t.P a s m i x = 0 := by
  rw [← mem_past (by exact fun I => plot_fun fun J r x a => legal_auto (Y t s m) J) (by exact fun I => Plot.app (Plot.app (legal_P t a I) (legal_auto s I)) (legal_auto m I)), ← mem_past
    (by exact fun I => plot_fun fun J r x a => legal_auto (Y t s m) J) (by exact fun I => Plot.app (Plot.app (legal_P t a I) (legal_auto s I)) (legal_auto m I)),
    ← mem_invariant (t.N_bij hs hm) (t.N_past hs hm a k),
    ← Hom.comp_apply, t.NB hs hm]
  exact mem_invariant (t.W_bij hs hm) (t.W_past hs hm a k)

lemma B_diag (i : a.I) {x : (t.Y s m).El ⊤}
    (h : ∀ j, hval j < hval i → t.P a s m j x = 0) :
    t.P a s m i (t.lane s m t.B x) = 0 ↔ t.P a s m i x = 0 := by
  have g := (t.B_past hs hm a (hval i) x).mpr h
  simpa only [show ∀ j : a.I, hval j < hval i + 1 ↔ hval j < hval i ∨ j = i by
      (suffices q0 : ∀ (capture : ℕ) (i j : Fin capture), j.val < i.val + 1 ↔ j.val < i.val ∨ j = i from (by
          set_option backward.isDefEq.respectTransparency false in
          have q35 := fun (q1 : ShelfModel.Stage) => have q33 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 a.n q2) => have q31 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i))) (q6 : Rep q4.stage i q5) =>
            have q24 := (fun (q7 : NSA.Obj.El (Stencil.I a)) (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Fin (q2 (q4.run (q8.run i)))) (q10 : Rep q8.stage q7 q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ a.n _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin a.n) _ q7 _ q9 q11 q10 :);
            have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 a.n q7) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q7) _ (fun i => (q9 i).val) (@Transfer.Prog.models_empty q8.stage) q13 :);
            have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 a.n i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ q11 (@Rep.reidx _ _ _ i q5 q6 q8)) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
            (hval i) _ (fun i => (q5 (q8.run i)).val) (@Transfer.Prog.models_empty q8.stage) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q16 (@Transfer.tr_std q8.stage ℕ 1) :);
            have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval i) 1) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i + 1) _ (fun i => (q5
            (q8.run i)).val + 1) q14 q18 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q5 (q8.run i)).val) q14 q15 :);
            have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q21 :); have q23 := (Transfer.tr_or _ _ _ _ q22 (Transfer.tr_eq _ _ _ _ _ _ q10 (Rep.reidx q6 q8)) :); (Transfer.tr_iff _ _ _ _ q20 q23 :) :);
            have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a.n _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ =>
            Fin ρ.2) _ _ q25 :); have q27 := (@Transfer.tr_all q4.stage (Stencil.I a) (fun i => Fin (q2 (q4.run i))) (fun j => hval j < hval i + 1 ↔ hval j < hval i ∨ j = i) (fun i j =>
            j.val < (q5 i).val + 1 ↔ j.val < (q5 i).val ∨ j = q5 i) q26 q24 :); have q29 := (fun (q28 : ShelfModel.Sample) => q0 (q2 (q4.run q28)) (q5 q28) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q27 q29) :) :);
            (Transfer.discharge _ _ (Stencil.I a) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q31 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q33 :)
          exact Transfer.doneClose _ _ q35); clear i h g; intro capture i); intro; omega,
    or_imp, forall_and, and_iff_right g, and_iff_right h, forall_eq] using t.B_past hs hm a (hval i+1) x
