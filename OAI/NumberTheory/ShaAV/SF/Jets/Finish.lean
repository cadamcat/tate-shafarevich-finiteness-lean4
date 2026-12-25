-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Jets.Protect
public import OAI.NumberTheory.ShaFiniteness.Jets.Finish

/-!
# Torsion endpoint, assembly

Combining the ordinary drags, which up to exceptional columns
are plain. Use the product of column projectors; the rank costs
simply add. The distinguished drag is a torsion test comparison.
Cf. `ShaFiniteness.Jets.Finish`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.WorkshopV

open OAI.NumberTheory.RankCircuits EC NSA Pas Growth Classical

section

variable {A : Obj.{0}} [HIdx A] {K : Type} [Field K]

private lemma rank_add_le (X Y : Op A K Gate) :
    (X + Y).rank ≤ X.rank + Y.rank := by
  refine ((Op.rank_hasSt _).le (X.rank_hasSt.add Y.rank_hasSt)).mpr (.of_le ?_)
  (suffices q0 : ∀ {x7 : Type}, ∀ (capture : Fintype x7), ∀ (x9 : Matrix x7 x7 (MonoidAlgebra K Gate)), ∀ (x10 : Matrix x7 x7 (MonoidAlgebra K Gate)), @LE.le ℝ instDistribLatticeOfLinearOrder.toSemilatticeInf.toLE (@HDiv.hDiv ℝ ℝ ℝ _
     (@Nat.cast ℝ _ (@Matrix.rank x7 x7 K _ _ (@Matrix.map x7 x7 (MonoidAlgebra K Gate) K (@HAdd.hAdd (Matrix x7 x7 (MonoidAlgebra K Gate)) (Matrix x7 x7 (MonoidAlgebra K Gate)) (Matrix x7 x7 (MonoidAlgebra K Gate)) (@instHAdd (Matrix x7 x7
     (MonoidAlgebra K Gate)) (@Matrix.add x7 x7 (MonoidAlgebra K Gate) (@AddCommMagma.toAdd (MonoidAlgebra K Gate) (@AddCommSemigroup.toAddCommMagma (MonoidAlgebra K Gate) (@AddCommMonoid.toAddCommSemigroup
     (MonoidAlgebra K Gate) MonoidAlgebra.ring.toAddCommMonoid))))) x9 x10) (fun (a : MonoidAlgebra K Gate) => @DFunLike.coe (Gate →₀ K) Gate (fun x => K) _ a.coeff (@OfNat.ofNat Gate (nat_lit 1)
     (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne)))))) (Nat.cast (Nat.card x7))) (@HAdd.hAdd ℝ ℝ ℝ (@instHAdd ℝ Real.instField.toDivisionRing.toAdd) (@HDiv.hDiv ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Matrix.rank x7 x7 K _ _
     (@Matrix.map x7 x7 (MonoidAlgebra K Gate) K x9 (fun (a : MonoidAlgebra K Gate) => @DFunLike.coe (Gate →₀ K) Gate (fun x => K) _ a.coeff (@OfNat.ofNat Gate (nat_lit 1)
     (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne)))))) (Nat.cast (Nat.card x7))) (@HDiv.hDiv ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Matrix.rank x7 x7 K _ _ (@Matrix.map x7 x7 (MonoidAlgebra K Gate) K x10 (fun
     (a : MonoidAlgebra K Gate) => @DFunLike.coe (Gate →₀ K) Gate (fun x => K) _ a.coeff (@OfNat.ofNat Gate (nat_lit 1) (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne)))))) (Nat.cast (Nat.card x7)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      let q13 := opObj A K Gate
      let q20 : (Hy ℝ) := hnatCast (Op.rawRank (X + Y))
      let q21 : (Hy ℝ) := hnatCast (hcard A)
      have q22 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q20 q21
      have q23 := @hnatCast._proof_1 ℝ Real.instNatCast (Op.rawRank (X + Y))
      have q24 := @Op.rawRank._proof_1 A K Gate qi2 Gate.instGroup qi1 (X + Y)
      have q25 := @HMatrix.instAddEl._proof_1 A A (MonoidAlgebra K Gate) MonoidAlgebra.ring.toAddCommSemigroup.toAddCommMagma.toAdd X Y
      let q33 := fixed ℝ
      let q40 := hnatCast (Op.rawRank X) / q21
      let q41 := hnatCast (Op.rawRank Y) / q21
      have q42 := @instAddHy._proof_1 ℝ Real.instField.toDivisionRing.toAdd q40 q41
      have q43 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hnatCast (Op.rawRank X)) q21
      have q44 := @hnatCast._proof_1 ℝ Real.instNatCast (Op.rawRank X)
      have q45 := @Op.rawRank._proof_1 A K Gate qi2 Gate.instGroup qi1 X
      have q51 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hnatCast (Op.rawRank Y)) q21
      have q52 := @hnatCast._proof_1 ℝ Real.instNatCast (Op.rawRank Y)
      have q53 := @Op.rawRank._proof_1 A K Gate qi2 Gate.instGroup qi1 Y
      have q71 := fun (q1 : ShelfModel.Stage) => have q69 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q67 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fintype (q2 (q4.run i))) (q6 : Rep q4.stage
        (I := FintObj A) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q4.run i))) idxFin q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run i))
        (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run i)) q7 (Rep.reidx q3 q4) :);
        have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K Gate)) _ _ q8 :); have q66 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Matrix (q2 (q4.run (q10.run i))) (q2 (q4.run
        (q10.run i))) (MonoidAlgebra K Gate)) (q12 : Rep q10.stage X q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage)
        (Rep.reidx (Rep.reidx q3 q4) q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run (q10.run i))) q14 (Rep.reidx (Rep.reidx q3 q4) q10) :);
        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K Gate)) _ _ q15 :); have q65 := (fun (q17 : Reidx q10.stage) (q18 : (i : ShelfModel.Sample) → Matrix (q2 (q4.run (q10.run (q17.run i)))) (q2
        (q4.run (q10.run (q17.run i)))) (MonoidAlgebra K Gate)) (q19 : Rep q17.stage Y q18) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run (q10.run (q17.run i))))
        (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q17) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run (q10.run (q17.run i)))) q26
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q17) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K Gate)) (HMatrix A A (MonoidAlgebra K Gate)) _ X _ (fun i => q11 (q17.run i)) q27
        (Rep.reidx q12 q17) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 (MonoidAlgebra K Gate)) (HMatrix A A (MonoidAlgebra K Gate)) _ Y _ q18 q28 q19 :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
        Fintype ρ.2) (FintObj A) _ idxFin _ (fun i => q5 (q10.run (q17.run i))) q26 (Rep.reidx (Rep.reidx q6 q10) q17) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K Gate)) q13 _ (X + Y) _
        (fun i => q11 (q17.run i) + q18 i) q30 (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q29) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Op.rawRank (X + Y)) _ (fun i => Matrix.rank (Matrix.map (q11
        (q17.run i) + q18 i) fun a => DFunLike.coe a.coeff 1)) (@Transfer.Prog.models_empty q17.stage) (Transfer.Prog.rep_read _ _ _ _ _ q24 _ q31) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ q20 _ (fun i => Nat.cast
        (Matrix.rank (Matrix.map (q11 (q17.run i) + q18 i) fun a => DFunLike.coe a.coeff 1))) (@Transfer.Prog.models_empty q17.stage) (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q32) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _
        (hcard._proof_1 A) _ q26 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard A) _ (fun i => Nat.card (q2 (q4.run (q10.run (q17.run i))))) (@Transfer.Prog.models_empty q17.stage) q35 :);
        have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard A)) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ q21 _ (fun i => Nat.cast (Nat.card (q2 (q4.run (q10.run
        (q17.run i)))))) q34 q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ (q20 / q21) _ (fun i => Nat.cast (Matrix.rank (Matrix.map (q11 (q17.run i) + q18 i) fun a => DFunLike.coe a.coeff 1)) / Nat.cast (Nat.card (q2
        (q4.run (q10.run (q17.run i)))))) (@Transfer.Prog.models_empty q17.stage) (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q38) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ q45 _ (@Transfer.Prog.models_push _ _ _ q13 _ X _ _ q30
        (Rep.reidx q12 q17)) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Op.rawRank X) _ (fun i => Matrix.rank (Matrix.map (q11 (q17.run i)) fun a => DFunLike.coe a.coeff 1))
        (@Transfer.Prog.models_empty q17.stage) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ (hnatCast (Op.rawRank X)) _ (fun i => Nat.cast (Matrix.rank (Matrix.map (q11 (q17.run i)) fun a => DFunLike.coe a.coeff 1)))
        (@Transfer.Prog.models_empty q17.stage) (Transfer.Prog.rep_read _ _ _ _ _ q44 _ q47) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ q21 _ (fun i => Nat.cast (Nat.card (q2 (q4.run (q10.run
        (q17.run i)))))) q48 q37 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ q40 _ (fun i => Nat.cast (Matrix.rank (Matrix.map (q11 (q17.run i)) fun a => DFunLike.coe a.coeff 1)) / Nat.cast (Nat.card (q2 (q4.run (q10.run
        (q17.run i)))))) (@Transfer.Prog.models_empty q17.stage) (Transfer.Prog.rep_read _ _ _ _ _ q43 _ q49) :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ q53 _ (@Transfer.Prog.models_push _ _ _ q13 _ Y _ q18 q30 q19) :);
        have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Op.rawRank Y) _ (fun i => Matrix.rank (Matrix.map (q18 i) fun a => DFunLike.coe a.coeff 1)) (@Transfer.Prog.models_empty q17.stage) q54 :);
        have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ (hnatCast (Op.rawRank Y)) _ (fun i => Nat.cast (Matrix.rank (Matrix.map (q18 i) fun a => DFunLike.coe a.coeff 1))) (@Transfer.Prog.models_empty q17.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q52 _ q55) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ q21 _ (fun i => Nat.cast (Nat.card (q2 (q4.run (q10.run (q17.run i)))))) q56 q37 :);
        have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ q41 _ (fun i => Nat.cast (Matrix.rank (Matrix.map (q18 i) fun a => DFunLike.coe a.coeff 1)) / Nat.cast (Nat.card (q2 (q4.run (q10.run (q17.run i)))))) q50
        (Transfer.Prog.rep_read _ _ _ _ _ q51 _ q57) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ (q40 + q41) _ (fun i => Nat.cast (Matrix.rank (Matrix.map (q11 (q17.run i)) fun a => DFunLike.coe a.coeff 1)) / Nat.cast
        (Nat.card (q2 (q4.run (q10.run (q17.run i))))) + Nat.cast (Matrix.rank (Matrix.map (q18 i) fun a => DFunLike.coe a.coeff 1)) / Nat.cast (Nat.card (q2 (q4.run (q10.run (q17.run i)))))) q39
        (Transfer.Prog.rep_read _ _ _ _ _ q42 _ q58) :); have q60 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q59 :); have q63 := (fun (q61 : ShelfModel.Sample) => @q0 (q2 (q4.run (q10.run (q17.run q61)))) (q5 (q10.run
        (q17.run q61))) (q11 (q17.run q61)) (q18 q61) :); (Transfer.doneBase q17.stage _ (Transfer.finish _ _ q60 q63) :) :); (Transfer.discharge _ _ q13 _ _ q16 q65 :) :); (Transfer.discharge _ _ q13 _ _ q9 q66 :) :);
        (Transfer.discharge _ _ (FintObj A) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ A _ q2 (@Transfer.Prog.models_empty q1) q3)) q67 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q69 :)
      exact Transfer.doneClose _ _ q71); rename_i qc1 _; clear A qc1 rank_add_le X Y; intro A capture X Y)
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← Nat.cast_add, Nat.cast_le]
  convert rank_add _ _ using 2
  ext; simp

private lemma rank_empty : (0 : Op A K Gate).rank ≤ 0 := by
  refine ((Op.rank_hasSt _).le HasSt.zero).mpr (.of_le ?_)
  (suffices q0 : ∀ {x5 : Type}, ∀ (capture : Fintype x5), @LE.le ℝ instDistribLatticeOfLinearOrder.toSemilatticeInf.toLE (@HDiv.hDiv ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Matrix.rank x5 x5 K _ _ (@Matrix.map x5 x5 (MonoidAlgebra K Gate) K (@OfNat.ofNat
     (Matrix x5 x5 (MonoidAlgebra K Gate)) (nat_lit 0) (@Zero.toOfNat0 (Matrix x5 x5 (MonoidAlgebra K Gate)) (@Matrix.zero x5 x5 (MonoidAlgebra K Gate) (@AddZero.toZero (MonoidAlgebra K Gate) (@AddZeroClass.toAddZero (MonoidAlgebra K Gate)
     (@AddMonoid.toAddZeroClass (MonoidAlgebra K Gate) MonoidAlgebra.ring.toAddMonoid)))))) (fun (a : MonoidAlgebra K Gate) => @DFunLike.coe (Gate →₀ K) Gate (fun x => K) _ a.coeff (@OfNat.ofNat Gate (nat_lit 1)
     (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne)))))) (Nat.cast (Nat.card x5))) (@OfNat.ofNat ℝ (nat_lit 0) (@Zero.toOfNat0 ℝ Real.instField.toDivisionRing.toAddZeroClass.toZero)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      let q7 := @Op.rawRank A K Gate _ _ _ 0
      have q8 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hnatCast q7) (hnatCast (hcard A))
      have q9 := @Op.rawRank._proof_1 A K Gate qi2 Gate.instGroup qi1 0
      have q10 := @HMatrix.instZeroEl._proof_1 A A (MonoidAlgebra K Gate) MonoidAlgebra.ring.toAddZeroClass.toZero
      have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q28 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fintype (q2 (q4.run i))) (q6 : Rep q4.stage
        (I := FintObj A) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q4.run i))) idxFin q5) => have q11 := (Transfer.Prog.rep_read _ _ _ _ _ q10 _ (@Transfer.Prog.models_push _ _ _ _ _ A _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty q4.stage) (@Rep.reidx q1 _ _ A q2 q3 q4)) (@Rep.reidx q1 _ _ A q2 q3 q4)) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2
        (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj A) _ idxFin _ q5 q12 q6 :); have q14 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K Gate)) (opObj A K Gate) _ 0 _ (fun i => 0) q13 q11 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun (i : ShelfModel.Sample) => @Matrix.rank (q2 (q4.run i)) (q2
        (q4.run i)) K _ _ (Matrix.map (OfNat.ofNat (nat_lit 0)) fun (a : MonoidAlgebra K Gate) => DFunLike.coe a.coeff (OfNat.ofNat (nat_lit 1)))) (@Transfer.Prog.models_empty q4.stage) (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q14) :);
        have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q7) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q7) _ (fun (i : ShelfModel.Sample) => @Nat.cast ℝ _
        (@Matrix.rank (q2 (q4.run i)) (q2 (q4.run i)) K _ _ (Matrix.map (OfNat.ofNat (nat_lit 0)) fun (a : MonoidAlgebra K Gate) => DFunLike.coe a.coeff (OfNat.ofNat (nat_lit 1))))) (@Transfer.Prog.models_empty q4.stage) q16 :);
        have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 A) _ q12 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard A) _ (fun i => Nat.card (q2 (q4.run i)))
        (@Transfer.Prog.models_empty q4.stage) q18 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard A)) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast
        (hcard A)) _ (fun i => Nat.cast (Nat.card (q2 (q4.run i)))) q17 q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q7 / hnatCast (hcard A)) _ (fun (i : ShelfModel.Sample) => @HDiv.hDiv ℝ ℝ ℝ _
        (@Nat.cast ℝ _ (@Matrix.rank (q2 (q4.run i)) (q2 (q4.run i)) K _ _ (Matrix.map (OfNat.ofNat (nat_lit 0)) fun (a : MonoidAlgebra K Gate) => DFunLike.coe a.coeff (OfNat.ofNat (nat_lit 1))))) (Nat.cast (Nat.card (q2 (q4.run i)))))
        (@Transfer.Prog.models_empty q4.stage) (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q21) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q22 (@Transfer.tr_std q4.stage ℝ 0) :);
        have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q23 :); have q26 := (fun (q25 : ShelfModel.Sample) => @q0 (q2 (q4.run q25)) (q5 q25) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q24 q26) :) :);
        (Transfer.discharge _ _ (FintObj A) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ A _ q2 (@Transfer.Prog.models_empty q1) q3)) q28 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q30 :)
      exact Transfer.doneClose _ _ q32); rename_i qc1 _; clear A qc1 rank_empty; intro A capture)
  simp
  rw [Matrix.map_zero _ (by rfl)]
  simp

private lemma rank_gap_mul {X Y : Op A K Gate} (hx : X.Pure) (hy : Y.Pure) :
    (1 - X * Y).rank ≤ (1 - X).rank + (1 - Y).rank := by
  rw [show 1 - X * Y = (1 - X) + X * (1 - Y) by simp [mul_sub]]
  exact (rank_add_le _ _).trans (add_le_add le_rfl (hx.rank_mul_le_right (Op.pure_one.sub hy)))

private lemma rank_gap {ι : Type} (L : List ι) {f : ι → Op A K Gate} (hp : ∀ i, (f i).Pure)
    {ε : ℝ} (h : ∀ i, (1 - f i).rank ≤ ε) :
    (1 - run L f).rank ≤ L.length * ε := by
  induction L with
  | nil => simpa using (rank_empty (A := A) (K := K))
  | cons i L ih =>
    rw [run_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_comm,add_mul,one_mul]
    exact (rank_gap_mul (hp i) (run_closed Op.pure_one Op.Pure.mul hp)).trans
      (add_le_add (h i) ih)

end

variable {u : ParamV} {M : Type} {D : ActDataV u} {s : ℝ}
    (W : WorkshopV D s) (F : Raw.Factory D.arena)
    (l : LayoutV u M) (S : SwitchV D.arena M)

private lemma ordinary (t : Fin u.cap → u.Γ) :
    ∃ R, Plain D.n W.pool R ∧ Low D.n (tinyV u)
      (run (List.finRange u.cap) (fun i => W.drag F l S (some i) (t i)) - R) := by
  let L := List.finRange u.cap
  let x i := W.drag F l S (some i) (t i)
  let y i := W.bare F i (t i)
  have hL : L.Nodup := List.nodup_finRange _
  have hy i := W.bare_plain F i (t i)
  have py : Plain D.n W.pool (run L y) :=
    run_closed Plain.one Plain.mul
      (fun i => ⟨(hy i).onPort.larger,(hy i).pure,(hy i).rat,(hy i).unit⟩)
  (suffices q0 : 0 < tinyV u / Nat.cast (ParamV.cap u) → ∃ R, Plain D.n (pool W) R ∧ Low D.n (tinyV u) ((run (List.finRange (ParamV.cap u)) fun i => drag W F l S (some i) (t i)) - R) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q2 : ℝ := Nat.cast (ParamV.cap u)
      have q3 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.base.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
      have q4 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
      have q5 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
        (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr _)))
      have q6 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q4 q5) (Param.r_eq u.base)
      have q7 := HeckeWeil.Money.stepTL _ _ _ q3 (HeckeWeil.Money.flipEq _ _ q6)
      have q8 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u.base)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
        (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ q4 (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat _ 99))
      have q9 := HeckeWeil.Money.Translate.r_le _ _ _ _ q8 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
      have q10 := HeckeWeil.Money.Translate.yes _ _ q9 (@And.left _ _ (@ParamV.P_bounds u))
      have q11 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q7) q10
      have q12 := HeckeWeil.Money.Translate.rpowN (ParamV.P u) Param.A
      have q13 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (HeckeWeil.Money.NormLemma.qp_nat 1999)
      have q14 := HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 1999
      have q15 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (ParamV.P u) (Nat.cast (OfNat.ofNat (nat_lit 2000)))) _ q12 (HeckeWeil.Money.NormLemma.tr _ _ _ q13 q14)
      have q16 := HeckeWeil.Money.Translate.r_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q15
      have q17 := HeckeWeil.Money.Translate.yes _ _ q16 (ParamV.cap_real u)
      have q18 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 2000 q11) (HeckeWeil.Money.flipEq _ _ q17)
      have q19 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q2) q18
      let q21 := q2⁻¹
      let q22 := (ParamV.P u ^ 40000)⁻¹
      have q27 := fun (q20 : q21 * q22 ≤ 0) (q23 : 0 < q22) => have q26 := (fun (q24 : 0 < q21) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulPP _ _ q24 q23) q20 :); (HeckeWeil.Money.refuteLt _ _ q26 :)
      have q28 := HeckeWeil.Money.Translate.rdiv 1 (ParamV.P u ^ (20 * Param.A) :)
      have q29 := HeckeWeil.Money.Translate.rpowN (ParamV.P u) (20 * Param.A)
      have q30 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 19) (HeckeWeil.Money.NormLemma.qp_nat 1999)
      have q31 := HeckeWeil.Money.NormLemma.qp_mul 19 0 1999 0 39999 0 rfl
      have q32 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 20 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 20 Param.A) (HeckeWeil.Money.NormLemma.tr _ _ _ q30 q31)
      have q33 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) q32
      have q34 := HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 39999
      have q35 := HeckeWeil.Money.NormLemma.tr _ _ _ q29 (HeckeWeil.Money.NormLemma.tr _ _ _ q33 q34)
      have q36 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q35)
      have q37 := HeckeWeil.Money.NormLemma.tr _ _ _ q36 (HeckeWeil.Money.NormLemma.ti1' q22)
      have q38 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q28 q37) (HeckeWeil.Money.NormLemma.rr q21)
      have q39 := HeckeWeil.Money.NormLemma.tr _ _ _ q38 (HeckeWeil.Money.NormLemma.ticomm q22 q21)
      have q40 := HeckeWeil.Money.NormLemma.tr _ (1 / ParamV.P u ^ (20 * Param.A) * q21 :) _ (HeckeWeil.Money.Translate.rdiv (tinyV u) q2) q39
      have q41 := HeckeWeil.Money.Translate.r_lt _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) q40
      have q43 := HeckeWeil.Money.DB.invSame (ParamV.P u ^ 40000 :)
      have q44 := HeckeWeil.Money.DB.Same.pos q43 (HeckeWeil.Money.DB.evenPos _ 40000 q11)
      have q46 := fun (q1 : ¬0 < tinyV u / q2) => have q42 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ q41 q1) :); (HeckeWeil.Money.badPair _ _ q19 (HeckeWeil.Money.protectCut _ q27 q42 q44) :)
      exact q0 (byContradiction q46)); intro hε)
  choose p hon hp hr hk eq using fun i => W.drag_protected F l S i (t i) hε
  have e : run L x * run L p = run L y * run L p := by
    rw [← run_mul hL, ← run_mul hL]
    · exact run_congr (fun i _ => eq i)
    · exact fun i j h => (hon i).commute (hp i) (hy j).onPort
        (W.orth_station (by simpa using h))
    · exact fun i j h => (hon i).commute (hp i) (W.drag_on ..)
        (W.orth_station (by simpa using h))
  have hx : (run L x).Rat D.n :=
    run_closed Op.rat_one Op.Rat.mul (fun _ => W.drag_rat ..)
  refine ⟨_,py,_,1 - run L p,1,hx.sub py.rat,
    Op.rat_one.sub (run_closed Op.rat_one Op.Rat.mul hr),Op.rat_one,
    Op.pure_one.sub (run_closed Op.pure_one Op.Pure.mul hp),?_,?_⟩
  · refine (rank_gap L hp hk).trans ?_
    unfold L
    rw [List.length_finRange,mul_div_cancel₀ _ (by (set_option backward.isDefEq.respectTransparency false in
                                                    have q2 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.base.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                    have q3 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                                                    have q4 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                                      (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr _)))
                                                    have q5 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q3 q4) (Param.r_eq u.base)
                                                    have q6 := HeckeWeil.Money.stepTL _ _ _ q2 (HeckeWeil.Money.flipEq _ _ q5)
                                                    have q7 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u.base)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN
                                                      (ParamV.X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ q3 (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat _ 99))
                                                    have q8 := HeckeWeil.Money.Translate.r_le _ _ _ _ q7 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                                                    have q9 := HeckeWeil.Money.Translate.yes _ _ q8 (@And.left _ _ (@ParamV.P_bounds u))
                                                    have q10 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q6) q9
                                                    have q11 := HeckeWeil.Money.NormLemma.rr (Nat.cast (ParamV.cap u))
                                                    have q12 := HeckeWeil.Money.Translate.rpowN (ParamV.P u) Param.A
                                                    have q13 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                                                    have q14 := HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 1999
                                                    have q15 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (ParamV.P u) (Nat.cast (OfNat.ofNat (nat_lit 2000)))) _ q12 (HeckeWeil.Money.NormLemma.tr _ _ _ q13 q14)
                                                    have q16 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.r_eq _ _ _ _ q11 q15) (ParamV.cap_real u)
                                                    have q17 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 2000 q10) (HeckeWeil.Money.flipEq _ _ q16)
                                                    have q19 := fun (q1 : @Not (@Ne ℝ (Nat.cast (ParamV.cap u)) 0)) => have q18 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.Translate.nnpos _ q1) :);
                                                      (HeckeWeil.Money.badPair _ _ q17 q18 :)
                                                    exact byContradiction q19))]
  · rw [mul_one,mul_sub,mul_one,sub_mul,e,sub_self,sub_zero]

lemma endpoint (σ : D.script.Br) (t : u.Index → u.Γ) :
    EndpointV W F.arch l S σ t
      (W.ride F l S σ (fun i => F.tor i (t i)) F.quiet) := by
  have hp i := F.site_t i (t i)
  refine ⟨W.eligible F l S hp _ _,W.onPool F l S hp _,?_⟩
  obtain ⟨R,r,h⟩ := ordinary W F l S (fun i => t (some i))
  obtain ⟨P,Q,p,q,e⟩ := W.drag_distinguished F l S (t none)
  refine ⟨P,Q*R,p,q.mul r,?_⟩
  rw [final_drag,wheelV,run_cons, ← mul_assoc _ Q, ← e, ← mul_sub,run,List.map_map]
  exact h.mul_left (W.drag_rat ..)

end OAI.NumberTheory.ShaFiniteness.Jets.WorkshopV
