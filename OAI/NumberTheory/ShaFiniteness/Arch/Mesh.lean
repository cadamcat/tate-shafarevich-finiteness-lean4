-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Arch.Holes
public import OAI.NumberTheory.ShaFiniteness.Op.Block

/-!
# Localization in paint

Off-mesh remainder has low rank after removing tiny entries.
Versions used on formal coefficient blocks allow row and column
masks and also scaling down.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits NSA NumberField

namespace OAI.NumberTheory.ShaFiniteness.Arch.Paint

variable {D : Script} {M N : Paint D} {w ε : ℝ}

/-- Off-mesh remainder criterion. -/
def Dust (M : Paint D) (w ε : ℝ) : Prop :=
  ∃ A : Paint D, Thin A ε ∧ Rate (M-A) (-w)

lemma Thin.mul_left (t : Thin M ε) (A : Paint D) : Thin (A*M) ε := by
  intro v
  refine le_trans ?_ (t v)
  rw [Pi.mul_apply]
  exact_mod_cast show rk _ ≤ rk _ from by (suffices q0 : ∀ (capture : Type), ∀ (x8 : Fintype capture), ∀ (x9 : Matrix capture capture ℂ), ∀ (x10 : Matrix capture capture ℂ), @LE.le ℕ _ (@Matrix.rank capture capture ℂ _ _ (@HMul.hMul
                                             (Matrix capture capture ℂ) (Matrix capture capture ℂ) (Matrix capture capture ℂ)
                                             (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid capture capture capture ℂ _ instDistribOfSemiring.toMul Complex.instSemiring.toAddCommMonoid) x9 x10)) (Matrix.rank x10) from (by
                                              set_option backward.isDefEq.respectTransparency false in
                                              let q13 := HMatrix D.S D.S ℂ
                                              have q20 := @HMatrix.mul._proof_1 D.S D.S D.S ℂ Complex.instSemiring D.idx (A v) (M v)
                                              have q44 := fun (q1 : ShelfModel.Stage) => have q42 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q40 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fintype (q2
                                                (q4.run i))) (q6 : Rep q4.stage (I := FintObj D.S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q4.run i))) idxFin q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q4.run i)) q7 (Rep.reidx q3 q4) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q8 :); have q39 := (fun
                                                (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Matrix (q2 (q4.run (q10.run i))) (q2 (q4.run (q10.run i))) ℂ) (q12 : Rep q10.stage (A v) q11) =>
                                                have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
                                                (Rep.reidx q3 q4) q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q4.run (q10.run i))) q14 (Rep.reidx
                                                (Rep.reidx q3 q4) q10) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q15 :); have q38 := (fun (q17 : Reidx q10.stage) (q18 : (i : ShelfModel.Sample) → Matrix
                                                (q2 (q4.run (q10.run (q17.run i)))) (q2 (q4.run (q10.run (q17.run i)))) ℂ) (q19 : Rep q17.stage (M v) q18) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q4.run (q10.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q17) :);
                                                have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q4.run (q10.run (q17.run i)))) q21 (Rep.reidx (Rep.reidx
                                                (Rep.reidx q3 q4) q10) q17) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q4.run (q10.run (q17.run i)))) q22 (Rep.reidx
                                                (Rep.reidx (Rep.reidx q3 q4) q10) q17) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj D.S) _ idxFin _ (fun i => q5 (q10.run (q17.run i))) q23 (Rep.reidx
                                                (Rep.reidx q6 q10) q17) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) q13 _ (A v) _ (fun i => q11 (q17.run i)) q24 (@Rep.reidx _ q13 _ _ q11 q12 q17) :);
                                                have q26 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) q13 _ (M v) _ q18 q25 q19 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2)
                                                (FintObj D.S) _ idxFin _ (fun i => q5 (q10.run (q17.run i))) q21 (Rep.reidx (Rep.reidx q6 q10) q17) :); have q28 := (@Transfer.Prog.models_push q17.stage
                                                ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) q13 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Fintype ρ.2) (FintObj D.S)
                                                (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) idxFin) (A v * M v) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q10.run (q17.run i)))⟩, q5 (q10.run
                                                (q17.run i))⟩) (fun i => q11 (q17.run i) * q18 i) q27 (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q26) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@rk._proof_1 D.S D.idx
                                                (A v * M v)) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (rk (A v * M v)) _ (fun i => Matrix.rank (q11 (q17.run i) * q18 i))
                                                (@Transfer.Prog.models_empty q17.stage) q29 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@rk._proof_1 D.S D.idx (M v)) _ (@Transfer.Prog.models_push _ _ _ q13 _ _ _ q18 q27 q19) :);
                                                have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (rk (M v)) _ (fun i => Matrix.rank (q18 i)) q30 q31 :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                ρ.1.2 ≤ ρ.2) _ _ q32 :); have q36 := (fun (q34 : ShelfModel.Sample) => q0 (q2 (q4.run (q10.run (q17.run q34)))) (q5 (q10.run (q17.run q34))) (q11 (q17.run q34)) (q18 q34) :);
                                                (Transfer.doneBase q17.stage _ (Transfer.finish _ _ q33 q36) :) :); (Transfer.discharge _ _ q13 _ _ q16 q38 :) :); (Transfer.discharge _ _ q13 _ _ q9 q39 :) :); (Transfer.discharge _ _
                                                (FintObj D.S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q40 :) :);
                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q42 :)
                                              exact Transfer.doneClose _ _ q44); intro capture capture capture capture); exact Matrix.rank_mul_le_right ..

lemma Thin.mul_right (t : Thin M ε) (A : Paint D) : Thin (M*A) ε := by
  intro v
  refine le_trans ?_ (t v)
  rw [Pi.mul_apply]
  exact_mod_cast show rk _ ≤ rk _ from by (suffices q0 : ∀ (capture : Type), ∀ (x8 : Fintype capture), ∀ (x9 : Matrix capture capture ℂ), ∀ (x10 : Matrix capture capture ℂ), @LE.le ℕ _ (@Matrix.rank capture capture ℂ _ _ (@HMul.hMul
                                             (Matrix capture capture ℂ) (Matrix capture capture ℂ) (Matrix capture capture ℂ)
                                             (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid capture capture capture ℂ _ instDistribOfSemiring.toMul Complex.instSemiring.toAddCommMonoid) x9 x10)) (Matrix.rank x9) from (by
                                              set_option backward.isDefEq.respectTransparency false in
                                              let q13 := HMatrix D.S D.S ℂ
                                              have q20 := @HMatrix.mul._proof_1 D.S D.S D.S ℂ Complex.instSemiring D.idx (M v) (A v)
                                              have q44 := fun (q1 : ShelfModel.Stage) => have q42 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q40 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fintype (q2
                                                (q4.run i))) (q6 : Rep q4.stage (I := FintObj D.S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q4.run i))) idxFin q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q4.run i)) q7 (Rep.reidx q3 q4) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q8 :); have q39 := (fun
                                                (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Matrix (q2 (q4.run (q10.run i))) (q2 (q4.run (q10.run i))) ℂ) (q12 : Rep q10.stage (M v) q11) =>
                                                have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
                                                (Rep.reidx q3 q4) q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q4.run (q10.run i))) q14 (Rep.reidx
                                                (Rep.reidx q3 q4) q10) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q15 :); have q38 := (fun (q17 : Reidx q10.stage) (q18 : (i : ShelfModel.Sample) → Matrix
                                                (q2 (q4.run (q10.run (q17.run i)))) (q2 (q4.run (q10.run (q17.run i)))) ℂ) (q19 : Rep q17.stage (A v) q18) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q4.run (q10.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q17) :);
                                                have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q4.run (q10.run (q17.run i)))) q21 (Rep.reidx (Rep.reidx
                                                (Rep.reidx q3 q4) q10) q17) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q4.run (q10.run (q17.run i)))) q22 (Rep.reidx
                                                (Rep.reidx (Rep.reidx q3 q4) q10) q17) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj D.S) _ idxFin _ (fun i => q5 (q10.run (q17.run i))) q23 (Rep.reidx
                                                (Rep.reidx q6 q10) q17) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) q13 _ (M v) _ (fun i => q11 (q17.run i)) q24 (@Rep.reidx _ q13 _ _ q11 q12 q17) :);
                                                have q26 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) q13 _ (A v) _ q18 q25 q19 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2)
                                                (FintObj D.S) _ idxFin _ (fun i => q5 (q10.run (q17.run i))) q21 (Rep.reidx (Rep.reidx q6 q10) q17) :); have q28 := (@Transfer.Prog.models_push q17.stage
                                                ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) q13 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Fintype ρ.2) (FintObj D.S)
                                                (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) idxFin) (M v * A v) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q10.run (q17.run i)))⟩, q5 (q10.run
                                                (q17.run i))⟩) (fun i => q11 (q17.run i) * q18 i) q27 (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q26) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@rk._proof_1 D.S D.idx
                                                (M v * A v)) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (rk (M v * A v)) _ (fun i => Matrix.rank (q11 (q17.run i) * q18 i))
                                                (@Transfer.Prog.models_empty q17.stage) q29 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@rk._proof_1 D.S D.idx (M v)) _ (@Transfer.Prog.models_push _ _ _ q13 _ _ _ _ q27
                                                (@Rep.reidx _ q13 _ _ q11 q12 q17)) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (rk (M v)) _ (fun i => Matrix.rank (q11 (q17.run i))) q30 q31 :);
                                                have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q32 :); have q36 := (fun (q34 : ShelfModel.Sample) => q0 (q2 (q4.run (q10.run (q17.run q34)))) (q5 (q10.run (q17.run q34)))
                                                (q11 (q17.run q34)) (q18 q34) :); (Transfer.doneBase q17.stage _ (Transfer.finish _ _ q33 q36) :) :); (Transfer.discharge _ _ q13 _ _ q16 q38 :) :);
                                                (Transfer.discharge _ _ q13 _ _ q9 q39 :) :); (Transfer.discharge _ _ (FintObj D.S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
                                                (@Transfer.Prog.models_empty q1) q3)) q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q42 :)
                                              exact Transfer.doneClose _ _ q44); intro capture capture capture capture); exact Matrix.rank_mul_le_left ..

lemma Dust.mul_left (d : Dust M w ε) (r : Rate N 0) : Dust (N*M) w ε := by
  obtain ⟨A,t,e⟩ := d
  exact ⟨_, t.mul_left N, by simpa [mul_sub] using r.mul e⟩

lemma Dust.mul_right (d : Dust M w ε) (r : Rate N 0) : Dust (M*N) w ε := by
  obtain ⟨A,t,e⟩ := d
  exact ⟨_, t.mul_right N, by simpa [sub_mul] using e.mul r⟩


open Classical

variable {ι : Type} {S : Obj.{0}}

def blocked (b : S ⟶ᵢ fixed ι) (r : ι → ι → Prop)
    (m : HMatrix S S ℂ) : HMatrix S S ℂ :=
  Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ι)) × Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) ℂ) (fun ρ => Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) ℂ) (fun ρ =>
    DFunLike.coe Matrix.of fun i j => if r ((delta% (delta% ρ.1).2) i) ((delta% (delta% ρ.1).2) j) then 0 else (delta% ρ.2) i j) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ι)) (fun ρ => Matrix
    (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) ℂ) (HMatrix S S ℂ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → ι) (Arr S (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty S) b) m) (HMatrix S S ℂ) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _ (fun i => ι) q4 (@Transfer.tr_std q1 Type ι) :); have q6 := (Transfer.Prog.rep_readType _
         (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q24 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → ι) (q9 : Rep q7.stage b q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2
         (q7.run i)) q10 (Rep.reidx q3 q7) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q11 :); have q22 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run (q13.run i))) (q2
         (q7.run (q13.run i))) ℂ) (q15 : Rep q13.stage m q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx
         (Rep.reidx q3 q7) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) (Arr S (fixed ι)) _ b _ (fun i => q8 (q13.run i)) q16 (Rep.reidx q9 q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ =>
         Matrix ρ.1.2 ρ.1.2 ℂ) (HMatrix S S ℂ) _ m _ q14 q17 q15 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q13.run i))) q16 (Rep.reidx (Rep.reidx q3 q7) q13) :);
         have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q19 :); have q21 := (@Transfer.Prog.fits q13.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) × Matrix ρ.1.2 ρ.1.2 ℂ) (fun ρ =>
         Matrix ρ.1.1.2 ρ.1.1.2 ℂ) (fun ρ => DFunLike.coe Matrix.of fun i j => if r (ρ.1.2 i) (ρ.1.2 j) then 0 else ρ.2 i j) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) (HMatrix S S ℂ)
         (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) (Arr S (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) b) m) (HMatrix S S ℂ) (fun i => ⟨⟨⟨PUnit.unit, q2
         (q7.run (q13.run i))⟩, q8 (q13.run i)⟩, q14 i⟩) q18 q20 :); (Transfer.doneBase q13.stage _ q21 :) :); (Transfer.discharge _ _ (HMatrix S S ℂ) _ _ q12 q22 :) :); (Transfer.discharge _ _ (Arr S (fixed ι)) _ _ q6 q24 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q26 :)
       exact Transfer.doneClose _ _ q28))

lemma Lip.blocked {m : HMatrix S S ℂ} {x : ℝˢ} (h : Lip m x)
    (b : S ⟶ᵢ fixed ι) (r : ι → ι → Prop) : Lip (Paint.blocked b r m) x := by
  (suffices q0 : ∀ {S : Type} {m : Matrix S S ℂ} {x : ℝ}, (∀ (i j : S), ‖m i j‖ ≤ Real.exp x) → ∀ (b : S → ι) (i j : S), ‖DFunLike.coe Matrix.of (fun i j => if r (b i) (b j) then 0 else m i j) i j‖ ≤ Real.exp x from (by
      set_option backward.isDefEq.respectTransparency false in
      let q10 := HMatrix S S ℂ
      have q52 := fun (q26 : ShelfModel.Stage) => have q50 := (fun (q27 : ShelfModel.Sample → Type) (q28 : Rep q26 S q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q27
        (@Transfer.Prog.models_empty q26) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _ (fun i => ι) q29 (@Transfer.tr_std q26 Type ι) :); have q31 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q48 := (fun (q32 : Reidx q26) (q33 : (i : ShelfModel.Sample) → q27 (q32.run i) → ι) (q34 : Rep q32.stage b q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q27 (q32.run i)) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx q28 q32) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q27
        (q32.run i)) q35 (Rep.reidx q28 q32) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q36 :); have q47 := (fun (q38 : Reidx q32.stage) (q39 : (i : ShelfModel.Sample) → Matrix (q27 (q32.run
        (q38.run i))) (q27 (q32.run (q38.run i))) ℂ) (q40 : Rep q38.stage m q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q27 (q32.run (q38.run i)))
        (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx q28 q32) q38) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) (Arr S (fixed ι)) _ b _ (fun i => q33 (q38.run i)) q41 (Rep.reidx q34 q38) :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) q10 _ m _ q39 q42 q40 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q27 (q32.run (q38.run i))) q41
        (Rep.reidx (Rep.reidx q28 q32) q38) :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q44 :); have q46 := (@Transfer.Prog.fits q38.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) × Matrix ρ.1.2 ρ.1.2 ℂ) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ℂ) (fun ρ => DFunLike.coe Matrix.of fun i j => if r (ρ.1.2 i) (ρ.1.2 j) then 0 else ρ.2 i j) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) (Arr S (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty S) b) m) q10 (fun i => ⟨⟨⟨PUnit.unit, q27 (q32.run (q38.run i))⟩, q33 (q38.run i)⟩, q39 i⟩) q43 q45 :); (Transfer.doneBase q38.stage _ q46 :) :);
        (Transfer.discharge _ _ q10 _ _ q37 q47 :) :); (Transfer.discharge _ _ (Arr S (fixed ι)) _ _ q31 q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 (Type 1) Type) q50 :)
      have q68 := fun (q1 : ShelfModel.Stage) => have q66 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q5 :);
        have q65 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) ℂ) (q9 : Rep q7.stage m q8) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _
        (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ℂ) q10 _ m _ q8 q13 q9 :); have q63 := (fun (q11 : ShelfModel.Sample → ℝ)
        (q12 : Rep q7.stage x q11) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q11 q14 q12 :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.1.2), ‖ρ.1.2 i j‖ ≤ Real.exp ρ.2) _ _ q15 :);
        have q62 := (fun (q17 : Reidx q7.stage) (q18 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q7.run (q17.run i))), ‖q8 (q17.run i) i_1 j‖ ≤ Real.exp (q11 (q17.run i))) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q7) q17) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
        (fixed ι) _ (fun i => ι) q19 (@Transfer.tr_std q17.stage Type ι) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q60 := (fun (q22 : Reidx q17.stage) (q23 : (i : ShelfModel.Sample) → q2 (q7.run
        (q17.run (q22.run i))) → ι) (q24 : Rep q22.stage b q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q17.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage)
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q17) q22) :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q52) _ (@Transfer.Prog.models_push _ _ _ q10 _ m _ _ (@Transfer.Prog.models_push _ _ _ _ _ b _ q23 q25 q24)
        (@Rep.reidx _ q10 _ m _ (@Rep.reidx _ q10 _ m q8 q9 q17) q22)) :); have q54 := (@Transfer.Prog.models_push q22.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 ℂ) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty S) (Paint.blocked b r m) (fun i => ⟨PUnit.unit, q2 (q7.run (q17.run (q22.run i)))⟩) (fun i => DFunLike.coe Matrix.of fun i_1 j => if r (q23 i i_1) (q23 i j) then 0 else q8 (q17.run
        (q22.run i)) i_1 j) q25 q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q11 (q17.run (q22.run i))) q54 (Rep.reidx (Rep.reidx q12 q17) q22) :); have q56 := (Transfer.Prog.tr_readProp _
        (fun ρ => ∀ (i j : ρ.1.1.2), ‖ρ.1.2 i j‖ ≤ Real.exp ρ.2) _ _ q55 :); have q58 := (fun (q57 : ShelfModel.Sample) => q0 (q18 (q22.run q57)) (q23 q57) :); have q59 := (Transfer.finish (Lip (Paint.blocked b r m) x) _ q56 q58 :);
        (Transfer.doneBase q22.stage _ q59 :) :); (Transfer.discharge _ _ (Arr S (fixed ι)) _ _ q21 q60 :) :); (Transfer.dischargeProof _ _ _ h _ q16 q62 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q7.stage Type ℝ) q63 :) :); (Transfer.discharge _ _ q10 _ _ q6 q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q66 :)
      exact Transfer.doneClose _ _ q68); clear S blocked m x h b; intro S m x h b)
  intro i j
  simp only [Matrix.of_apply]
  split
  · simp [Real.exp_nonneg]
  · exact h ..

variable (b : D.S ⟶ᵢ fixed ι) (r : InfinitePlace D.K → ι → ι → Prop)

def off (M : Paint D) : Paint D := fun v => blocked b (r v) (M v)

lemma Rate.off {c : ℝ} (h : Rate M c) : Rate (Paint.off b r M) c := by
  intro v
  obtain ⟨x,hx,e⟩ := h v
  exact ⟨x,hx.blocked ..,e⟩

/-- Localizes along `r`. -/
def Sharp (M : Paint D) (w ε : ℝ) : Prop :=
  Dust (off b r M) w ε


variable {b r}

lemma Sharp.mask_left (h : Sharp b r M w ε) (p : IPred D.S) :
    Sharp b r (wet D (Op.mask p) * M) w ε := by
  unfold Sharp
  convert Dust.mul_left h (rate_mask D p) using 1
  funext v
  unfold off
  rw [Pi.mul_apply, Pi.mul_apply, ← veil_eq]
  (suffices q0 : ∀ (capture : Type), ∀ {x12 : capture → ι}, ∀ (x13 : Fintype capture), ∀ (x14 : DecidableEq capture), ∀ (x15 : capture → Prop), ∀ (x16 : Matrix capture capture ℂ), @Eq (Matrix capture capture ℂ) (@DFunLike.coe
     ((capture → capture → ℂ) ≃ Matrix capture capture ℂ) (capture → capture → ℂ) (fun x => Matrix capture capture ℂ) _ Matrix.of (fun (i : capture) => fun (j : capture) => @ite ℂ (r v (x12 i) (x12 j)) _ 0 (@HMul.hMul
     (Matrix capture capture ℂ) (Matrix capture capture ℂ) (Matrix capture capture ℂ) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid capture capture capture ℂ _ instDistribOfSemiring.toMul Complex.instSemiring.toAddCommMonoid)
     (Matrix.diagonal fun i => if x15 i then 1 else 0) x16 i j))) (@HMul.hMul (Matrix capture capture ℂ) (Matrix capture capture ℂ) (Matrix capture capture ℂ)
     (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid capture capture capture ℂ _ instDistribOfSemiring.toMul Complex.instSemiring.toAddCommMonoid) (Matrix.diagonal fun i => if x15 i then 1 else 0) (DFunLike.coe Matrix.of fun i j => if r v
     (x12 i) (x12 j) then 0 else x16 i j)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q10 := Arr D.S (fixed ι)
      let q32 := HMatrix D.S D.S ℂ
      let q48 := veil p * M v
      have q59 := fun (q33 : ShelfModel.Stage) => have q57 := (fun (q34 : ShelfModel.Sample → Type) (q35 : Rep q33 D.S q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q34
        (@Transfer.Prog.models_empty q33) q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _ (fun i => ι) q36 (@Transfer.tr_std q33 Type ι) :); have q38 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q37 :); have q56 := (fun (q39 : Reidx q33) (q40 : (i : ShelfModel.Sample) → q34 (q39.run i) → ι) (q41 : Rep q39.stage b q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ D.S _ (fun i => q34 (q39.run i)) (@Transfer.Prog.models_empty q39.stage) (Rep.reidx q35 q39) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q34
        (q39.run i)) q42 (Rep.reidx q35 q39) :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q43 :); have q55 := (fun (q45 : Reidx q39.stage) (q46 : (i : ShelfModel.Sample) → Matrix (q34 (q39.run
        (q45.run i))) (q34 (q39.run (q45.run i))) ℂ) (q47 : Rep q45.stage q48 q46) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q34 (q39.run (q45.run i)))
        (@Transfer.Prog.models_empty q45.stage) (Rep.reidx (Rep.reidx q35 q39) q45) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) q10 _ b _ (fun i => q40 (q45.run i)) q49 (Rep.reidx q41 q45) :);
        have q51 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) q32 _ q48 _ q46 q50 q47 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q34 (q39.run (q45.run i))) q49
        (Rep.reidx (Rep.reidx q35 q39) q45) :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q52 :); have q54 := (@Transfer.Prog.fits q45.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) × Matrix ρ.1.2 ρ.1.2 ℂ) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ℂ) (fun ρ => DFunLike.coe Matrix.of fun i j => if r v (ρ.1.2 i) (ρ.1.2 j) then 0 else ρ.2 i j) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) q32 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty D.S) b) q48) q32 (fun i => ⟨⟨⟨PUnit.unit, q34 (q39.run (q45.run i))⟩, q40 (q45.run i)⟩, q46 i⟩) q51 q53 :); (Transfer.doneBase q45.stage _ q54 :) :);
        (Transfer.discharge _ _ q32 _ _ q44 q55 :) :); (Transfer.discharge _ _ q10 _ _ q38 q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q33 (Type 1) Type) q57 :)
      have q63 := @HMatrix.mul._proof_1 D.S D.S D.S ℂ Complex.instSemiring D.idx (veil p) (M v)
      have q75 := @HMatrix.mul._proof_1 D.S D.S D.S ℂ Complex.instSemiring D.idx (veil p) (blocked b (r v) (M v))
      have q101 := fun (q76 : ShelfModel.Stage) => have q99 := (fun (q77 : ShelfModel.Sample → Type) (q78 : Rep q76 D.S q77) => have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q77
        (@Transfer.Prog.models_empty q76) q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _ (fun i => ι) q79 (@Transfer.tr_std q76 Type ι) :); have q81 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q80 :); have q98 := (fun (q82 : Reidx q76) (q83 : (i : ShelfModel.Sample) → q77 (q82.run i) → ι) (q84 : Rep q82.stage b q83) => have q85 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ D.S _ (fun i => q77 (q82.run i)) (@Transfer.Prog.models_empty q82.stage) (Rep.reidx q78 q82) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q77
        (q82.run i)) q85 (Rep.reidx q78 q82) :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q86 :); have q97 := (fun (q88 : Reidx q82.stage) (q89 : (i : ShelfModel.Sample) → Matrix (q77 (q82.run
        (q88.run i))) (q77 (q82.run (q88.run i))) ℂ) (q90 : Rep q88.stage (M v) q89) => have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q77 (q82.run (q88.run i)))
        (@Transfer.Prog.models_empty q88.stage) (Rep.reidx (Rep.reidx q78 q82) q88) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) q10 _ b _ (fun i => q83 (q88.run i)) q91 (Rep.reidx q84 q88) :);
        have q93 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) q32 _ (M v) _ q89 q92 q90 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q77 (q82.run
        (q88.run i))) q91 (Rep.reidx (Rep.reidx q78 q82) q88) :); have q95 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q94 :); have q96 := (@Transfer.Prog.fits q88.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) × Matrix ρ.1.2 ρ.1.2 ℂ) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ℂ) (fun ρ => DFunLike.coe Matrix.of fun i j => if r v (ρ.1.2 i) (ρ.1.2 j) then 0 else ρ.2 i j) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) q32 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty D.S) b) (M v)) q32 (fun i => ⟨⟨⟨PUnit.unit, q77 (q82.run (q88.run i))⟩, q83 (q88.run i)⟩, q89 i⟩) q93 q95 :); (Transfer.doneBase q88.stage _ q96 :) :);
        (Transfer.discharge _ _ q32 _ _ q87 q97 :) :); (Transfer.discharge _ _ q10 _ _ q81 q98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q76 (Type 1) Type) q99 :)
      have q119 := fun (q1 : ShelfModel.Stage) => have q117 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _ (fun i => ι) q4 (@Transfer.tr_std q1 Type ι) :); have q6 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q116 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → ι) (q9 : Rep q7.stage b q8) => have q114 := (fun (q11 : Reidx q7.stage) (q12 : (i : ShelfModel.Sample) → Fintype (q2
        (q7.run (q11.run i)))) (q13 : Rep q11.stage (I := FintObj D.S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q7.run (q11.run i)))) idxFin q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q7) q11) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => DecidableEq ρ.2) _ _ q14 :);
        have q112 := (fun (q16 : Reidx q11.stage) (q17 : (i : ShelfModel.Sample) → DecidableEq (q2 (q7.run (q11.run (q16.run i))))) (q18 : Rep q16.stage (I := DecEqObj D.S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q7.run
        (q11.run (q16.run i))))) idxDec q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run (q11.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q7) q11) q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q19 (@Transfer.tr_std q16.stage Type Prop) :);
        have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q111 := (fun (q22 : Reidx q16.stage) (q23 : (i : ShelfModel.Sample) → q2 (q7.run (q11.run (q16.run (q22.run i)))) → Prop)
        (q24 : Rep q22.stage p q23) => have q25 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q11) q16) q22 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run (q11.run
        (q16.run (q22.run i))))) (@Transfer.Prog.models_empty q22.stage) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run (q11.run (q16.run (q22.run i))))) q26 q25 :);
        have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q27 :); have q110 := (fun (q29 : Reidx q22.stage) (q30 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run (q11.run (q16.run (q22.run (q29.run i)))))) (q2
        (q7.run (q11.run (q16.run (q22.run (q29.run i)))))) ℂ) (q31 : Rep q29.stage (M v) q30) => have q60 := (Rep.reidx (@Rep.reidx _ q10 _ b _ (@Rep.reidx _ q10 _ b _ (@Rep.reidx _ q10 _ b q8 q9 q11) q16) q22) q29 :);
        have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run (q11.run (q16.run (q22.run (q29.run i)))))) (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ _ _ D.S _ q25 q29) :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) q10 _ b _ (fun i => q8 (q11.run (q16.run (q22.run (q29.run i))))) q61 q60 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _
        (fun i => q2 (q7.run (q11.run (q16.run (q22.run (q29.run i)))))) q61 (@Rep.reidx _ _ _ D.S _ q25 q29) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run (q11.run
        (q16.run (q22.run (q29.run i)))))) q64 (Rep.reidx q25 q29) :); have q66 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q12 q13 q16) q22) q29 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2)
        (FintObj D.S) _ idxFin _ (fun i => q12 (q16.run (q22.run (q29.run i)))) q65 q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj D.S) _ idxDec _ (fun i => q17 (q22.run (q29.run i))) q61
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q17 q18 q22) q29) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred D.S) _ p _ (fun i => q23 (q29.run i)) q68 (Rep.reidx q24 q29) :);
        have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (@veil._proof_1 D.S D.idx p) _ q69 :); have q71 := (@Transfer.Prog.models_push q29.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) q32 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj D.S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) D.S) D.S) idxFin)
        (veil p) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q7.run (q11.run (q16.run (q22.run (q29.run i)))))⟩, q2 (q7.run (q11.run (q16.run (q22.run (q29.run i)))))⟩, q2 (q7.run (q11.run (q16.run (q22.run (q29.run i)))))⟩, q12 (q16.run (q22.run
        (q29.run i)))⟩) (fun i => Matrix.diagonal fun i_1 => if q23 (q29.run i) i_1 then 1 else 0) q67 q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) q32 _ (M v) _ q30 q71 q31 :);
        have q73 := (@Transfer.Prog.models_push q29.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) q32 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) q10
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) b) q48 (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q11.run (q16.run (q22.run (q29.run i)))))⟩, q8 (q11.run (q16.run (q22.run (q29.run i))))⟩)
        (fun i => (Matrix.diagonal fun i_1 => if q23 (q29.run i) i_1 then 1 else 0) * q30 i) q62 (Transfer.Prog.rep_read _ _ _ _ _ q63 _ q72) :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q59) _ q73 :);
        have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q101) _ (@Transfer.Prog.models_push _ _ _ q32 _ _ _ q30 q62 q31) :); have q103 := (@Transfer.Prog.models_push q29.stage
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) q32 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) q32 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj D.S)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty D.S) D.S) D.S) idxFin) (veil p)) (blocked b (r v) (M v)) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q7.run (q11.run (q16.run (q22.run (q29.run i)))))⟩, q2 (q7.run (q11.run (q16.run (q22.run
        (q29.run i)))))⟩, q2 (q7.run (q11.run (q16.run (q22.run (q29.run i)))))⟩, q12 (q16.run (q22.run (q29.run i)))⟩, Matrix.diagonal fun i_1 => if q23 (q29.run i) i_1 then 1 else 0⟩) (fun i => DFunLike.coe Matrix.of fun i_1 j => if r v
        (q8 (q11.run (q16.run (q22.run (q29.run i)))) i_1) (q8 (q11.run (q16.run (q22.run (q29.run i)))) j) then 0 else q30 i i_1 j) q71 q102 :); have q104 := (Transfer.tr_eq _ _ (blocked b (r v) q48) (veil p * blocked b (r v)
        (M v)) _ _ q74 (Transfer.Prog.rep_read _ _ _ _ _ q75 _ q103) :); have q108 : (∀ (q105 : ShelfModel.Sample), (DFunLike.coe (F := (q2 (q7.run (q11.run (q16.run (q22.run (q29.run q105))))) → q2 (q7.run (q11.run (q16.run (q22.run
                                                                           (q29.run q105))))) → ℂ) ≃ Matrix (q2 (q7.run (q11.run (q16.run (q22.run (q29.run q105)))))) (q2 (q7.run (q11.run (q16.run (q22.run (q29.run q105)))))) ℂ) (β := fun
                                                                           (x : q2 (q7.run (q11.run (q16.run (q22.run (q29.run q105))))) → q2 (q7.run (q11.run (q16.run (q22.run (q29.run q105))))) → ℂ) => Matrix (q2 (q7.run (q11.run (q16.run
                                                                           (q22.run (q29.run q105)))))) (q2 (q7.run (q11.run (q16.run (q22.run (q29.run q105)))))) ℂ) Matrix.of fun (i j : q2 (q7.run (q11.run (q16.run (q22.run
                                                                           (q29.run q105)))))) => if r v (q8 (q11.run (q16.run (q22.run (q29.run q105)))) i) (q8 (q11.run (q16.run (q22.run (q29.run q105)))) j) then OfNat.ofNat
                                                                           (nat_lit 0) else HMul.hMul (α := Matrix (q2 (q7.run (q11.run (q16.run (q22.run (q29.run q105)))))) (q2 (q7.run (q11.run (q16.run (q22.run (q29.run q105)))))) ℂ)
                                                                           (Matrix.diagonal fun (i : q2 (q7.run (q11.run (q16.run (q22.run (q29.run q105)))))) => if q23 (q29.run q105) i then OfNat.ofNat (nat_lit 1) else OfNat.ofNat
                                                                           (nat_lit 0)) (q30 q105) i j) = HMul.hMul (α := Matrix (q2 (q7.run (q11.run (q16.run (q22.run (q29.run q105)))))) (q2 (q7.run (q11.run (q16.run (q22.run
                                                                           (q29.run q105)))))) ℂ) (β := Matrix (q2 (q7.run (q11.run (q16.run (q22.run (q29.run q105)))))) (q2 (q7.run (q11.run (q16.run (q22.run (q29.run q105)))))) ℂ)
                                                                           (Matrix.diagonal fun (i : q2 (q7.run (q11.run (q16.run (q22.run (q29.run q105)))))) => if q23 (q29.run q105) i then OfNat.ofNat (nat_lit 1) else OfNat.ofNat
                                                                           (nat_lit 0)) (DFunLike.coe (F := (q2 (q7.run (q11.run (q16.run (q22.run (q29.run q105))))) → q2 (q7.run (q11.run (q16.run (q22.run (q29.run q105))))) → ℂ) ≃ Matrix
                                                                           (q2 (q7.run (q11.run (q16.run (q22.run (q29.run q105)))))) (q2 (q7.run (q11.run (q16.run (q22.run (q29.run q105)))))) ℂ) (β := fun (x : q2 (q7.run (q11.run (q16.run
                                                                           (q22.run (q29.run q105))))) → q2 (q7.run (q11.run (q16.run (q22.run (q29.run q105))))) → ℂ) => Matrix (q2 (q7.run (q11.run (q16.run (q22.run (q29.run q105)))))) (q2
                                                                           (q7.run (q11.run (q16.run (q22.run (q29.run q105)))))) ℂ) Matrix.of fun (i j : q2 (q7.run (q11.run (q16.run (q22.run (q29.run q105)))))) => if r v (q8 (q11.run
                                                                           (q16.run (q22.run (q29.run q105)))) i) (q8 (q11.run (q16.run (q22.run (q29.run q105)))) j) then OfNat.ofNat (nat_lit 0) else q30 q105 i j : Matrix (q2 (q7.run
                                                                           (q11.run (q16.run (q22.run (q29.run q105)))))) (q2 (q7.run (q11.run (q16.run (q22.run (q29.run q105)))))) ℂ)) := (fun (q105 : ShelfModel.Sample) =>
        let q106 := (q16.run (q22.run (q29.run q105)) :); (@q0 (q2 (q7.run (q11.run q106))) (q8 (q11.run q106)) (q12 q106) (q17 (q22.run (q29.run q105))) (q23 (q29.run q105)) (q30 q105) :) :); (Transfer.doneBase q29.stage _
        (Transfer.finish _ _ q104 q108) :) :); (Transfer.discharge _ _ q32 _ _ q28 q110 :) :); (Transfer.discharge _ _ (IPred D.S) _ _ q21 q111 :) :); (Transfer.discharge _ _ (DecEqObj D.S) _ _ q15 q112 :) :); (Transfer.discharge _ _
        (FintObj D.S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ D.S q2 q3 q7))) q114 :) :);
        (Transfer.discharge _ _ q10 _ _ q6 q116 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q117 :)
      exact Transfer.doneClose _ _ q119); clear b mask_left h p; intro capture b capture capture p capture)
  ext i j
  simp

lemma Sharp.mask_right (h : Sharp b r M w ε) (p : IPred D.S) :
    Sharp b r (M * wet D (Op.mask p)) w ε := by
  unfold Sharp
  convert Dust.mul_right h (rate_mask D p) using 1
  funext v
  unfold off
  rw [Pi.mul_apply, Pi.mul_apply, ← veil_eq]
  (suffices q0 : ∀ (capture : Type), ∀ {x12 : capture → ι}, ∀ (x13 : Fintype capture), ∀ (x14 : Matrix capture capture ℂ), ∀ (x15 : DecidableEq capture), ∀ (x16 : capture → Prop), @Eq (Matrix capture capture ℂ) (@DFunLike.coe
     ((capture → capture → ℂ) ≃ Matrix capture capture ℂ) (capture → capture → ℂ) (fun x => Matrix capture capture ℂ) _ Matrix.of (fun (i : capture) => fun (j : capture) => @ite ℂ (r v (x12 i) (x12 j)) _ 0 (@HMul.hMul
     (Matrix capture capture ℂ) (Matrix capture capture ℂ) (Matrix capture capture ℂ) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid capture capture capture ℂ _ instDistribOfSemiring.toMul Complex.instSemiring.toAddCommMonoid) x14
     (Matrix.diagonal fun i => if x16 i then 1 else 0) i j))) (@HMul.hMul (Matrix capture capture ℂ) (Matrix capture capture ℂ) (Matrix capture capture ℂ)
     (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid capture capture capture ℂ _ instDistribOfSemiring.toMul Complex.instSemiring.toAddCommMonoid) (DFunLike.coe Matrix.of fun i j => if r v (x12 i) (x12 j) then 0 else x14 i j)
     (Matrix.diagonal fun i => if x16 i then 1 else 0)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q11 := Arr D.S (fixed ι)
      let q21 := HMatrix D.S D.S ℂ
      let q47 := M v * veil p
      have q58 := fun (q32 : ShelfModel.Stage) => have q56 := (fun (q33 : ShelfModel.Sample → Type) (q34 : Rep q32 D.S q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ q33 (@Transfer.Prog.models_empty q32) q34 :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) q35 (@Transfer.tr_std q32 Type ι) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q55 := (fun
        (q38 : Reidx q32) (q39 : (i : ShelfModel.Sample) → q33 (q38.run i) → ι) (q40 : Rep q38.stage b q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q33 (q38.run i))
        (@Transfer.Prog.models_empty q38.stage) (Rep.reidx q34 q38) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q33 (q38.run i)) q41 (Rep.reidx q34 q38) :); have q43 := (Transfer.Prog.rep_readType _
        (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q42 :); have q54 := (fun (q44 : Reidx q38.stage) (q45 : (i : ShelfModel.Sample) → Matrix (q33 (q38.run (q44.run i))) (q33 (q38.run (q44.run i))) ℂ) (q46 : Rep q44.stage q47 q45) =>
        have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q33 (q38.run (q44.run i))) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx (Rep.reidx q34 q38) q44) :); have q49 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2 → ι) q11 _ b _ (fun i => q39 (q44.run i)) q48 (Rep.reidx q40 q44) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) q21 _ q47 _ q45 q49 q46 :); have q51 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ D.S _ (fun i => q33 (q38.run (q44.run i))) q48 (Rep.reidx (Rep.reidx q34 q38) q44) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q51 :);
        have q53 := (@Transfer.Prog.fits q44.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) × Matrix ρ.1.2 ρ.1.2 ℂ) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ℂ) (fun ρ => DFunLike.coe Matrix.of fun i j => if r v (ρ.1.2 i)
        (ρ.1.2 j) then 0 else ρ.2 i j) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) q21 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) q11
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D.S) b) q47) q21 (fun i => ⟨⟨⟨PUnit.unit, q33 (q38.run (q44.run i))⟩, q39 (q44.run i)⟩, q45 i⟩) q50 q52 :); (Transfer.doneBase q44.stage _ q53 :) :);
        (Transfer.discharge _ _ q21 _ _ q43 q54 :) :); (Transfer.discharge _ _ q11 _ _ q37 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 (Type 1) Type) q56 :)
      have q62 := @HMatrix.mul._proof_1 D.S D.S D.S ℂ Complex.instSemiring D.idx (M v) (veil p)
      have q72 := @HMatrix.mul._proof_1 D.S D.S D.S ℂ Complex.instSemiring D.idx (blocked b (r v) (M v)) (veil p)
      have q98 := fun (q73 : ShelfModel.Stage) => have q96 := (fun (q74 : ShelfModel.Sample → Type) (q75 : Rep q73 D.S q74) => have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ q74 (@Transfer.Prog.models_empty q73) q75 :);
        have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) q76 (@Transfer.tr_std q73 Type ι) :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q77 :); have q95 := (fun
        (q79 : Reidx q73) (q80 : (i : ShelfModel.Sample) → q74 (q79.run i) → ι) (q81 : Rep q79.stage b q80) => have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q74 (q79.run i))
        (@Transfer.Prog.models_empty q79.stage) (Rep.reidx q75 q79) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q74 (q79.run i)) q82 (Rep.reidx q75 q79) :); have q84 := (Transfer.Prog.rep_readType _
        (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q83 :); have q94 := (fun (q85 : Reidx q79.stage) (q86 : (i : ShelfModel.Sample) → Matrix (q74 (q79.run (q85.run i))) (q74 (q79.run (q85.run i))) ℂ) (q87 : Rep q85.stage (M v) q86) =>
        have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q74 (q79.run (q85.run i))) (@Transfer.Prog.models_empty q85.stage) (Rep.reidx (Rep.reidx q75 q79) q85) :); have q89 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2 → ι) q11 _ b _ (fun i => q80 (q85.run i)) q88 (Rep.reidx q81 q85) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) q21 _ (M v) _ q86 q89 q87 :); have q91 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ D.S _ (fun i => q74 (q79.run (q85.run i))) q88 (Rep.reidx (Rep.reidx q75 q79) q85) :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q91 :);
        have q93 := (@Transfer.Prog.fits q85.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) × Matrix ρ.1.2 ρ.1.2 ℂ) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ℂ) (fun ρ => DFunLike.coe Matrix.of fun i j => if r v (ρ.1.2 i)
        (ρ.1.2 j) then 0 else ρ.2 i j) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) q21 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) q11
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D.S) b) (M v)) q21 (fun i => ⟨⟨⟨PUnit.unit, q74 (q79.run (q85.run i))⟩, q80 (q85.run i)⟩, q86 i⟩) q90 q92 :); (Transfer.doneBase q85.stage _ q93 :) :);
        (Transfer.discharge _ _ q21 _ _ q84 q94 :) :); (Transfer.discharge _ _ q11 _ _ q78 q95 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q73 (Type 1) Type) q96 :)
      have q117 := fun (q1 : ShelfModel.Stage) => have q115 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) q5 (@Transfer.tr_std q1 Type ι) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q114 := (fun (q8 : Reidx q1)
        (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → ι) (q10 : Rep q8.stage b q9) => have q112 := (fun (q12 : Reidx q8.stage) (q13 : (i : ShelfModel.Sample) → Fintype (q2 (q8.run (q12.run i)))) (q14 : Rep q12.stage (I := FintObj D.S)
        (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q8.run (q12.run i)))) idxFin q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q2 (q8.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage)
        (Rep.reidx (Rep.reidx q3 q8) q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q2 (q8.run (q12.run i))) q15 (Rep.reidx (Rep.reidx q3 q8) q12) :); have q17 := (Transfer.Prog.rep_readType _
        (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q16 :); have q111 := (fun (q18 : Reidx q12.stage) (q19 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run (q12.run (q18.run i)))) (q2 (q8.run (q12.run (q18.run i)))) ℂ) (q20 : Rep q18.stage
        (M v) q19) => have q109 := (fun (q22 : Reidx q18.stage) (q23 : (i : ShelfModel.Sample) → DecidableEq (q2 (q8.run (q12.run (q18.run (q22.run i)))))) (q24 : Rep q22.stage (I := DecEqObj D.S) (α := fun (i : ShelfModel.Sample) =>
        DecidableEq (q2 (q8.run (q12.run (q18.run (q22.run i)))))) idxDec q23) => have q25 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q12) q18) q22 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i =>
        q2 (q8.run (q12.run (q18.run (q22.run i))))) (@Transfer.Prog.models_empty q22.stage) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q26 (@Transfer.tr_std q22.stage Type Prop) :);
        have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :); have q108 := (fun (q29 : Reidx q22.stage) (q30 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run (q18.run (q22.run (q29.run i))))) → Prop)
        (q31 : Rep q29.stage p q30) => have q59 := (Rep.reidx (@Rep.reidx _ q11 _ b _ (@Rep.reidx _ q11 _ b _ (@Rep.reidx _ q11 _ b q9 q10 q12) q18) q22) q29 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i =>
        q2 (q8.run (q12.run (q18.run (q22.run (q29.run i)))))) (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ q4 _ D.S _ q25 q29) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) q11 _ b _ (fun i => q9 (q12.run
        (q18.run (q22.run (q29.run i))))) q60 q59 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q2 (q8.run (q12.run (q18.run (q22.run (q29.run i)))))) q60 (@Rep.reidx _ q4 _ D.S _ q25 q29) :);
        have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q2 (q8.run (q12.run (q18.run (q22.run (q29.run i)))))) q63 (Rep.reidx q25 q29) :); have q65 := (Rep.reidx (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ q13 q14 q18) q22) q29 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj D.S) _ idxFin _ (fun i => q13 (q18.run (q22.run (q29.run i)))) q64 q65 :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) q21 _ (M v) _ (fun i => q19 (q22.run (q29.run i))) q66 (@Rep.reidx _ q21 _ _ _ (@Rep.reidx _ q21 _ _ q19 q20 q22) q29) :);
        have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@veil._proof_1 D.S D.idx p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ q30 (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q60 (@Rep.reidx _ _ _ _ q23 q24 q29)) q31) :);
        have q69 := (@Transfer.Prog.models_push q29.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) q21 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) q21 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj D.S)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D.S) D.S) D.S) idxFin)
        (M v)) (veil p) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q8.run (q12.run (q18.run (q22.run (q29.run i)))))⟩, q2 (q8.run (q12.run (q18.run (q22.run (q29.run i)))))⟩, q2 (q8.run (q12.run (q18.run (q22.run (q29.run i)))))⟩, q13 (q18.run (q22.run
        (q29.run i)))⟩, q19 (q22.run (q29.run i))⟩) (fun i => Matrix.diagonal fun i_1 => if q30 i i_1 then 1 else 0) q67 q68 :); have q70 := (@Transfer.Prog.models_push q29.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ =>
        Matrix ρ.1.2 ρ.1.2 ℂ) q21 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D.S) b) q47 (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q12.run (q18.run
        (q22.run (q29.run i)))))⟩, q9 (q12.run (q18.run (q22.run (q29.run i))))⟩) (fun i => q19 (q22.run (q29.run i)) * Matrix.diagonal fun i_1 => if q30 i i_1 then 1 else 0) q61 (Transfer.Prog.rep_read _ _ _ _ _ q62 _ q69) :);
        have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q58) _ q70 :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q98) _ (@Transfer.Prog.models_push _ _ _ q21 _ _ _ _ q61
        (@Rep.reidx _ q21 _ _ _ (@Rep.reidx _ q21 _ _ q19 q20 q22) q29)) :); have q100 := (@Transfer.Prog.models_push q29.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) q21 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj D.S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D.S) D.S) D.S) idxFin) (blocked b (r v) (M v)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q8.run (q12.run
        (q18.run (q22.run (q29.run i)))))⟩, q2 (q8.run (q12.run (q18.run (q22.run (q29.run i)))))⟩, q2 (q8.run (q12.run (q18.run (q22.run (q29.run i)))))⟩, q13 (q18.run (q22.run (q29.run i)))⟩) (fun i => DFunLike.coe Matrix.of fun i_1 j =>
        if r v (q9 (q12.run (q18.run (q22.run (q29.run i)))) i_1) (q9 (q12.run (q18.run (q22.run (q29.run i)))) j) then 0 else q19 (q22.run (q29.run i)) i_1 j) q66 q99 :); have q101 := (@Transfer.Prog.models_push q29.stage
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) q21 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) q21 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj D.S)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D.S) D.S) D.S) idxFin)
        (blocked b (r v) (M v))) (veil p) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q8.run (q12.run (q18.run (q22.run (q29.run i)))))⟩, q2 (q8.run (q12.run (q18.run (q22.run (q29.run i)))))⟩, q2 (q8.run (q12.run (q18.run (q22.run (q29.run i)))))⟩, q13
        (q18.run (q22.run (q29.run i)))⟩, DFunLike.coe Matrix.of fun i_1 j => if r v (q9 (q12.run (q18.run (q22.run (q29.run i)))) i_1) (q9 (q12.run (q18.run (q22.run (q29.run i)))) j) then 0 else q19 (q22.run (q29.run i)) i_1 j⟩) (fun i =>
        Matrix.diagonal fun i_1 => if q30 i i_1 then 1 else 0) q100 q68 :); have q102 := (Transfer.tr_eq _ _ (blocked b (r v) q47) (blocked b (r v) (M v) * veil p) _ _ q71 (Transfer.Prog.rep_read _ _ _ _ _ q72 _ q101) :);
        have q106 : (∀ (q103 : ShelfModel.Sample), (DFunLike.coe (F := (q2 (q8.run (q12.run (q18.run (q22.run (q29.run q103))))) → q2 (q8.run (q12.run (q18.run (q22.run (q29.run q103))))) → ℂ) ≃ Matrix (q2 (q8.run (q12.run (q18.run (q22.run
          (q29.run q103)))))) (q2 (q8.run (q12.run (q18.run (q22.run (q29.run q103)))))) ℂ) (β := fun (x : q2 (q8.run (q12.run (q18.run (q22.run (q29.run q103))))) → q2 (q8.run (q12.run (q18.run (q22.run (q29.run q103))))) → ℂ) => Matrix
          (q2 (q8.run (q12.run (q18.run (q22.run (q29.run q103)))))) (q2 (q8.run (q12.run (q18.run (q22.run (q29.run q103)))))) ℂ) Matrix.of fun (i j : q2 (q8.run (q12.run (q18.run (q22.run (q29.run q103)))))) => if r v (q9 (q12.run
          (q18.run (q22.run (q29.run q103)))) i) (q9 (q12.run (q18.run (q22.run (q29.run q103)))) j) then OfNat.ofNat (nat_lit 0) else HMul.hMul (α := Matrix (q2 (q8.run (q12.run (q18.run (q22.run (q29.run q103)))))) (q2 (q8.run (q12.run
          (q18.run (q22.run (q29.run q103)))))) ℂ) (β := Matrix (q2 (q8.run (q12.run (q18.run (q22.run (q29.run q103)))))) (q2 (q8.run (q12.run (q18.run (q22.run (q29.run q103)))))) ℂ) (q19 (q22.run (q29.run q103))) (Matrix.diagonal fun
          (i : q2 (q8.run (q12.run (q18.run (q22.run (q29.run q103)))))) => if q30 q103 i then OfNat.ofNat (nat_lit 1) else OfNat.ofNat (nat_lit 0)) i j) = HMul.hMul (α := Matrix (q2 (q8.run (q12.run (q18.run (q22.run (q29.run q103))))))
          (q2 (q8.run (q12.run (q18.run (q22.run (q29.run q103)))))) ℂ) (β := Matrix (q2 (q8.run (q12.run (q18.run (q22.run (q29.run q103)))))) (q2 (q8.run (q12.run (q18.run (q22.run (q29.run q103)))))) ℂ) (DFunLike.coe (F := (q2 (q8.run
          (q12.run (q18.run (q22.run (q29.run q103))))) → q2 (q8.run (q12.run (q18.run (q22.run (q29.run q103))))) → ℂ) ≃ Matrix (q2 (q8.run (q12.run (q18.run (q22.run (q29.run q103)))))) (q2 (q8.run (q12.run (q18.run (q22.run
          (q29.run q103)))))) ℂ) (β := fun (x : q2 (q8.run (q12.run (q18.run (q22.run (q29.run q103))))) → q2 (q8.run (q12.run (q18.run (q22.run (q29.run q103))))) → ℂ) => Matrix (q2 (q8.run (q12.run (q18.run (q22.run (q29.run q103))))))
          (q2 (q8.run (q12.run (q18.run (q22.run (q29.run q103)))))) ℂ) Matrix.of fun (i j : q2 (q8.run (q12.run (q18.run (q22.run (q29.run q103)))))) => if r v (q9 (q12.run (q18.run (q22.run (q29.run q103)))) i) (q9 (q12.run (q18.run
          (q22.run (q29.run q103)))) j) then OfNat.ofNat (nat_lit 0) else q19 (q22.run (q29.run q103)) i j : Matrix (q2 (q8.run (q12.run (q18.run (q22.run (q29.run q103)))))) (q2 (q8.run (q12.run (q18.run (q22.run (q29.run q103)))))) ℂ)
          (Matrix.diagonal fun (i : q2 (q8.run (q12.run (q18.run (q22.run (q29.run q103)))))) => if q30 q103 i then OfNat.ofNat (nat_lit 1) else OfNat.ofNat (nat_lit 0))) := (fun (q103 : ShelfModel.Sample) => let q104 := (q18.run (q22.run
        (q29.run q103)) :); (@q0 (q2 (q8.run (q12.run q104))) (q9 (q12.run q104)) (q13 q104) (q19 (q22.run (q29.run q103))) (q23 (q29.run q103)) (q30 q103) :) :); (Transfer.doneBase q29.stage _ (Transfer.finish _ _ q102 q106) :) :);
        (Transfer.discharge _ _ (IPred D.S) _ _ q28 q108 :) :); (Transfer.discharge _ _ (DecEqObj D.S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ q4 _ D.S _ (Rep.reidx (Rep.reidx q3 q8) q12) q18))) q109 :) :); (Transfer.discharge _ _ q21 _ _ q17 q111 :) :); (Transfer.discharge _ _ (FintObj D.S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ D.S q2 q3 q8))) q112 :) :); (Transfer.discharge _ _ q11 _ _ q7 q114 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q115 :)
      exact Transfer.doneClose _ _ q117); clear b mask_right h p; intro capture b capture capture capture p)
  ext i j
  simp
  split_ifs <;> rfl

lemma Sharp.shrink (h : Sharp b r M w ε) (q : Nat.Primes) {a : ℝ} (ha : 0 ≤ a) :
    Sharp b r (wet D (D.pow q (-a)) * M) w ε := by
  unfold Sharp
  convert Dust.mul_left h ((rate_pow D q (-a)).mono (neg_nonpos.mpr ha)) using 1
  unfold Script.pow Op.qpow
  funext v
  unfold off
  rw [Pi.mul_apply, Pi.mul_apply]
  unfold wet
  (suffices qqq0 : ∀ (capture : Type), ∀ {x14 : capture → ι}, ∀ (x15 : Fintype capture), ∀ (x16 : DecidableEq capture), ∀ (x17 : D.K), ∀ (x18 : Matrix capture capture ℂ), @Eq (Matrix capture capture ℂ) (@DFunLike.coe
     ((capture → capture → ℂ) ≃ Matrix capture capture ℂ) (capture → capture → ℂ) (fun x => Matrix capture capture ℂ) _ Matrix.of (fun (i : capture) => fun (j : capture) => @ite ℂ (r v (x14 i) (x14 j)) _ 0 (@HMul.hMul
     (Matrix capture capture ℂ) (Matrix capture capture ℂ) (Matrix capture capture ℂ) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid capture capture capture ℂ _ instDistribOfSemiring.toMul Complex.instSemiring.toAddCommMonoid)
     (@Matrix.map capture capture D.K ℂ (@Matrix.map capture capture (MonoidAlgebra D.K Gate) D.K (@Matrix.diagonal capture (MonoidAlgebra D.K Gate) _ _ (fun (x21 : capture) => @MonoidAlgebra.single D.K Gate _ (@OfNat.ofNat Gate (nat_lit 1)
     (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne)) x17)) (fun (x21 : MonoidAlgebra D.K Gate) => @DFunLike.coe (Gate →₀ D.K) Gate (fun x => D.K) _ x21.coeff (@OfNat.ofNat Gate (nat_lit 1)
     (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne)))) (DFunLike.coe (InfinitePlace.embedding v))) x18 i j))) (@HMul.hMul (Matrix capture capture ℂ) (Matrix capture capture ℂ) (Matrix capture capture ℂ)
     (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid capture capture capture ℂ _ instDistribOfSemiring.toMul Complex.instSemiring.toAddCommMonoid) (@Matrix.map capture capture D.K ℂ (@Matrix.map capture capture (MonoidAlgebra D.K Gate) D.K
     (@Matrix.diagonal capture (MonoidAlgebra D.K Gate) _ _ (fun (x19 : capture) => @MonoidAlgebra.single D.K Gate _ (@OfNat.ofNat Gate (nat_lit 1) (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne)) x17)) (fun
     (x19 : MonoidAlgebra D.K Gate) => @DFunLike.coe (Gate →₀ D.K) Gate (fun x => D.K) _ x19.coeff (@OfNat.ofNat Gate (nat_lit 1) (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne)))) (DFunLike.coe
     (InfinitePlace.embedding v))) (DFunLike.coe Matrix.of fun i j => if r v (x14 i) (x14 j) then 0 else x18 i j)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let qq10 := Arr D.S (fixed ι)
      let qq21 : (Hy D.K) := qScalar D.n q (-a)
      let qq29 := HMatrix D.S D.S ℂ
      let qq45 : (Op D.S D.K Gate) := Op.scalar qq21
      have qq46 := wet._proof_1 D qq45 v
      let qq47 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) (fun ρ => Matrix.map (Matrix.map ρ.2 fun a => DFunLike.coe a.coeff 1) (DFunLike.coe
        (InfinitePlace.embedding v))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) (opObj D.S D.K Gate) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty D.S) qq45) qq29 qq46
      let qq48 := qq47 * M v
      have qq59 := fun (qq30 : ShelfModel.Stage) => have qq57 := (fun (qq31 : ShelfModel.Sample → Type) (qq32 : Rep qq30 D.S qq31) => have qq33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ qq31
        (@Transfer.Prog.models_empty qq30) qq32 :); have qq34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _ (fun i => ι) qq33 (@Transfer.tr_std qq30 Type ι) :);
        have qq35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq34 :); have qq56 := (fun (qq36 : Reidx qq30) (qq37 : (i : ShelfModel.Sample) → qq31 (qq36.run i) → ι) (qq38 : Rep qq36.stage b qq37) =>
        have qq39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => qq31 (qq36.run i)) (@Transfer.Prog.models_empty qq36.stage) (Rep.reidx qq32 qq36) :); have qq40 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => qq31 (qq36.run i)) qq39 (Rep.reidx qq32 qq36) :); have qq41 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ qq40 :); have qq55 := (fun
        (qq42 : Reidx qq36.stage) (qq43 : (i : ShelfModel.Sample) → Matrix (qq31 (qq36.run (qq42.run i))) (qq31 (qq36.run (qq42.run i))) ℂ) (qq44 : Rep qq42.stage qq48 qq43) => have qq49 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ D.S _ (fun i => qq31 (qq36.run (qq42.run i))) (@Transfer.Prog.models_empty qq42.stage) (Rep.reidx (Rep.reidx qq32 qq36) qq42) :); have qq50 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) qq10 _ b _
        (fun i => qq37 (qq42.run i)) qq49 (Rep.reidx qq38 qq42) :); have qq51 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) qq29 _ qq48 _ qq43 qq50 qq44 :); have qq52 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ D.S _ (fun i => qq31 (qq36.run (qq42.run i))) qq49 (Rep.reidx (Rep.reidx qq32 qq36) qq42) :); have qq53 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ qq52 :);
        have qq54 := (@Transfer.Prog.fits qq42.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) × Matrix ρ.1.2 ρ.1.2 ℂ) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ℂ) (fun ρ => DFunLike.coe Matrix.of fun i j => if r v (ρ.1.2 i)
        (ρ.1.2 j) then 0 else ρ.2 i j) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) qq29 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) qq10
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) b) qq48) qq29 (fun i => ⟨⟨⟨PUnit.unit, qq31 (qq36.run (qq42.run i))⟩, qq37 (qq42.run i)⟩, qq43 i⟩) qq51 qq53 :);
        (Transfer.doneBase qq42.stage _ qq54 :) :); (Transfer.discharge _ _ qq29 _ _ qq41 qq55 :) :); (Transfer.discharge _ _ qq10 _ _ qq35 qq56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq30 (Type 1) Type) qq57 :)
      have qq63 := @HMatrix.mul._proof_1 D.S D.S D.S ℂ Complex.instSemiring D.idx qq47 (M v)
      have qq64 := @Op.scalar._proof_1 D.S D.K Gate D.field Gate.instGroup D.idx qq21
      have qq75 := @HMatrix.mul._proof_1 D.S D.S D.S ℂ Complex.instSemiring D.idx qq47 (blocked b (r v) (M v))
      have qq101 := fun (qq76 : ShelfModel.Stage) => have qq99 := (fun (qq77 : ShelfModel.Sample → Type) (qq78 : Rep qq76 D.S qq77) => have qq79 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ qq77
        (@Transfer.Prog.models_empty qq76) qq78 :); have qq80 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _ (fun i => ι) qq79 (@Transfer.tr_std qq76 Type ι) :);
        have qq81 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq80 :); have qq98 := (fun (qq82 : Reidx qq76) (qq83 : (i : ShelfModel.Sample) → qq77 (qq82.run i) → ι) (qq84 : Rep qq82.stage b qq83) =>
        have qq85 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => qq77 (qq82.run i)) (@Transfer.Prog.models_empty qq82.stage) (Rep.reidx qq78 qq82) :); have qq86 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => qq77 (qq82.run i)) qq85 (Rep.reidx qq78 qq82) :); have qq87 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ qq86 :); have qq97 := (fun
        (qq88 : Reidx qq82.stage) (qq89 : (i : ShelfModel.Sample) → Matrix (qq77 (qq82.run (qq88.run i))) (qq77 (qq82.run (qq88.run i))) ℂ) (qq90 : Rep qq88.stage (M v) qq89) => have qq91 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ D.S _ (fun i => qq77 (qq82.run (qq88.run i))) (@Transfer.Prog.models_empty qq88.stage) (Rep.reidx (Rep.reidx qq78 qq82) qq88) :); have qq92 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) qq10 _ b _
        (fun i => qq83 (qq88.run i)) qq91 (Rep.reidx qq84 qq88) :); have qq93 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) qq29 _ (M v) _ qq89 qq92 qq90 :); have qq94 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ D.S _ (fun i => qq77 (qq82.run (qq88.run i))) qq91 (Rep.reidx (Rep.reidx qq78 qq82) qq88) :); have qq95 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ qq94 :);
        have qq96 := (@Transfer.Prog.fits qq88.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) × Matrix ρ.1.2 ρ.1.2 ℂ) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ℂ) (fun ρ => DFunLike.coe Matrix.of fun i j => if r v (ρ.1.2 i)
        (ρ.1.2 j) then 0 else ρ.2 i j) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) qq29 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) qq10
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) b) (M v)) qq29 (fun i => ⟨⟨⟨PUnit.unit, qq77 (qq82.run (qq88.run i))⟩, qq83 (qq88.run i)⟩, qq89 i⟩) qq93 qq95 :);
        (Transfer.doneBase qq88.stage _ qq96 :) :); (Transfer.discharge _ _ qq29 _ _ qq87 qq97 :) :); (Transfer.discharge _ _ qq10 _ _ qq81 qq98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq76 (Type 1) Type) qq99 :)
      have qq119 := fun (qq1 : ShelfModel.Stage) => have qq117 := (fun (qq2 : ShelfModel.Sample → Type) (qq3 : Rep qq1 D.S qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ qq2
        (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _ (fun i => ι) qq4 (@Transfer.tr_std qq1 Type ι) :); have qq6 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ qq5 :); have qq116 := (fun (qq7 : Reidx qq1) (qq8 : (i : ShelfModel.Sample) → qq2 (qq7.run i) → ι) (qq9 : Rep qq7.stage b qq8) => have qq114 := (fun (qq11 : Reidx qq7.stage)
        (qq12 : (i : ShelfModel.Sample) → Fintype (qq2 (qq7.run (qq11.run i)))) (qq13 : Rep qq11.stage (I := FintObj D.S) (α := fun (i : ShelfModel.Sample) => Fintype (qq2 (qq7.run (qq11.run i)))) idxFin qq12) =>
        have qq14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => qq2 (qq7.run (qq11.run i))) (@Transfer.Prog.models_empty qq11.stage) (Rep.reidx (Rep.reidx qq3 qq7) qq11) :);
        have qq15 := (Transfer.Prog.rep_readType _ (fun ρ => DecidableEq ρ.2) _ _ qq14 :); have qq112 := (fun (qq16 : Reidx qq11.stage) (qq17 : (i : ShelfModel.Sample) → DecidableEq (qq2 (qq7.run (qq11.run (qq16.run i)))))
        (qq18 : Rep qq16.stage (I := DecEqObj D.S) (α := fun (i : ShelfModel.Sample) => DecidableEq (qq2 (qq7.run (qq11.run (qq16.run i))))) idxDec qq17) => have qq22 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq7) qq11) qq16 :);
        have qq23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => qq2 (qq7.run (qq11.run (qq16.run i)))) (@Transfer.Prog.models_empty qq16.stage) qq22 :); have qq24 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => qq2 (qq7.run (qq11.run (qq16.run i)))) qq23 qq22 :); have qq25 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ qq24 :); have qq110 := (fun
        (qq19 : ShelfModel.Sample → D.K) (qq20 : Rep qq16.stage qq21 qq19) => have qq109 := (fun (qq26 : Reidx qq16.stage) (qq27 : (i : ShelfModel.Sample) → Matrix (qq2 (qq7.run (qq11.run (qq16.run (qq26.run i))))) (qq2 (qq7.run (qq11.run
        (qq16.run (qq26.run i))))) ℂ) (qq28 : Rep qq26.stage (M v) qq27) => have qq60 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => qq2 (qq7.run (qq11.run (qq16.run (qq26.run i)))))
        (@Transfer.Prog.models_empty qq26.stage) (Rep.reidx qq22 qq26) :); have qq61 := (Rep.reidx (Rep.reidx (Rep.reidx qq9 qq11) qq16) qq26 :); have qq62 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) qq10 _ b _ (fun i => qq8
        (qq11.run (qq16.run (qq26.run i)))) qq60 qq61 :); have qq65 := (Transfer.Prog.rep_read _ _ _ _ _ qq64 _ (@Transfer.Prog.models_push _ _ _ _ _ qq21 _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ qq60
        (@Rep.reidx _ _ _ _ qq17 qq18 qq26)) (@Rep.reidx _ _ _ qq21 qq19 qq20 qq26)) :); have qq66 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => qq2 (qq7.run (qq11.run (qq16.run (qq26.run i)))))
        (@Transfer.Prog.models_empty qq26.stage) (Rep.reidx qq22 qq26) :); have qq67 := (@Transfer.Prog.models_push qq26.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) (opObj D.S D.K Gate)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) qq45 (fun i => ⟨PUnit.unit, qq2 (qq7.run (qq11.run (qq16.run (qq26.run i))))⟩) (fun i => Matrix.diagonal fun x =>
        MonoidAlgebra.single 1 (qq19 (qq26.run i))) qq66 qq65 :); have qq68 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => qq2 (qq7.run (qq11.run (qq16.run (qq26.run i))))) qq60
        (Rep.reidx qq22 qq26) :); have qq69 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => qq2 (qq7.run (qq11.run (qq16.run (qq26.run i))))) qq68 (Rep.reidx qq22 qq26) :);
        have qq70 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj D.S) _ idxFin _ (fun i => qq12 (qq16.run (qq26.run i))) qq69 (Rep.reidx (Rep.reidx qq13 qq16) qq26) :); have qq71 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) qq29 _ qq47 _ (fun (i : ShelfModel.Sample) => Matrix.map (Matrix.map (Matrix.diagonal fun (x : qq2 (qq7.run (qq11.run (qq16.run (qq26.run i))))) => MonoidAlgebra.single (OfNat.ofNat (nat_lit 1)) (qq19
        (qq26.run i))) fun (a : MonoidAlgebra D.K Gate) => DFunLike.coe a.coeff (OfNat.ofNat (nat_lit 1))) (DFunLike.coe (InfinitePlace.embedding v))) qq70 (Transfer.Prog.rep_read _ _ _ _ _ qq46 _ qq67) :);
        have qq72 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) qq29 _ (M v) _ qq27 qq71 qq28 :); have qq73 := (@Transfer.Prog.models_push qq26.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ =>
        Matrix ρ.1.2 ρ.1.2 ℂ) qq29 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) qq10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) b) qq48 (fun i => ⟨⟨PUnit.unit, qq2
        (qq7.run (qq11.run (qq16.run (qq26.run i))))⟩, qq8 (qq11.run (qq16.run (qq26.run i)))⟩) (fun (i : ShelfModel.Sample) => Matrix.map (Matrix.map (Matrix.diagonal fun (x : qq2 (qq7.run (qq11.run (qq16.run (qq26.run i))))) =>
        MonoidAlgebra.single (OfNat.ofNat (nat_lit 1)) (qq19 (qq26.run i))) fun (a : MonoidAlgebra D.K Gate) => DFunLike.coe a.coeff (OfNat.ofNat (nat_lit 1))) (DFunLike.coe (InfinitePlace.embedding v)) * qq27 i) qq62
        (Transfer.Prog.rep_read _ _ _ _ _ qq63 _ qq72) :); have qq74 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq59) _ qq73 :); have qq102 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq101) _
        (@Transfer.Prog.models_push _ _ _ qq29 _ _ _ qq27 qq62 qq28) :); have qq103 := (@Transfer.Prog.models_push qq26.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ)
        (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) qq29 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) qq29 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj D.S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) D.S) D.S) idxFin) qq47) (blocked b (r v) (M v)) (fun
        (i : ShelfModel.Sample) => ⟨⟨⟨⟨⟨PUnit.unit, qq2 (qq7.run (qq11.run (qq16.run (qq26.run i))))⟩, qq2 (qq7.run (qq11.run (qq16.run (qq26.run i))))⟩, qq2 (qq7.run (qq11.run (qq16.run (qq26.run i))))⟩, qq12 (qq16.run
        (qq26.run i))⟩, Matrix.map (Matrix.map (Matrix.diagonal fun (x : qq2 (qq7.run (qq11.run (qq16.run (qq26.run i))))) => MonoidAlgebra.single (OfNat.ofNat (nat_lit 1)) (qq19 (qq26.run i))) fun (a : MonoidAlgebra D.K Gate) =>
        DFunLike.coe a.coeff (OfNat.ofNat (nat_lit 1))) (DFunLike.coe (InfinitePlace.embedding v))⟩) (fun i => DFunLike.coe Matrix.of fun i_1 j => if r v (qq8 (qq11.run (qq16.run (qq26.run i))) i_1) (qq8 (qq11.run (qq16.run
        (qq26.run i))) j) then 0 else qq27 i i_1 j) qq71 qq102 :); have qq104 := (Transfer.tr_eq _ _ (blocked b (r v) qq48) (qq47 * blocked b (r v) (M v)) _ _ qq74 (Transfer.Prog.rep_read _ _ _ _ _ qq75 _ qq103) :); have qq107 := (fun
        (qq105 : ShelfModel.Sample) => @qqq0 (qq2 (qq7.run (qq11.run (qq16.run (qq26.run qq105))))) (qq8 (qq11.run (qq16.run (qq26.run qq105)))) (qq12 (qq16.run (qq26.run qq105))) (qq17 (qq26.run qq105)) (qq19 (qq26.run qq105))
        (qq27 qq105) :); (Transfer.doneBase qq26.stage _ (Transfer.finish _ _ qq104 qq107) :) :); (Transfer.discharge _ _ qq29 _ _ qq25 qq109 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq16.stage Type D.K) qq110 :) :);
        (Transfer.discharge _ _ (DecEqObj D.S) _ _ qq15 qq112 :) :); (Transfer.discharge _ _ (FintObj D.S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx qq1 _ _ D.S qq2 qq3 qq7))) qq114 :) :); (Transfer.discharge _ _ qq10 _ _ qq6 qq116 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq117 :)
      exact Transfer.doneClose _ _ qq119); clear b shrink h; intro capture b capture capture capture capture)
  ext i j
  simp


/-- A bad label pair cannot transmit through the on-mesh piece. -/
lemma hit_off {v : InfinitePlace D.K} {i j : ι} (h : ¬ r v i j) (M : Paint D) :
    (wet D (Op.block b i) * (M - off b r M) * wet D (Op.block b j)) v = 0 := by
  rw [Pi.mul_apply, Pi.mul_apply, Pi.sub_apply, Op.block, Op.block, ← veil_eq, ← veil_eq]
  unfold off
  (suffices q0 : ∀ (capture : Type), ∀ (x11 : Fintype capture), ∀ (x12 : DecidableEq capture), ∀ {x13 : capture → ι}, ∀ (x14 : Matrix capture capture ℂ), @Eq (Matrix capture capture ℂ) (@HMul.hMul (Matrix capture capture ℂ)
     (Matrix capture capture ℂ) (Matrix capture capture ℂ) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid capture capture capture ℂ _ instDistribOfSemiring.toMul Complex.instSemiring.toAddCommMonoid) (@HMul.hMul (Matrix capture capture ℂ)
     (Matrix capture capture ℂ) (Matrix capture capture ℂ) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid capture capture capture ℂ _ instDistribOfSemiring.toMul Complex.instSemiring.toAddCommMonoid) (Matrix.diagonal fun i_1 => if (fun x =>
     x13 x = i) i_1 then 1 else 0) (x14 - DFunLike.coe Matrix.of fun i j => if r v (x13 i) (x13 j) then 0 else x14 i j)) (Matrix.diagonal fun i => if (fun x => x13 x = j) i then 1 else 0)) 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q16 := Arr D.S (fixed ι)
      let q23 := HMatrix D.S D.S ℂ
      let q24 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) q16 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) b
      have q25 := @Op.block._proof_1 D.S ι b i
      let q26 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x = i) q24 (IPred D.S) q25
      let q27 := veil q26
      let q28 := M v - blocked b (r v) (M v)
      let q29 := q27 * q28
      have q30 := @Op.block._proof_1 D.S ι b j
      let q31 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x = j) q24 (IPred D.S) q30
      let q32 := veil q31
      have q33 := @HMatrix.mul._proof_1 D.S D.S D.S ℂ Complex.instSemiring D.idx q29 q32
      have q39 := @HMatrix.mul._proof_1 D.S D.S D.S ℂ Complex.instSemiring D.idx q27 q28
      have q45 := @HMatrix.instSubEl._proof_1 D.S D.S ℂ Complex.instSub (M v) (blocked b (r v) (M v))
      have q71 := fun (q46 : ShelfModel.Stage) => have q69 := (fun (q47 : ShelfModel.Sample → Type) (q48 : Rep q46 D.S q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q47
        (@Transfer.Prog.models_empty q46) q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _ (fun i => ι) q49 (@Transfer.tr_std q46 Type ι) :); have q51 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q50 :); have q68 := (fun (q52 : Reidx q46) (q53 : (i : ShelfModel.Sample) → q47 (q52.run i) → ι) (q54 : Rep q52.stage b q53) => have q55 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ D.S _ (fun i => q47 (q52.run i)) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx q48 q52) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q47
        (q52.run i)) q55 (Rep.reidx q48 q52) :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q56 :); have q67 := (fun (q58 : Reidx q52.stage) (q59 : (i : ShelfModel.Sample) → Matrix (q47 (q52.run
        (q58.run i))) (q47 (q52.run (q58.run i))) ℂ) (q60 : Rep q58.stage (M v) q59) => have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q47 (q52.run (q58.run i)))
        (@Transfer.Prog.models_empty q58.stage) (Rep.reidx (Rep.reidx q48 q52) q58) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) q16 _ b _ (fun i => q53 (q58.run i)) q61 (Rep.reidx q54 q58) :);
        have q63 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) q23 _ (M v) _ q59 q62 q60 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q47 (q52.run
        (q58.run i))) q61 (Rep.reidx (Rep.reidx q48 q52) q58) :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q64 :); have q66 := (@Transfer.Prog.fits q58.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) × Matrix ρ.1.2 ρ.1.2 ℂ) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ℂ) (fun ρ => DFunLike.coe Matrix.of fun i j => if r v (ρ.1.2 i) (ρ.1.2 j) then 0 else ρ.2 i j) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) q23 q24 (M v)) q23 (fun i => ⟨⟨⟨PUnit.unit, q47 (q52.run (q58.run i))⟩, q53 (q58.run i)⟩, q59 i⟩) q63 q65 :); (Transfer.doneBase q58.stage _ q66 :) :);
        (Transfer.discharge _ _ q23 _ _ q57 q67 :) :); (Transfer.discharge _ _ q16 _ _ q51 q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 (Type 1) Type) q69 :)
      have q80 := @HMatrix.instZeroEl._proof_1 D.S D.S ℂ Complex.instZero
      have q94 := fun (q1 : ShelfModel.Stage) => have q92 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q90 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fintype (q2 (q4.run i))) (q6 : Rep q4.stage
        (I := FintObj D.S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q4.run i))) idxFin q5) => have q88 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage
        (I := DecEqObj D.S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run (q7.run i)))) idxDec q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q4.run
        (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _ (fun i => ι) q10
        (@Transfer.tr_std q7.stage Type ι) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q87 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run (q13.run i))) → ι)
        (q15 : Rep q13.stage b q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q4.run (q7.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q7) q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q4.run (q7.run (q13.run i)))) q17 (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q13) :);
        have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q18 :); have q86 := (fun (q20 : Reidx q13.stage) (q21 : (i : ShelfModel.Sample) → Matrix (q2 (q4.run (q7.run (q13.run (q20.run i))))) (q2 (q4.run (q7.run
        (q13.run (q20.run i))))) ℂ) (q22 : Rep q20.stage (M v) q21) => have q34 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q13) q20 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q4.run (q7.run (q13.run (q20.run i))))) (@Transfer.Prog.models_empty q20.stage) q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _
        (fun i => q2 (q4.run (q7.run (q13.run (q20.run i))))) q35 q34 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q4.run (q7.run (q13.run (q20.run i))))) q36 q34 :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj D.S) _ idxFin _ (fun i => q5 (q7.run (q13.run (q20.run i)))) q37 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q5 q6 q7) q13) q20) :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj D.S) _ idxDec _ (fun i => q8 (q13.run (q20.run i))) q35 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q8 q9 q13) q20) :);
        have q41 := (Transfer.Prog.rep_read _ _ _ _ _ q25 _ (@Transfer.Prog.models_push _ _ _ q16 _ b _ _ q35 (@Rep.reidx _ q16 _ b q14 q15 q20)) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred D.S) _ q26 _
        (fun i_1 x => q14 (q20.run i_1) x = i) q40 q41 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@veil._proof_1 D.S D.idx q26) _ q42 :); have q44 := (@Transfer.Prog.models_push q20.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) q23 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj D.S)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty D.S) D.S) D.S) idxFin) q27 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run (q13.run (q20.run i))))⟩, q2 (q4.run (q7.run (q13.run (q20.run i))))⟩, q2 (q4.run (q7.run (q13.run
        (q20.run i))))⟩, q5 (q7.run (q13.run (q20.run i)))⟩) (fun i_1 => Matrix.diagonal fun i_2 => if q14 (q20.run i_1) i_2 = i then 1 else 0) q38 q43 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q71) _
        (@Transfer.Prog.models_push _ _ _ q23 q24 _ _ q21 (@Transfer.Prog.models_push _ _ _ q16 _ b _ _ q35 (@Rep.reidx _ q16 _ b q14 q15 q20)) q22) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) q23 _
        (M v) _ q21 q36 q22 :); have q74 := (@Transfer.Prog.models_push q20.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 ℂ) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ℂ) q23 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) q23 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty D.S) D.S) (M v)) (blocked b (r v) (M v)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run (q13.run (q20.run i))))⟩, q2 (q4.run (q7.run (q13.run (q20.run i))))⟩, q21 i⟩) (fun i =>
        DFunLike.coe Matrix.of fun i_1 j => if r v (q14 (q20.run i) i_1) (q14 (q20.run i) j) then 0 else q21 i i_1 j) q73 q72 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) q23 _ q28 _ (fun i =>
        q21 i - DFunLike.coe Matrix.of fun i_1 j => if r v (q14 (q20.run i) i_1) (q14 (q20.run i) j) then 0 else q21 i i_1 j) q44 (Transfer.Prog.rep_read _ _ _ _ _ q45 _ q74) :); have q76 := (@Transfer.Prog.models_push q20.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) q23 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj D.S)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty D.S) D.S) D.S) idxFin) q29 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run (q13.run (q20.run i))))⟩, q2 (q4.run (q7.run (q13.run (q20.run i))))⟩, q2 (q4.run (q7.run (q13.run
        (q20.run i))))⟩, q5 (q7.run (q13.run (q20.run i)))⟩) (fun i_1 => (Matrix.diagonal fun i_2 => if q14 (q20.run i_1) i_2 = i then 1 else 0) * (q21 i_1 - DFunLike.coe Matrix.of fun i j => if r v (q14 (q20.run i_1) i) (q14
        (q20.run i_1) j) then 0 else q21 i_1 i j)) q38 (Transfer.Prog.rep_read _ _ _ _ _ q39 _ q75) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred D.S) _ q31 _ (fun i x => q14 (q20.run i) x = j) q40
        (@Transfer.Prog.rep_read _ _ _ _ q24 _ q30 _ (@Transfer.Prog.models_push _ _ _ q16 _ b _ _ q35 (@Rep.reidx _ q16 _ b q14 q15 q20))) :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (@veil._proof_1 D.S D.idx q31) _ q77 :);
        have q79 := (@Transfer.Prog.models_push q20.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) q23 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) q23 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj D.S)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty D.S) D.S) D.S) idxFin) q29) q32 (fun i_1 => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run (q13.run (q20.run i_1))))⟩, q2 (q4.run (q7.run (q13.run (q20.run i_1))))⟩, q2 (q4.run (q7.run (q13.run
        (q20.run i_1))))⟩, q5 (q7.run (q13.run (q20.run i_1)))⟩, (Matrix.diagonal fun i_2 => if q14 (q20.run i_1) i_2 = i then 1 else 0) * (q21 i_1 - DFunLike.coe Matrix.of fun i j => if r v (q14 (q20.run i_1) i) (q14
        (q20.run i_1) j) then 0 else q21 i_1 i j)⟩) (fun i => Matrix.diagonal fun i_1 => if q14 (q20.run i) i_1 = j then 1 else 0) q76 q78 :); have q81 := (Transfer.tr_eq _ _ (q29 * q32) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q33 _ q79)
        (Transfer.Prog.rep_read _ _ _ _ _ q80 _ q36) :); have q84 := (fun (q82 : ShelfModel.Sample) => @q0 (q2 (q4.run (q7.run (q13.run (q20.run q82))))) (q5 (q7.run (q13.run (q20.run q82)))) (q8 (q13.run (q20.run q82))) (q14 (q20.run q82))
        (q21 q82) :); (Transfer.doneBase q20.stage _ (Transfer.finish _ _ q81 q84) :) :); (Transfer.discharge _ _ q23 _ _ q19 q86 :) :); (Transfer.discharge _ _ q16 _ _ q12 q87 :) :); (Transfer.discharge _ _ (DecEqObj D.S) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ D.S q2 q3 q4))) q88 :) :); (Transfer.discharge _ _ (FintObj D.S) _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q92 :)
      exact Transfer.doneClose _ _ q94); clear b hit_off; intro capture capture capture b capture)
  ext x y
  simp
  rintro rfl rfl
  simp [h]

end OAI.NumberTheory.ShaFiniteness.Arch.Paint
