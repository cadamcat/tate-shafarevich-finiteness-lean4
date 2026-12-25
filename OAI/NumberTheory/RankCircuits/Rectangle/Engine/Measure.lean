-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.Atlas

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}

namespace Atlas
variable (A : Atlas k₀ p n b)

open DeskTheory FMeasure

lemma wt_total (k₀ : StationField) (p : Nat.Primes) :
    ∑ _v : FinEmb k₀.K p, wt k₀.K = 1 := by
  simp [wt, FinEmb, Embeddings.card, Module.finrank_pos.ne']

def measure : FMeasure A.Chip :=
  ((count (Finset.univ : Finset (FinEmb k₀.K p))).density (fun _ => wt k₀.K)
    (by simp [wt])).bind fun v =>
    ((count Finset.univ).density (fun i => (A.g.cell i).b * (A.g.cell i).mu)
      (fun i _ => mul_nonneg (A.g.cell i).pos'.le (A.g.cell i).mu_pos.le)).map (Chip.mk v)

lemma measure_eval (f) : A.measure.eval f = ∑ v, wt k₀.K *
    ∑ i, ((A.g.cell i).b * (A.g.cell i).mu) * f ⟨v,i⟩ := by
  simp [measure]

lemma measure_vary (f : A.g.Tile → ℝ) :
    A.measure.eval (fun c => f c.i) = ∑ i, ((A.g.cell i).b * (A.g.cell i).mu) * f i := by
  rw [A.measure_eval]; dsimp; rw [← Finset.sum_mul, wt_total, one_mul]

lemma mass_est :
    ell p ≤ A.measure.mass ∧ A.measure.mass ≤ (1+A.g.err) * ell p := by
  rw [← A.measure.eval_one, A.measure_vary (fun _ => 1), ← A.g.shell_ell]
  simp only [mul_one, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum (fun i _ => A.g.cell_upper i),
    Finset.sum_le_sum (fun i _ => A.g.cell_over i)⟩

end Atlas


namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

def dust (p : HPrime) := Transfer.Prog.read ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Nat.Primes) × StationField) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% ρ.1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ => ℝ)
  (fun ρ => Mesh.err ((delta% ρ.2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)).g) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × Nat.Primes) × StationField) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas
  (delta% (delta% (delta% ρ.1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2)) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Nat.Primes) × StationField) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
  ((_ : (_ : PUnit.{1}) × Nat.Primes) × StationField) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Nat.Primes) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ =>
  Nat.Primes) hPrimes Transfer.Prog.empty p) (delta% z.toAmbient.1)) (delta% z.toSettings.9)) (delta% z.toSettings.6)) (maps z)) (fixed ℝ) (by
                             (set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1 _
                              have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q28 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 z.n q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                (fixed ℕ) _ z.n _ q4 q8 q5 :); have q26 := (fun (q6 : ShelfModel.Sample → ℝ) (q7 : Rep q1 z.bar q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q6 q9 q7 :);
                                have q11 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q10 :); have q25 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2
                                (q12.run i)) p (q4 (q12.run i)) (q6 (q12.run i))) (q14 : Rep q12.stage (maps z) q13) => have q23 := (fun (q15 : ShelfModel.Sample → Nat.Primes) (q16 : Rep q12.stage p q15) =>
                                have q17 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q15 (@Transfer.Prog.models_empty q12.stage) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                (fixed StationField) _ z.k _ (fun i => q2 (q12.run i)) q17 (Rep.reidx q3 q12) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q4 (q12.run i)) q18 (Rep.reidx q5 q12) :);
                                have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q6 (q12.run i)) q19 (Rep.reidx q7 q12) :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
                                (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q13 q20 q14 :); have q22 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Mesh.err (ρ.2 ρ.1.1.1.1.2).g) _ (fixed ℝ) _ q21
                                (@Transfer.tr_std q12.stage Type ℝ) :); (Transfer.doneBase q12.stage _ q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type Nat.Primes) q23 :) :); (Transfer.discharge _ _
                                (atlases z) _ _ q11 q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q28 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q30 :)
                              exact Transfer.doneClose _ _ q32))
def cloud (p : HPrime) : HMeasure (z.chip p) := Transfer.Prog.read ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p
  (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ => FMeasure (Atlas.Chip ((delta% ρ.2) (delta% (delta% (delta% (delta% ρ.1).1).1).2)))) (fun ρ => Atlas.measure ((delta% ρ.2) (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (Transfer.Prog.push
  ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2)) (atlases z) (Transfer.Prog.push
  ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
  (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) (delta% z.toSettings.9)) (delta% z.toSettings.6)) (maps z)) (HMeasure (chip z p)) (by
                                                    (set_option backward.isDefEq.respectTransparency false in
                                                     rename_i qi1 _
                                                     have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                                       (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q28 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 z.n q4) => have q9 := (Transfer.Prog.models_push _
                                                       (fun ρ => ℕ) (fixed ℕ) _ z.n _ q4 q8 q5 :); have q26 := (fun (q6 : ShelfModel.Sample → ℝ) (q7 : Rep q1 z.bar q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                       (fixed ℝ) _ z.bar _ q6 q9 q7 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q10 :); have q25 := (fun (q12 : Reidx q1)
                                                       (q13 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q12.run i)) p (q4 (q12.run i)) (q6 (q12.run i))) (q14 : Rep q12.stage (maps z) q13) =>
                                                       have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :);
                                                       have q23 := (fun (q15 : ShelfModel.Sample → Nat.Primes) (q16 : Rep q12.stage p q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q15 q17 q16 :);
                                                       have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q4 (q12.run i)) q18 (Rep.reidx q5 q12) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                       (fixed ℝ) _ z.bar _ (fun i => q6 (q12.run i)) q19 (Rep.reidx q7 q12) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _
                                                       (maps z) _ q13 q20 q14 :); have q22 := (Transfer.Prog.fits _ (fun ρ => FMeasure (Atlas.Chip (ρ.2 ρ.1.1.1.2))) (fun ρ => Atlas.measure (ρ.2 ρ.1.1.1.2)) _ (HMeasure (chip z p)) _ q21
                                                       (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q12.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q21))) :);
                                                       (Transfer.doneBase q12.stage _ q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type Nat.Primes) q23 :) :); (Transfer.discharge _ _
                                                       (atlases z) _ _ q11 q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q28 :) :);
                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q30 :)
                                                     exact Transfer.doneClose _ _ q32))

omit [PrismAPI] in
lemma inv_large (r : ℝˢ) :
    0 < r → (0 < hexp (-r) ∧ hexp (-r) ≤ r⁻¹) := by
  (suffices q0 : ∀ (r : ℝ), 0 < r → 0 < Real.exp (-r) ∧ Real.exp (-r) ≤ r⁻¹ from (by
      set_option backward.isDefEq.respectTransparency false in
      have q22 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q20 := (fun (q2 : ShelfModel.Sample → ℝ)
        (q3 : Rep q1 r q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ r _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ r _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℝ Real.instNeg r) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (-r) _
        (fun i => -q2 i) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 (-r)) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hexp (-r)) _ (fun i => Real.exp
        (-q2 i)) q4 q10 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hexp (-r)) _ (fun i => Real.exp (-q2 i))
        (@Transfer.Prog.models_empty q1) q10 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv r) _ q7 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (r⁻¹) _ (fun i =>
        (q2 i)⁻¹) q13 q14 :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q17 := (Transfer.tr_arrow _ _ _ _ q6 (Transfer.tr_and _ _ _ _ q12 q16) :); have q19 := (Transfer.finish _ _ q17 (fun
        (q18 : ShelfModel.Sample) => q0 (q2 q18)) :); (Transfer.doneBase q1 _ q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q20 :)
      exact Transfer.doneClose _ _ q22); clear r; intro r)
  intro h
  exact ⟨Real.exp_pos _,by
    rw [Real.exp_neg]; exact inv_anti₀ h (by linarith [Real.add_one_le_exp r])⟩

lemma dust_fine (p : HPrime) :
    0 < z.dust p ∧ z.dust p ≤ hexp (-z.n) ∧ hexp (-z.n) ≤ (z.n:ℝˢ)⁻¹ := by
  rw [← and_assoc]; refine ⟨?_, (inv_large _ (by (set_option backward.isDefEq.respectTransparency false in
                                                  let q2 : (Hy ℝ) := hnatCast z.n
                                                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                  have q5 := @Iff.mpr (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q2) (@Iff.mp _ _ (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q2) (@And.left _ _
                                                    (@Settings.on_n _)))
                                                  exact Classical.byContradiction (fun (q1 : ¬0 < q2) => q1 q5)))).2⟩
  (suffices q0 : ∀ (fld : StationField), (@Kit fld.K _ (NF.kits._proof_1 ⟨PUnit.unit, fld⟩)) → ∀ (L : Type), ∀ (n : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) n) → ∀ (bar : ℝ) (hl : IsTotallyComplex fld.K) (hf : Finite L)
     (he : Nonempty L) (maps : (p : Nat.Primes) → Atlas fld p n bar) (p : Nat.Primes), let a₀ := maps p; let this := hl; let this := hf; let this := Fintype.ofFinite L; let this := he; 0 < Mesh.err (maps p).g ∧ Mesh.err
     (maps p).g ≤ Real.exp (-Nat.cast n) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q13 := z.toSettings
      let q27 := fixed ℝ
      have q99 := fun (q68 : ShelfModel.Stage) => have q97 := (fun (q69 : ShelfModel.Sample → StationField) (q70 : Rep q68 z.k q69) => have q75 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q69
        (@Transfer.Prog.models_empty q68) q70 :); have q95 := (fun (q71 : ShelfModel.Sample → ℕ) (q72 : Rep q68 q13.n q71) => have q76 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13.n _ q71 q75 q72 :); have q93 := (fun
        (q73 : ShelfModel.Sample → ℝ) (q74 : Rep q68 q13.bar q73) => have q77 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ q13.bar _ q73 q76 q74 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q77 :); have q92 := (fun (q79 : Reidx q68) (q80 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q69 (q79.run i)) p (q71 (q79.run i)) (q73 (q79.run i))) (q81 : Rep q79.stage
        (maps z) q80) => have q90 := (fun (q82 : ShelfModel.Sample → Nat.Primes) (q83 : Rep q79.stage p q82) => have q84 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q82 (@Transfer.Prog.models_empty q79.stage) q83 :);
        have q85 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q69 (q79.run i)) q84 (Rep.reidx q70 q79) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13.n _ (fun i =>
        q71 (q79.run i)) q85 (Rep.reidx q72 q79) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ q13.bar _ (fun i => q73 (q79.run i)) q86 (Rep.reidx q74 q79) :); have q88 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q80 q87 q81 :); have q89 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Mesh.err (ρ.2 ρ.1.1.1.1.2).g) _ q27 _ q88 (@Transfer.tr_std q79.stage Type ℝ) :);
        (Transfer.doneBase q79.stage _ q89 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q79.stage Type Nat.Primes) q90 :) :); (Transfer.discharge _ _ (atlases z) _ _ q78 q92 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q68 Type ℝ) q93 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68 Type ℕ) q95 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68 (Type 1) StationField) q97 :)
      let q109 : (Hy ℝ) := hnatCast q13.n
      let q110 := -q109
      have q160 := fun (q1 : ShelfModel.Stage) => have q158 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q156 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q154 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Kit (q2 (q4.run (q6.run i))).K) (q8 : Rep q6.stage z.kit q7) => have q152 := (fun (q9 : Reidx q6.stage) (q10 : ∀ (i : ShelfModel.Sample), q7 (q9.run i) = q7
        (q9.run i)) => have q150 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q9.stage q13.L q11) => have q148 := (fun (q14 : Reidx q9.stage) (q15 : ∀ (i : ShelfModel.Sample), q11 (q14.run i) = q11 (q14.run i)) =>
        have q30 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q9) q14 :); have q146 := (fun (q16 : ShelfModel.Sample → ℕ) (q17 : Rep q14.stage q13.n q16) => have q144 := (fun (q18 : Reidx q14.stage)
        (q19 : ∀ (i : ShelfModel.Sample), q16 (q18.run i) = q16 (q18.run i)) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q18.stage) (@Transfer.tr_std q18.stage ℕ 0) :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13.n _ (fun i => q16 (q18.run i)) q20 (Rep.reidx q17 q18) :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q21 :); have q142 := (fun
        (q23 : Reidx q18.stage) (q24 : ∀ (i : ShelfModel.Sample), 0 < q16 (q18.run (q23.run i))) => have q36 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q14) q18) q23 :); have q140 := (fun (q25 : ShelfModel.Sample → ℝ)
        (q26 : Rep q23.stage q13.bar q25) => have q138 := (fun (q28 : Reidx q23.stage) (q29 : ∀ (i : ShelfModel.Sample), q25 (q28.run i) = q25 (q28.run i)) => have q31 := (Rep.reidx (Rep.reidx (Rep.reidx q30 q18) q23) q28 :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run (q28.run i)))))))) (@Transfer.Prog.models_empty q28.stage) q31 :);
        have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => IsTotallyComplex ρ.2.K) _ _ q32 :); have q44 := (Rep.reidx (Rep.reidx (Rep.reidx q17 q18) q23) q28 :); have q136 := (fun (q34 : Reidx q28.stage)
        (q35 : ∀ (i : ShelfModel.Sample), IsTotallyComplex (q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run (q28.run (q34.run i))))))))).K) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q13.L _ (fun i => q11 (q14.run (q18.run (q23.run (q28.run (q34.run i)))))) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx q36 q28) q34) :); have q38 := (Transfer.Prog.tr_readProp _
        (fun ρ => Finite ρ.2) _ _ q37 :); have q134 := (fun (q39 : Reidx q34.stage) (q40 : ∀ (i : ShelfModel.Sample), Finite (q11 (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run i)))))))) => have q47 := (Rep.reidx (Rep.reidx
        (Rep.reidx q26 q28) q34) q39 :); have q132 := (fun (q41 : Reidx q39.stage) (q42 : ∀ (i : ShelfModel.Sample), Nonempty (q11 (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run i))))))))) =>
        have q43 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run i)))))))))))
        (@Transfer.Prog.models_empty q41.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q31 q34) q39) q41) :); have q45 := (Rep.reidx (Rep.reidx (Rep.reidx q44 q34) q39) q41 :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13.n _ (fun i => q16 (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run i))))))) q43 q45 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ q13.bar _
        (fun i => q25 (q28.run (q34.run (q39.run (q41.run i))))) q46 (Rep.reidx q47 q41) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q48 :); have q131 := (fun
        (q50 : Reidx q41.stage) (q51 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run i)))))))))))) p (q16 (q18.run (q23.run (q28.run
        (q34.run (q39.run (q41.run (q50.run i)))))))) (q25 (q28.run (q34.run (q39.run (q41.run (q50.run i))))))) (q52 : Rep q50.stage (maps z) q51) => have q57 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ q31 q34) q39) q41) q50 :); have q129 := (fun (q53 : Reidx q50.stage) (q54 : ∀ (i : ShelfModel.Sample), q51 (q53.run i) = q51 (q53.run i)) => have q58 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run (q53.run i))))))))))))) (@Transfer.Prog.models_empty q53.stage) (Rep.reidx q57 q53) :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13.n _ (fun i => q16 (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run (q53.run i))))))))) q58 (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ q45 q50) q53) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ q13.bar _ (fun i => q25 (q28.run (q34.run (q39.run (q41.run (q50.run (q53.run i))))))) q59 (@Rep.reidx _ q27 _ _ _
        (@Rep.reidx _ q27 _ _ _ (Rep.reidx q47 q41) q50) q53) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q51 (q53.run i)) q60
        (@Rep.reidx _ _ _ _ q51 q52 q53) :); have q127 := (fun (q55 : ShelfModel.Sample → Nat.Primes) (q56 : Rep q53.stage p q55) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q55 q61 q56 :);
        have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@atlas._proof_1 qi1 z p) _ q62 :); have q64 := (Transfer.tr_eq _ _ (atlas z p) (atlas z p) _ _ q63 q63 :); have q126 := (fun (q65 : Reidx q53.stage)
        (q66 : ∀ (i : ShelfModel.Sample), q51 (q53.run (q65.run i)) (q55 (q65.run i)) = q51 (q53.run (q65.run i)) (q55 (q65.run i))) => have q67 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ 0 _ (fun i => 0)
        (@Transfer.Prog.models_empty q65.stage) (@Transfer.tr_std q65.stage ℝ 0) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q55 (q65.run i)) (@Transfer.Prog.models_empty q65.stage)
        (Rep.reidx q56 q65) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run
        (q53.run (q65.run i)))))))))))))) q100 (@Rep.reidx _ _ _ _ _ (Rep.reidx q57 q53) q65) :); have q102 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q45 q50) q53) q65 :); have q103 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ q13.n _ (fun i => q16 (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run (q53.run (q65.run i)))))))))) q101 q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ q13.bar _ (fun i => q25
        (q28.run (q34.run (q39.run (q41.run (q50.run (q53.run (q65.run i)))))))) q103 (@Rep.reidx _ q27 _ _ _ (@Rep.reidx _ q27 _ _ _ (@Rep.reidx _ q27 _ _ _ (Rep.reidx q47 q41) q50) q53) q65) :); have q105 := (Transfer.Prog.models_push _
        (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q51 (q53.run (q65.run i))) q104 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q51 q52 q53) q65) :);
        have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q99) _ q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ (dust z p) _ (fun i => Mesh.err (q51 (q53.run (q65.run i)) (q55
        (q65.run i))).g) q67 q106 :); have q108 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q107 :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q13.n) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q65.stage) q102) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ q109 _ (fun i => Nat.cast (q16 (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run
        (q53.run (q65.run i))))))))))) (@Transfer.Prog.models_empty q65.stage) q111 :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℝ Real.instNeg q109) _ q112 :); have q114 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q27 _ q110 _ (fun i => -Nat.cast (q16 (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run (q53.run (q65.run i))))))))))) (@Transfer.Prog.models_empty q65.stage) q113 :); have q115 := (Transfer.Prog.rep_read _ _ _ _ _
        (hexp._proof_1 q110) _ q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ (dust z p) _ (fun i => Mesh.err (q51 (q53.run (q65.run i)) (q55 (q65.run i))).g) (@Transfer.Prog.models_empty q65.stage) q106 :);
        have q117 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ (hexp q110) _ (fun i => Real.exp (-Nat.cast (q16 (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run (q53.run (q65.run i)))))))))))) q116 q115 :);
        have q118 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q117 :); have q124 : (∀ (q119 : ShelfModel.Sample), let a₀ := q51 (q53.run (q65.run q119)) (q55 (q65.run q119)); let this := q35 (q39.run (q41.run (q50.run
                                                                                        (q53.run (q65.run q119))))); let this := q40 (q41.run (q50.run (q53.run (q65.run q119)))); let this := Fintype.ofFinite (q11 (q14.run (q18.run (q23.run
                                                                                        (q28.run (q34.run (q39.run (q41.run (q50.run (q53.run (q65.run q119))))))))))); let this := q42 (q50.run (q53.run (q65.run q119))); 0 < Mesh.err (q51
                                                                                        (q53.run (q65.run q119)) (q55 (q65.run q119))).g ∧ Mesh.err (q51 (q53.run (q65.run q119)) (q55 (q65.run q119))).g ≤ Real.exp (-Nat.cast (q16 (q18.run
                                                                                        (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run (q53.run (q65.run q119)))))))))))) := (fun (q119 : ShelfModel.Sample) => let q120 := (q50.run
        (q53.run (q65.run q119)) :); let q121 := (q39.run (q41.run q120) :); let q122 := (q28.run (q34.run q121) :); (q0 _ (q7 (q9.run (q14.run (q18.run (q23.run q122))))) _ _ (q24 q122) (q25 q122) (q35 q121) (q40 (q41.run q120)) (q42 q120)
        (q51 (q53.run (q65.run q119))) (q55 (q65.run q119)) :) :); have q125 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q108 q118) q124 :); (Transfer.doneBase q65.stage _ q125 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ q64 q126 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q53.stage Type Nat.Primes) q127 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (@Transfer.tr_eq _ _ _ _ _ q51 q51 q52 q52) q129 :) :); (Transfer.discharge _ _ (atlases z) _ _ q49 q131 :) :); (Transfer.dischargeProof _ _ _ (Settings.nonempty q13) _ (@Transfer.tr_nonempty _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx
        (Rep.reidx q36 q28) q34) q39)) q132 :) :); (Transfer.dischargeProof _ _ _ (Settings.finite q13) _ (Transfer.tr_fact (IsHFinite q13.L) _ q38) q134 :) :); (Transfer.dischargeProof _ _ _ (Ambient.complex z.toAmbient) _ q33 q136 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q26 q26) q138 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23.stage Type ℝ) q140 :) :); (Transfer.dischargeProof _ _ _
        (Settings.n_pos q13) _ q22 q142 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q17 q17) q144 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14.stage Type ℕ) q146 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q12 q12) q148 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage (Type 1) Type) q150 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (@Transfer.tr_eq _ _ _ _ _ q7 q7 q8 q8) q152 :) :); (Transfer.discharge _ _ (NF.kits z.k) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 _ _ _ q2 q3 q4))) q154 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q156 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q158 :)
      exact Transfer.doneClose _ _ q160); clear p; intro fld kit L n hn bar _ _ _ maps p a₀ _ _ _ _)
  exact ⟨a₀.g.err_pos,a₀.fine⟩

open HMeasure

lemma mass_cloud (hp : z.Has p) :
    mass (z.cloud p) =ₐ[z.G.v] p.log := by
  obtain ⟨h,k⟩ : p.log ≤ mass (z.cloud p) ∧
      mass (z.cloud p) ≤ (1+z.dust p) * p.log := by (suffices q0 : ∀ (fld : StationField), (@Kit fld.K _ (NF.kits._proof_1 ⟨PUnit.unit, fld⟩)) → ∀ (L : Type), ∀ (n : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ
                                                       (nat_lit 0) Zero.toOfNat0) n) → ∀ (bar : ℝ) (hl : IsTotallyComplex fld.K) (hf : Finite L) (he : Nonempty L)
                                                       (maps : (p : Nat.Primes) → Atlas fld p n bar) {p : Nat.Primes}, let a₀ := maps p; let this := hl; let this := hf; let this := Fintype.ofFinite L; let this := he; Real.log
                                                       (Nat.cast p.val) ≤ FMeasure.mass (Atlas.measure (maps p)) ∧ FMeasure.mass (Atlas.measure (maps p)) ≤ (1 + Mesh.err (maps p).g) * Real.log (Nat.cast p.val) from (by
                                                        set_option backward.isDefEq.respectTransparency false in
                                                        rename_i qi1
                                                        let q26 := fixed ℝ
                                                        let q52 := atlases z
                                                        let q53 := maps z
                                                        have q68 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat p)
                                                        have q114 := fun (q83 : ShelfModel.Stage) => have q112 := (fun (q84 : ShelfModel.Sample → StationField) (q85 : Rep q83 z.k q84) => have q90 := (Transfer.Prog.models_push _ (fun ρ =>
                                                          StationField) (fixed StationField) _ z.k _ q84 (@Transfer.Prog.models_empty q83) q85 :); have q110 := (fun (q86 : ShelfModel.Sample → ℕ) (q87 : Rep q83 z.n q86) =>
                                                          have q91 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q86 q90 q87 :); have q108 := (fun (q88 : ShelfModel.Sample → ℝ) (q89 : Rep q83 z.bar q88) =>
                                                          have q92 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ z.bar _ q88 q91 q89 :); have q93 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                          (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q92 :); have q107 := (fun (q94 : Reidx q83) (q95 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q84 (q94.run i)) p (q86
                                                          (q94.run i)) (q88 (q94.run i))) (q96 : Rep q94.stage q53 q95) => have q99 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q84
                                                          (q94.run i)) (@Transfer.Prog.models_empty q94.stage) (Rep.reidx q85 q94) :); have q105 := (fun (q97 : ShelfModel.Sample → Nat.Primes) (q98 : Rep q94.stage p q97) =>
                                                          have q100 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q97 q99 q98 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q86
                                                          (q94.run i)) q100 (Rep.reidx q87 q94) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ z.bar _ (fun i => q88 (q94.run i)) q101 (Rep.reidx q89 q94) :);
                                                          have q103 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q52 _ q53 _ q95 q102 q96 :); have q104 := (Transfer.Prog.fits _ (fun ρ => FMeasure
                                                          (Atlas.Chip (ρ.2 ρ.1.1.1.2))) (fun ρ => Atlas.measure (ρ.2 ρ.1.1.1.2)) _ (HMeasure (chip z p)) _ q103 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q94.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q103))) :); (Transfer.doneBase q94.stage _ q104 :) :);
                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q94.stage Type Nat.Primes) q105 :) :); (Transfer.discharge _ _ q52 _ _ q93 q107 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                          (@Transfer.tr_std q83 Type ℝ) q108 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q83 Type ℕ) q110 :) :);
                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q83 (Type 1) StationField) q112 :)
                                                        let q120 := 1 + dust z p
                                                        have q121 := @instMulHy._proof_1 ℝ Real.instMul q120 (HPrime.log p)
                                                        have q154 := fun (q123 : ShelfModel.Stage) => have q152 := (fun (q124 : ShelfModel.Sample → StationField) (q125 : Rep q123 z.k q124) => have q130 := (Transfer.Prog.models_push _
                                                          (fun ρ => StationField) (fixed StationField) _ z.k _ q124 (@Transfer.Prog.models_empty q123) q125 :); have q150 := (fun (q126 : ShelfModel.Sample → ℕ) (q127 : Rep q123 z.n q126) =>
                                                          have q131 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q126 q130 q127 :); have q148 := (fun (q128 : ShelfModel.Sample → ℝ) (q129 : Rep q123 z.bar q128) =>
                                                          have q132 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ z.bar _ q128 q131 q129 :); have q133 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                          (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q132 :); have q147 := (fun (q134 : Reidx q123) (q135 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q124 (q134.run i)) p
                                                          (q126 (q134.run i)) (q128 (q134.run i))) (q136 : Rep q134.stage q53 q135) => have q145 := (fun (q137 : ShelfModel.Sample → Nat.Primes) (q138 : Rep q134.stage p q137) =>
                                                          have q139 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q137 (@Transfer.Prog.models_empty q134.stage) q138 :); have q140 := (Transfer.Prog.models_push _
                                                          (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q124 (q134.run i)) q139 (Rep.reidx q125 q134) :); have q141 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                          (fixed ℕ) _ z.n _ (fun i => q126 (q134.run i)) q140 (Rep.reidx q127 q134) :); have q142 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ z.bar _ (fun i => q128 (q134.run i)) q141
                                                          (Rep.reidx q129 q134) :); have q143 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) q52 _ q53 _ q135 q142 q136 :);
                                                          have q144 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Mesh.err (ρ.2 ρ.1.1.1.1.2).g) _ q26 _ q143 (@Transfer.tr_std q134.stage Type ℝ) :);
                                                          (Transfer.doneBase q134.stage _ q144 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q134.stage Type Nat.Primes) q145 :) :);
                                                          (Transfer.discharge _ _ q52 _ _ q133 q147 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q123 Type ℝ) q148 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                          (@Transfer.tr_std q123 Type ℕ) q150 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q123 (Type 1) StationField) q152 :)
                                                        have q209 := fun (q1 : ShelfModel.Stage) => have q207 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q205 := (fun (q4 : Reidx q1)
                                                          (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) => have q203 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Kit (q2 (q4.run (q6.run i))).K)
                                                          (q8 : Rep q6.stage z.kit q7) => have q201 := (fun (q9 : Reidx q6.stage) (q10 : ∀ (i : ShelfModel.Sample), q7 (q9.run i) = q7 (q9.run i)) => have q199 := (fun
                                                          (q11 : ShelfModel.Sample → Type) (q12 : Rep q9.stage z.L q11) => have q197 := (fun (q13 : Reidx q9.stage) (q14 : ∀ (i : ShelfModel.Sample), q11 (q13.run i) = q11 (q13.run i)) =>
                                                          have q29 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q9) q13 :); have q195 := (fun (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q13.stage z.n q15) => have q193 := (fun
                                                          (q17 : Reidx q13.stage) (q18 : ∀ (i : ShelfModel.Sample), q15 (q17.run i) = q15 (q17.run i)) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0)
                                                          (@Transfer.Prog.models_empty q17.stage) (@Transfer.tr_std q17.stage ℕ 0) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q15 (q17.run i)) q19
                                                          (Rep.reidx q16 q17) :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q20 :); have q191 := (fun (q22 : Reidx q17.stage)
                                                          (q23 : ∀ (i : ShelfModel.Sample), 0 < q15 (q17.run (q22.run i))) => have q35 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q13) q17) q22 :); have q189 := (fun (q24 : ShelfModel.Sample → ℝ)
                                                          (q25 : Rep q22.stage z.bar q24) => have q187 := (fun (q27 : Reidx q22.stage) (q28 : ∀ (i : ShelfModel.Sample), q24 (q27.run i) = q24 (q27.run i)) => have q30 := (Rep.reidx (Rep.reidx
                                                          (Rep.reidx q29 q17) q22) q27 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q13.run (q17.run
                                                          (q22.run (q27.run i)))))))) (@Transfer.Prog.models_empty q27.stage) q30 :); have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => IsTotallyComplex ρ.2.K) _ _ q31 :);
                                                          have q43 := (Rep.reidx (Rep.reidx (Rep.reidx q16 q17) q22) q27 :); have q185 := (fun (q33 : Reidx q27.stage) (q34 : ∀ (i : ShelfModel.Sample), IsTotallyComplex (q2 (q4.run (q6.run
                                                          (q9.run (q13.run (q17.run (q22.run (q27.run (q33.run i))))))))).K) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q11
                                                          (q13.run (q17.run (q22.run (q27.run (q33.run i)))))) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx q35 q27) q33) :); have q37 := (Transfer.Prog.tr_readProp _
                                                          (fun ρ => Finite ρ.2) _ _ q36 :); have q183 := (fun (q38 : Reidx q33.stage) (q39 : ∀ (i : ShelfModel.Sample), Finite (q11 (q13.run (q17.run (q22.run (q27.run (q33.run
                                                          (q38.run i)))))))) => have q46 := (Rep.reidx (Rep.reidx (Rep.reidx q25 q27) q33) q38 :); have q181 := (fun (q40 : Reidx q38.stage) (q41 : ∀ (i : ShelfModel.Sample), Nonempty (q11
                                                          (q13.run (q17.run (q22.run (q27.run (q33.run (q38.run (q40.run i))))))))) => have q42 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i =>
                                                          q2 (q4.run (q6.run (q9.run (q13.run (q17.run (q22.run (q27.run (q33.run (q38.run (q40.run i))))))))))) (@Transfer.Prog.models_empty q40.stage) (@Rep.reidx _ _ _ _ _
                                                          (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q30 q33) q38) q40) :); have q44 := (Rep.reidx (Rep.reidx (Rep.reidx q43 q33) q38) q40 :); have q45 := (Transfer.Prog.models_push _
                                                          (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q15 (q17.run (q22.run (q27.run (q33.run (q38.run (q40.run i))))))) q42 q44 :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
                                                          ℝ) q26 _ z.bar _ (fun i => q24 (q27.run (q33.run (q38.run (q40.run i))))) q45 (Rep.reidx q46 q40) :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                          (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q47 :); have q180 := (fun (q49 : Reidx q40.stage) (q50 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q4.run (q6.run
                                                          (q9.run (q13.run (q17.run (q22.run (q27.run (q33.run (q38.run (q40.run (q49.run i)))))))))))) p (q15 (q17.run (q22.run (q27.run (q33.run (q38.run (q40.run (q49.run i)))))))) (q24
                                                          (q27.run (q33.run (q38.run (q40.run (q49.run i))))))) (q51 : Rep q49.stage q53 q50) => have q58 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
                                                          (@Rep.reidx _ _ _ _ _ q30 q33) q38) q40) q49 :); have q178 := (fun (q54 : Reidx q49.stage) (q55 : ∀ (i : ShelfModel.Sample), q50 (q54.run i) = q50 (q54.run i)) =>
                                                          have q59 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q13.run (q17.run (q22.run (q27.run (q33.run
                                                          (q38.run (q40.run (q49.run (q54.run i))))))))))))) (@Transfer.Prog.models_empty q54.stage) (Rep.reidx q58 q54) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                          (fixed ℕ) _ z.n _ (fun i => q15 (q17.run (q22.run (q27.run (q33.run (q38.run (q40.run (q49.run (q54.run i))))))))) q59 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q44 q49) q54) :);
                                                          have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ z.bar _ (fun i => q24 (q27.run (q33.run (q38.run (q40.run (q49.run (q54.run i))))))) q60 (@Rep.reidx _ q26 _ _ _
                                                          (@Rep.reidx _ q26 _ _ _ (Rep.reidx q46 q40) q49) q54) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) q52 _ q53 _ (fun i => q50
                                                          (q54.run i)) q61 (@Rep.reidx _ q52 _ q53 q50 q51 q54) :); have q176 := (fun (q56 : ShelfModel.Sample → Nat.Primes) (q57 : Rep q54.stage p q56) =>
                                                          have q63 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q56 q62 q57 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@atlas._proof_1 qi1 z p) _ q63 :);
                                                          have q65 := (Transfer.tr_eq _ _ (atlas z p) (atlas z p) _ _ q64 q64 :); have q175 := (fun (q66 : Reidx q54.stage) (q67 : ∀ (i : ShelfModel.Sample), q50 (q54.run (q66.run i)) (q56
                                                          (q66.run i)) = q50 (q54.run (q66.run i)) (q56 (q66.run i))) => have q69 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q56 (q66.run i))
                                                          (@Transfer.Prog.models_empty q66.stage) (Rep.reidx q57 q66) :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 p) _ q69 :);
                                                          have q71 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q56 (q66.run i)).val) (@Transfer.Prog.models_empty q66.stage) q70 :);
                                                          have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ (HPrime.num p) _ (fun i => Nat.cast (q56 (q66.run i)).val) (@Transfer.Prog.models_empty q66.stage)
                                                          (Transfer.Prog.rep_read _ _ _ _ _ q68 _ q71) :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (HPrime.num p)) _ q72 :); have q74 := (Transfer.Prog.models_push _
                                                          (fun ρ => ℝ) q26 _ (HPrime.log p) _ (fun i => Real.log (Nat.cast (q56 (q66.run i)).val)) (@Transfer.Prog.models_empty q66.stage) q73 :); have q75 := (Transfer.Prog.models_push _
                                                          (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q13.run (q17.run (q22.run (q27.run (q33.run (q38.run (q40.run (q49.run (q54.run
                                                          (q66.run i)))))))))))))) (@Transfer.Prog.models_empty q66.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q58 q54) q66) :); have q76 := (Transfer.Prog.models_push _ (fun ρ =>
                                                          Nat.Primes) hPrimes _ p _ (fun i => q56 (q66.run i)) q75 (Rep.reidx q57 q66) :); have q77 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q44 q49) q54) q66 :);
                                                          have q78 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q15 (q17.run (q22.run (q27.run (q33.run (q38.run (q40.run (q49.run (q54.run
                                                          (q66.run i)))))))))) q76 q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ z.bar _ (fun i => q24 (q27.run (q33.run (q38.run (q40.run (q49.run (q54.run
                                                          (q66.run i)))))))) q78 (@Rep.reidx _ q26 _ _ _ (@Rep.reidx _ q26 _ _ _ (@Rep.reidx _ q26 _ _ _ (Rep.reidx q46 q40) q49) q54) q66) :); have q80 := (Transfer.Prog.models_push _
                                                          (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q52 _ q53 _ (fun i => q50 (q54.run (q66.run i))) q79 (@Rep.reidx _ q52 _ q53 _ (@Rep.reidx _ q52 _ q53 q50 q51 q54) q66) :);
                                                          have q81 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                                          (chip z p) _ (fun i => Atlas.Chip (q50 (q54.run (q66.run i)) (q56 (q66.run i)))) (@Transfer.Prog.models_empty q66.stage) q81 :); have q115 := (Transfer.Prog.rep_read _ _ _ _ _
                                                          (Transfer.doneClose _ _ q114) _ q80 :); have q116 := (@Transfer.Prog.models_push q66.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure (chip z p))
                                                          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (chip z p)) (cloud z p) (fun i => ⟨PUnit.unit, Atlas.Chip (q50 (q54.run (q66.run i)) (q56
                                                          (q66.run i)))⟩) (fun i => Atlas.measure (q50 (q54.run (q66.run i)) (q56 (q66.run i)))) q82 q115 :); have q117 := (Transfer.Prog.rep_read _ _ _ _ _ (@mass._proof_1 (chip z p)
                                                          (cloud z p)) _ q116 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ (mass (cloud z p)) _ (fun i => FMeasure.mass (Atlas.measure (q50 (q54.run (q66.run i)) (q56
                                                          (q66.run i))))) q74 q117 :); have q119 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q118 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ 1 _ (fun i =>
                                                          1) (@Transfer.Prog.models_empty q66.stage) (@Transfer.tr_std q66.stage ℝ 1) :); have q155 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _
                                                          (fun i => q2 (q4.run (q6.run (q9.run (q13.run (q17.run (q22.run (q27.run (q33.run (q38.run (q40.run (q49.run (q54.run (q66.run i)))))))))))))) q69 (@Rep.reidx _ _ _ _ _
                                                          (Rep.reidx q58 q54) q66) :); have q156 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q15 (q17.run (q22.run (q27.run (q33.run (q38.run (q40.run (q49.run
                                                          (q54.run (q66.run i)))))))))) q155 q77 :); have q157 := (Rep.reidx (@Rep.reidx _ q26 _ _ _ (@Rep.reidx _ q26 _ _ _ (Rep.reidx q46 q40) q49) q54) q66 :);
                                                          have q158 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ z.bar _ (fun i => q24 (q27.run (q33.run (q38.run (q40.run (q49.run (q54.run (q66.run i)))))))) q156 q157 :);
                                                          have q159 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) q52 _ q53 _ (fun i => q50 (q54.run (q66.run i))) q158 (@Rep.reidx _ q52 _ q53 _
                                                          (@Rep.reidx _ q52 _ q53 q50 q51 q54) q66) :); have q160 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q154) _ q159 :); have q161 := (Transfer.Prog.models_push _
                                                          (fun ρ => ℝ) q26 _ (dust z p) _ (fun i => Mesh.err (q50 (q54.run (q66.run i)) (q56 (q66.run i))).g) q122 q160 :); have q162 := (Transfer.Prog.rep_read _ _ _ _ _
                                                          (@instAddHy._proof_1 ℝ Real.instAdd 1 (dust z p)) _ q161 :); have q163 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ q120 _ (fun i => 1 + Mesh.err (q50 (q54.run (q66.run i))
                                                          (q56 (q66.run i))).g) (@Transfer.Prog.models_empty q66.stage) q162 :); have q164 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ (HPrime.log p) _ (fun i => Real.log (Nat.cast (q56
                                                          (q66.run i)).val)) q163 q73 :); have q165 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ (mass (cloud z p)) _ (fun i => FMeasure.mass (Atlas.measure (q50 (q54.run (q66.run i))
                                                          (q56 (q66.run i))))) (@Transfer.Prog.models_empty q66.stage) q117 :); have q166 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ (q120 * HPrime.log p) _ (fun i => (1 + Mesh.err
                                                          (q50 (q54.run (q66.run i)) (q56 (q66.run i))).g) * Real.log (Nat.cast (q56 (q66.run i)).val)) q165 (Transfer.Prog.rep_read _ _ _ _ _ q121 _ q164) :);
                                                          have q167 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q166 :);
                                                          have q173 : (∀ (q168 : ShelfModel.Sample), let a₀ := q50 (q54.run (q66.run q168)) (q56 (q66.run q168)); let this := q34 (q38.run (q40.run (q49.run (q54.run (q66.run q168)))));
                                                            let this := q39 (q40.run (q49.run (q54.run (q66.run q168)))); let this := Fintype.ofFinite (q11 (q13.run (q17.run (q22.run (q27.run (q33.run (q38.run (q40.run (q49.run (q54.run
                                                            (q66.run q168))))))))))); let this := q41 (q49.run (q54.run (q66.run q168))); Real.log (Nat.cast (q56 (q66.run q168)).val) ≤ FMeasure.mass (Atlas.measure (q50 (q54.run
                                                            (q66.run q168)) (q56 (q66.run q168)))) ∧ FMeasure.mass (Atlas.measure (q50 (q54.run (q66.run q168)) (q56 (q66.run q168)))) ≤ (1 + Mesh.err (q50 (q54.run (q66.run q168)) (q56
                                                            (q66.run q168))).g) * Real.log (Nat.cast (q56 (q66.run q168)).val)) := (fun (q168 : ShelfModel.Sample) => let q169 := (q49.run (q54.run (q66.run q168)) :); let q170 := (q38.run
                                                          (q40.run q169) :); let q171 := (q27.run (q33.run q170) :); (@q0 _ (q7 (q9.run (q13.run (q17.run (q22.run q171))))) _ _ (q23 q171) (q24 q171) (q34 q170) (q39 (q40.run q169))
                                                          (q41 q169) (q50 (q54.run (q66.run q168))) (q56 (q66.run q168)) :) :); have q174 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q119 q167) q173 :);
                                                          (Transfer.doneBase q66.stage _ q174 :) :); (Transfer.dischargeProof _ _ _ rfl _ q65 q175 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                          (@Transfer.tr_std q54.stage Type Nat.Primes) q176 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ q52 _ q53 q53 q50 q50 q51 q51) q178 :) :);
                                                          (Transfer.discharge _ _ q52 _ _ q48 q180 :) :); (Transfer.dischargeProof _ _ _ (Settings.nonempty z.toSettings) _ (@Transfer.tr_nonempty _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx
                                                          (Rep.reidx q35 q27) q33) q38)) q181 :) :); (Transfer.dischargeProof _ _ _ (Settings.finite z.toSettings) _ (Transfer.tr_fact (IsHFinite z.L) _ q37) q183 :) :);
                                                          (Transfer.dischargeProof _ _ _ (Ambient.complex z.toAmbient) _ q32 q185 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q25 q25) q187 :) :);
                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22.stage Type ℝ) q189 :) :); (Transfer.dischargeProof _ _ _ (Settings.n_pos z.toSettings) _ q21 q191 :) :);
                                                          (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q16 q16) q193 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13.stage Type ℕ) q195 :) :);
                                                          (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q12 q12) q197 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage (Type 1) Type) q199 :) :);
                                                          (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q7 q7 q8 q8) q201 :) :); (Transfer.discharge _ _ (NF.kits z.k) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                                                          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q4))) q203 :) :); (Transfer.dischargeProof _ _ _ rfl _
                                                          (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q205 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q207 :)
                                                        exact Transfer.doneClose _ _ q209); clear p mass_cloud hp; intro fld kit L n hn bar _ _ _ maps p a₀ _ _ _ _); exact a₀.mass_est
  rw [add_mul] at k
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := z.toSettings
   let q3 := Scale.v q2.G
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q2.bar q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q8 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q9 := Tropic.Step.cmp_link q5 (Scale.v q2.r) q2.bar q6 (And.left q8) (Tropic.Step.cmp_z _ _ _ _ q7)
   let q10 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v q2.u) (Scale.v q2.r)) (Scale.v q2.h)) (Scale.v q2.sharp)
   have q11 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q10)
   have q12 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q11)
   let q13 : (Hy ℝ) := hnatCast q2.n
   let q14 := mass (cloud z p) - HPrime.log p
   let q15 := dust z p
   let q16 := Tropic.Op.sub q5 (HPrime.log p) (mass (cloud z p))
   have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q18 := Tropic.Op.inv q5 2
   let q19 : (Tropic.Basis q5) := { base := 35, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 q3) (Tropic.fork q5 1 (fun h => q6) fun h => q3)) (Tropic.fork q5 3 (fun h =>
                                      q2.bar) (Tropic.fork q5 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5 (Scale.v q2.h)))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => hnatCast q2.T ^ 4) (Tropic.fork q5 7 (fun h => q13)
                                      fun h => q14)) (Tropic.fork q5 9 (fun h => q15) (Tropic.fork q5 10 (fun h => HPrime.log p) fun h => q15 * HPrime.log p)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q13⁻¹)
     (Tropic.fork q5 13 (fun h => hnatCast q2.T) fun h => q16)) (Tropic.fork q5 15 (fun h => 1 / 2) (Tropic.fork q5 16 (fun h => q18) fun h => Tropic.Op.sub q5 (1 / 2) (HPrime.log p)))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h =>
     Tropic.Op.sub q5 q15 (hexp (-q13))) (Tropic.fork q5 19 (fun h => hexp (-q13)) fun h => Tropic.Op.sub q5 (hexp (-q13)) q13⁻¹)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => mass (cloud z p)) fun h => 1 * HPrime.log p)
     (Tropic.fork q5 23 (fun h => 1 * HPrime.log p + q15 * HPrime.log p) fun h => Tropic.Op.sub q5 (mass (cloud z p)) (1 * HPrime.log p + q15 * HPrime.log p))))) }
   have q20 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 3 q2.bar 35 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q6 35 rfl rfl) (And.left q8) (Tropic.Step.cmp_z _ _ _ _ q7) q12
   have q21 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 1 _ 35 rfl rfl) _ _ (@Tropic.spot_intro _ _ 3 _ 35 rfl rfl) q7 q9 _ q20 (@Tropic.checked q5 q19 _ 35 rfl rfl)
   have q22 := Tropic.spot_intro q5 q19 4 (Scale.v q2.h) 35 rfl rfl
   have q23 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q19 1 q6 35 rfl rfl)
   have q24 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q19 5 _ 35 rfl rfl) (@Tropic.Mag.rightMark q5 q10 _ _ q11)
   have q25 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.r) (Scale.v q2.h) q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q8))
   let q26 := Tropic.Step.two q5
   have q27 := Tropic.Mag.weak _ _ _ q26 _ _ q22 _ _ (@Tropic.spot_intro q5 q19 5 _ 35 rfl rfl) (Tropic.Step.cost_lb q5 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Mag.twoMark q5 q10)
   have q28 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q10 _ q23) _ (Tropic.Mag.plus _ _ _ _ q24 _ q27)
   have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 1 q6 35 rfl rfl) _ _ q22 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q8))) q9 _ q28 (@Tropic.checked q5 q19 _ 35 rfl rfl)
   have q30 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q23)
   have q32 := Tropic.Mag.ofUnit _ _ q26 _ (Tropic.Mag.negUnit _ _ _ q23)
   have q33 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.h) q3 q6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q8))
   have q34 := Tropic.Step.cmp_link _ q26 _ _ (Tropic.Step.cost_lb q5 q3) (Tropic.Step.cmp_z _ _ _ _ q33)
   have q40 := @Iff.mp _ (¬Tropic.Cmp q5 q26 q3 q6) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
   have q41 := Tropic.checked q5 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))))) 35 rfl rfl
   have q43 := fun (q31 : Tropic.Cmp q5 q26 (Tropic.Step.cost q5 q3) q6) => have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 q19 0 _ 35 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q6 35 rfl rfl) q31 q34
     (Tropic.Mag.rootMark q5 q26) :); have q36 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 q19 0 _ 35 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q32 _ q35) (@Tropic.checked q5 q19 _ 35 rfl rfl) :);
     have q37 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q19 0 _ 35 rfl rfl) q36 :); have q38 := (Tropic.Mag.plus _ _ _ _ q37 _ (@Tropic.Mag.weak q5 q19 q26 q26 q3 _ (Tropic.spot_intro q5 q19 2 q3 35 rfl rfl) _ _
     (@Tropic.spot_intro q5 q19 0 _ 35 rfl rfl) (Tropic.Step.cost_lb q5 q3) (Tropic.Step.cmp_z _ _ _ _ q33) (Tropic.Mag.rootMark q5 q26)) :); have q39 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q26 _ q23) _ q38 :);
     have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 1 q6 35 rfl rfl) _ _ (Tropic.spot_intro q5 q19 2 q3 35 rfl rfl) q40 q9 _ q39 q41 :); (Tropic.Mag.finish _ _ q42 :)
   have q44 := Tropic.Mag.weak _ _ _ q26 _ _ (@Tropic.spot_intro q5 q19 0 _ 35 rfl rfl) _ _ (Tropic.spot_intro q5 q19 2 q3 35 rfl rfl) (Tropic.Step.cost_ub _ _ q43) q34 (Tropic.Mag.twoMark q5 q10)
   have q45 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 2 q3 35 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q6 35 rfl rfl) (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q33) (@Tropic.Mag.rightMark q5 q10 _ _
     (Tropic.Mag.rootMark q5 q10))
   have q46 := Tropic.Mag.plus _ _ _ _ q30 _ (Tropic.Mag.plus _ _ _ _ q44 _ q45)
   have q47 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 q19 0 _ 35 rfl rfl) _ q46 (@Tropic.checked q5 q19 _ 35 rfl rfl)
   have q48 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q19 0 _ 35 rfl rfl) q47
   have q49 := Tropic.Mag.plus _ _ _ _ q48 _ (@Tropic.Mag.weak q5 q19 q10 q26 q3 _ (Tropic.spot_intro q5 q19 2 q3 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 0 _ 35 rfl rfl) (Tropic.Step.cost_lb q5 q3) (Tropic.Step.cmp_z _ _ _ _ q33)
     (Tropic.Mag.twoMark q5 q10))
   have q50 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q10 _ q23) _ q49
   have q51 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 1 q6 35 rfl rfl) _ _ (Tropic.spot_intro q5 q19 2 q3 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q8))) q9 _ q50 q41
   have q52 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q21 q29) q51
   have q54 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.sharp) (hnatCast q2.T) q6) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q2))
   have q56 := fun (q53 : (Tropic.Good q5 false false (hnatCast q2.T ^ 4) :)) => have q55 := (@Iff.mp (Tropic.Good q5 false false (hnatCast q2.T ^ 4) :) (Tropic.Good q5 false false (hnatCast q2.T))
     (@Tropic.Step.pow_zero_link q5 _ _ 3 rfl) q53 :); (Tropic.Step.cmp_z _ _ _ _ q54 q55 :)
   have q57 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q10 _ q23) 4
   have q61 := Tropic.spot_intro q5 q19 10 (HPrime.log p) 35 rfl rfl
   have q62 := Tropic.spot_intro q5 q19 11 (q15 * HPrime.log p) 35 rfl rfl
   have q65 := fun (q63 : Tropic.Good q5 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q5 true true q15) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q15) (@And.left _ _ (@dust_fine qi1 z p)) (Tropic.Step.of_zero q5 q15 true q63)
   have q67 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q5 q6 2) (Tropic.Op.oneRow q5)
   have q68 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q19 15 (1 / 2) 35 rfl rfl) _ _ (Tropic.spot_intro q5 q19 16 q18 35 rfl rfl) _ _ q67
   have q69 := Tropic.Lin.rzPlus _ _ _ q68 _ (@Tropic.Lin.radd q5 q19 _ _ (@Tropic.spot_intro q5 q19 17 _ 35 rfl rfl) _ _ q61 _ _ (Tropic.spot_intro q5 q19 15 (1 / 2) 35 rfl rfl) (@Tropic.Op.subRow q5 _ _))
   have q70 := Tropic.spot_intro q5 q19 17 (Tropic.Op.sub q5 (1 / 2) (HPrime.log p)) 35 rfl rfl
   have q71 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q5 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
   have q74 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q5 2)
   have q76 := fun (q66 : ¬Tropic.Promo q5 true q18 (HPrime.log p)) => have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q61 q66) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q70 q71) :); have q73 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q69) _ q72 :);
     (Tropic.Lin.finish q5 q19 true q18 true (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.spot_intro q5 q19 16 q18 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 15)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 16)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 17)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 35 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))))) q73 0 (@Tropic.checked q5 q19 _ 35 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q74) :)
   have q77 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q76)
   have q80 := fun (q78 : Tropic.Good q5 false false q18) => Tropic.Op.scalePos _ _ _ _ q74 (Tropic.Step.of_zero _ _ true q78)
   have q81 := Tropic.Step.prod_nz q5 q15 (HPrime.log p) (q15 * HPrime.log p) rfl q65 (Tropic.Step.cmp_link _ q26 _ _ q77 q80)
   have q82 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q19 9 q15 35 rfl rfl) _ _ q61 _ _ q62 rfl q81
   have q83 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q11)
   have q84 := Tropic.Mag.weak _ _ _ _ _ _ q61 _ _ (Tropic.spot_intro q5 q19 1 q6 35 rfl rfl) (Tropic.Op.impApp _ _ (Settings.on_p q2 p) hp) (Tropic.Step.cmp_link _ q26 _ _ q77 q80) q83
   have q85 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.sharp) q13 (hnatCast q2.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q2))
   have q86 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q5 q19 7 q13 35 rfl rfl) _ _ (Tropic.spot_intro q5 q19 12 (q13⁻¹) 35 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q85)
   have q87 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q86)
   have q88 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q10 _ q82) _ (Tropic.Mag.plus _ _ _ _ q84 _ q87)
   have q90 := Tropic.Mag.ofUnit _ _ q10 _ (@Tropic.Mag.negUnit q5 q19 _ (@Tropic.Mag.ofPow q5 q19 _ _ (@Tropic.spot_intro q5 q19 13 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 6 _ 35 rfl rfl) 4 rfl (@Tropic.Step.cmp_z q5 _ _ q6 q54)))
   have q91 := Tropic.Mag.plus _ _ _ _ q90 _ (@Tropic.Mag.times q5 q19 q10 _ (@Tropic.Mag.strong q5 q19 q10 _ q6 _ (Tropic.spot_intro q5 q19 1 q6 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 13 _ 35 rfl rfl) q54 q9) 4)
   have q93 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzPlus q5 q19 _ (@Tropic.Lin.radd q5 q19 _ _ (@Tropic.spot_intro q5 q19 18 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 19 _ 35 rfl rfl) q15 _
     (Tropic.spot_intro q5 q19 9 q15 35 rfl rfl) (@Tropic.Op.subRow q5 q15 _)) _ (@Tropic.Lin.radd q5 q19 _ _ (@Tropic.spot_intro q5 q19 20 _ 35 rfl rfl) _ _ (Tropic.spot_intro q5 q19 12 (q13⁻¹) 35 rfl rfl) _ _
     (@Tropic.spot_intro q5 q19 19 _ 35 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
   have q94 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q15 (hexp (-q13)))) (@Tropic.Op.leSub q5 q15 _) (@And.left _ _ (@And.right _ _ (@dust_fine qi1 z p)))
   have q95 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q5 q19 18 _ 35 rfl rfl) q94
   have q96 := Tropic.Lin.plus _ _ _ _ _ q93 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))) q95
   have q98 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (hexp (-q13)) q13⁻¹)) (@Tropic.Op.leSub q5 _ _) (@And.right _ _ (@And.right _ _ (@dust_fine qi1 z p)))
   have q99 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q5 q19 20 _ 35 rfl rfl) q98
   have q102 := fun (q92 : ¬Tropic.Cmp q5 q26 q15 q13⁻¹) => have q97 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q19 12 (q13⁻¹) 35 rfl rfl) q92 :); have q100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 12))) q97 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 20))) q99 :);
     (Tropic.Lin.finish q5 q19 true q15 true (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.spot_intro q5 q19 9 q15 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 35 18)) (Tropic.Pack.spot (Nat.pow 35 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 20)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 35 19))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 20)))))
        (Tropic.Lin.plus _ _ _ _ _ q96 _ q100) 0 (@Tropic.checked q5 q19 _ 35 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q15) (@And.left _ _ (@dust_fine qi1 z p))) :)
   have q103 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 9 q15 35 rfl rfl) _ _ (Tropic.spot_intro q5 q19 12 (q13⁻¹) 35 rfl rfl) (Classical.byContradiction q102) q65 (Tropic.Mag.twoMark q5 q10)
   have q105 := Tropic.spot_intro q5 q19 21 (mass (cloud z p)) 35 rfl rfl
   have q106 := Tropic.Op.subRow q5 (HPrime.log p) (mass (cloud z p))
   have q107 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q19 14 q16 35 rfl rfl) _ _ q105 _ _ q61 q106
   have q108 := Tropic.Lin.rzPlus _ _ _ q107 _ (@Tropic.Lin.rzNeg q5 q19 _ (@Tropic.Lin.rscale q5 q19 _ _ (@Tropic.spot_intro q5 q19 22 _ 35 rfl rfl) _ _ q61 1 1 (@Tropic.Op.scaleMul q5 q6 _ _ 1 1 rfl (Tropic.Op.oneRow q5))))
   have q109 := Tropic.Lin.rzPlus _ _ _ q108 _ (@Tropic.Lin.rzPlus q5 q19 _ (@Tropic.Lin.radd q5 q19 _ _ (@Tropic.spot_intro q5 q19 22 _ 35 rfl rfl) _ _ q62 _ _ (@Tropic.spot_intro q5 q19 23 _ 35 rfl rfl) rfl) _ (@Tropic.Lin.radd q5 q19 _ _
     (@Tropic.spot_intro q5 q19 24 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 23 _ 35 rfl rfl) _ _ q105 (@Tropic.Op.subRow q5 _ _)))
   have q110 := Tropic.spot_intro q5 q19 24 (Tropic.Op.sub q5 (mass (cloud z p)) (1 * HPrime.log p + q15 * HPrime.log p)) 35 rfl rfl
   have q111 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (mass (cloud z p)) (1 * HPrime.log p + q15 * HPrime.log p))) (@Tropic.Op.leSub q5 _ _) k
   have q116 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q19 _ (@Tropic.Lin.radd q5 q19 q14 _ (Tropic.spot_intro q5 q19 8 q14 35 rfl rfl) _ _ q61 _ _ q105 (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.rzNeg q5 q19 _ q107)
   have q134 := fun (q1 : ¬AlmostEq q3 (mass (cloud z p)) (HPrime.log p)) => have q59 := (fun (q58 : ¬Tropic.Cmp q5 q3 q6 q14) => q1 (@Iff.mpr _ _ (@Iff.refl _) q58) :); have q60 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q19 1 q6 35 rfl rfl) _ _ (Tropic.spot_intro q5 q19 8 q14 35 rfl rfl) (Classical.byContradiction q59) q9 q47 :); have q89 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q57 _ q60) _ q88 :);
     have q119 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q59) q9 :); have q121 := (fun (q115 : ¬Tropic.Cmp q5 q26 q14 q16) => have q117 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q5 q19 14 q16 35 rfl rfl) q115 :); have q118 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q14 _ q116) (Tropic.Pack.spot (Nat.pow 35 14)) q117 :); (Tropic.Lin.finish q5 q19 false q14 true
     (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.spot_intro q5 q19 8 q14 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.spot
     (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 21))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 10)))))) (Tropic.Pack.spot (Nat.pow 35 14))) q118 0 (@Tropic.checked q5 q19 _ 35 rfl rfl) q119 :) :); have q124 := (fun (q114 : Tropic.Good q5 true false q16) => have q122 := (Tropic.Step.sign_zero _ _ q114 (@Iff.mp _ _
     (@Tropic.Op.leSub q5 _ _) h) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q121) q119 q122 :) :); have q126 := (fun (q104 : ¬Tropic.Cmp q5 q26 q16 (q15 * HPrime.log p)) => have q112 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q62 q104) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 24))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q110 q111) :);
     have q113 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q109) _ q112 :); (Tropic.Lin.finish q5 q19 true q16 false (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.spot_intro q5 q19 14 q16 35 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 10)) 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 22))
     (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 23)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 24)) (Tropic.Pack.spot (Nat.pow 35 23))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 21)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 24))))) q113 0 (@Tropic.checked q5 q19 _ 35 rfl rfl) q124 :) :);
     have q127 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q121) q119 :); have q128 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 14 q16 35 rfl rfl) _ _ q62 (Classical.byContradiction q126) q127
     (Tropic.Mag.twoMark q5 q10) :); have q129 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 8 q14 35 rfl rfl) _ _ (Tropic.spot_intro q5 q19 14 q16 35 rfl rfl) (Classical.byContradiction q121) q119
     (Tropic.Mag.twoMark q5 q10) :); have q130 := (Tropic.Mag.plus _ _ _ _ q103 _ (Tropic.Mag.plus _ _ _ _ q128 _ q129) :); have q131 := (Tropic.Mag.plus _ _ _ _ q89 _ (Tropic.Mag.plus _ _ _ _ q91 _ q130) :);
     have q132 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 q19 6 _ 35 rfl rfl) _ _ (Tropic.spot_intro q5 q19 7 q13 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.bounds q2))) q56 _ q131
     (@Tropic.checked q5 q19 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q52 q132) :)
   exact Classical.byContradiction q134)

lemma mod_cloud (hp : z.Has p) : z.G.ModMass (z.cloud p) :=
  ⟨by (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1
       let q2 := z.toSettings
       let q3 := mass (cloud z p)
       have q4 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
       let q7 := Tropic.Step.one q6
       have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q2.bar q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
       have q9 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q2.bar q7 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8)
       let q11 := Tropic.Step.two q6
       let q12 := Scale.v q2.G
       have q13 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => q3 - HPrime.log p) fun h => HPrime.log p)) (Tropic.fork q6 5
         (Tropic.fork q6 4 (fun h => q2.bar) fun h => Scale.v q2.h) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 7 (fun h => q12) fun h => Tropic.Step.cost q6 q12))) }) 2 (q3 - HPrime.log p) 7 rfl rfl
       have q14 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => q3 - HPrime.log p) fun h => HPrime.log p)) (Tropic.fork q6 5
         (Tropic.fork q6 4 (fun h => q2.bar) fun h => Scale.v q2.h) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 7 (fun h => q12) fun h => Tropic.Step.cost q6 q12))) }) 3 (HPrime.log p) 7 rfl rfl
       have q15 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => q3 - HPrime.log p) fun h => HPrime.log p)) (Tropic.fork q6 5
         (Tropic.fork q6 4 (fun h => q2.bar) fun h => Scale.v q2.h) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 7 (fun h => q12) fun h => Tropic.Step.cost q6 q12))) }) 1 q3 7 rfl rfl
       have q16 := Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 (Tropic.Op.subRow q6 q3 (HPrime.log p))
       have q17 := Tropic.Lin.ofZero _ _ false q3 _ (Tropic.Lin.rzNeg _ _ _ q16)
       have q20 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q12 (Scale.v q2.u)) (Scale.v q2.r)) (Scale.v q2.h))
       have q21 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q20)
       have q25 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => q3 - HPrime.log p) fun h => HPrime.log p)) (Tropic.fork q6 5
         (Tropic.fork q6 4 (fun h => q2.bar) fun h => Scale.v q2.h) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 7 (fun h => q12) fun h => Tropic.Step.cost q6 q12))) }) 0 q7 7 rfl rfl
       have q26 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => q3 - HPrime.log p) fun h => HPrime.log p)) (Tropic.fork q6 5
         (Tropic.fork q6 4 (fun h => q2.bar) fun h => Scale.v q2.h) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 7 (fun h => q12) fun h => Tropic.Step.cost q6 q12))) }) 4 q2.bar 7 rfl rfl
       have q27 := Tropic.Mag.weak _ _ _ _ _ _ q26 _ _ q25 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.rightMark q6 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q20))
       have q28 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => q3 - HPrime.log p) fun h => HPrime.log p)) (Tropic.fork q6 5
         (Tropic.fork q6 4 (fun h => q2.bar) fun h => Scale.v q2.h) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 7 (fun h => q12) fun h => Tropic.Step.cost q6 q12))) }) (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))))) 7 rfl rfl
       have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ q26 q8 q9 _ q27 q28
       have q30 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.r) (Scale.v q2.h) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q4))
       have q31 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => q3 - HPrime.log p) fun h => HPrime.log p)) (Tropic.fork q6 5
         (Tropic.fork q6 4 (fun h => q2.bar) fun h => Scale.v q2.h) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 7 (fun h => q12) fun h => Tropic.Step.cost q6 q12))) }) 5 (Scale.v q2.h) 7 rfl rfl
       have q32 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => q3 - HPrime.log p) fun h => HPrime.log p)) (Tropic.fork q6 5
         (Tropic.fork q6 4 (fun h => q2.bar) fun h => Scale.v q2.h) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 7 (fun h => q12) fun h => Tropic.Step.cost q6 q12))) }) 6 (Tropic.Step.cost q6
         (Scale.v q2.h)) 7 rfl rfl
       have q33 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q12 (Scale.v q2.u)) (Scale.v q2.r)) (Scale.v q2.h))
       have q34 := Tropic.Mag.weak _ _ _ q11 _ _ q31 _ _ q32 (Tropic.Step.cost_lb q6 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q30) q33
       have q35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 6 _ 7 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q20)) _ q34
       have q36 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q25)) _ q35
       have q37 := Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ (@Tropic.spot_intro q6 _ 5 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q4))) q9 _ q36 (@Tropic.checked q6 _ _ 7 rfl rfl)
       have q39 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.h) q12 q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q4))
       have q40 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => q3 - HPrime.log p) fun h => HPrime.log p)) (Tropic.fork q6 5
         (Tropic.fork q6 4 (fun h => q2.bar) fun h => Scale.v q2.h) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 7 (fun h => q12) fun h => Tropic.Step.cost q6 q12))) }) 7 q12 7 rfl rfl
       have q41 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => q3 - HPrime.log p) fun h => HPrime.log p)) (Tropic.fork q6 5
         (Tropic.fork q6 4 (fun h => q2.bar) fun h => Scale.v q2.h) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 7 (fun h => q12) fun h => Tropic.Step.cost q6 q12))) }) 8
         (Tropic.Step.cost q6 q12) 7 rfl rfl
       have q42 := Tropic.Mag.weak _ _ _ q11 _ _ q40 _ _ q41 (Tropic.Step.cost_lb q6 q12) (Tropic.Step.cmp_z _ _ _ _ q39) q33
       have q43 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ q12 _ (@Tropic.spot_intro q6 _ 8 _ 7 rfl rfl) (@Tropic.Mag.leftMark q6 _ q12 _ q21)) _ q42
       have q44 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q25)) _ q43
       have q45 := Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ (@Tropic.spot_intro q6 _ 7 q12 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q4))) q9 _ q44 (@Tropic.checked q6 _ _ 7 rfl rfl)
       have q52 := @Iff.mp _ (¬Tropic.Cmp q6 q12 q7 (q3 - HPrime.log p)) (@Iff.refl _) (@mass_cloud qi1 _ _ hp)
       have q55 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => q3 - HPrime.log p) fun h => HPrime.log p)) (Tropic.fork q6 5
         (Tropic.fork q6 4 (fun h => q2.bar) fun h => Scale.v q2.h) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 7 (fun h => q12) fun h => Tropic.Step.cost q6 q12))) }) (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
       have q57 := fun (q1 : ¬Scale.Mod q2.G q3) => have q47 := (fun (q18 : Tropic.Cmp q6 q11 q3 (HPrime.log p)) => have q19 := (Tropic.Step.cmp_link _ _ _ _ q18 (Tropic.Step.cmp_z q6 q12 q3 q7 q1) :);
         have q22 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ (@Tropic.spot_intro q6 _ 0 q7 7 rfl rfl) (Tropic.Op.impApp _ _ (Settings.on_p q2 p) hp) q19 (Tropic.Mag.rightMark _ _ _ _ q21) :); have q23 := (Tropic.Mag.plus _ _ _ _ q22 _
         (@Tropic.Mag.weak q6 _ _ q11 q3 _ q15 _ _ q14 q18 (Tropic.Step.cmp_z q6 q12 q3 q7 q1) (@Tropic.Mag.twoMark q6 _)) :); have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q7 7 rfl rfl) _ _ q15 q1 q9 _ q23
         (@Tropic.checked q6 _ _ 7 rfl rfl) :); have q38 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q24 q29) q37 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q38 q45) :) :); have q50 := (fun
         (q10 : ¬Tropic.Cmp q6 q11 q3 (q3 - HPrime.log p)) => have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q14 q47) (Tropic.Pack.spot (Nat.pow 7 2))
         (Tropic.Lin.ofSmall _ _ false _ false _ _ q13 q10) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q17 _ q48) 0 (@Tropic.checked q6 _ _ 7 rfl rfl)
         (Tropic.Step.cmp_z q6 q12 q3 q7 q1) :) :); have q51 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q50) (Tropic.Step.cmp_z q6 q12 q3 q7 q1) :); have q53 := (Tropic.Mag.strong _ _ q12 _ _ _ q13 _ _ q25 q52 q51 :);
         have q54 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.weak q6 _ q12 q11 q3 _ q15 _ _ q13 (Classical.byContradiction q50) (Tropic.Step.cmp_z q6 q12 q3 q7 q1) (@Tropic.Mag.twoMark q6 q12)) :);
         have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ q15 q1 q9 _ q54 q55 :); (Tropic.Mag.finish _ _ q56 :)
       exact Classical.byContradiction q57)⟩

end Params
end OAI.NumberTheory.RankCircuits.Square
