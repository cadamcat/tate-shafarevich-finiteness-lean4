-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality, wire/station signatures; mah_digit_le. -/
module

public import OAI.NumberTheory.RankCircuits.Rectangle.Fly
public import OAI.NumberTheory.RankCircuits.Rectangle.Tariff
public import OAI.NumberTheory.RankCircuits.Place.Basic
public import OAI.NumberTheory.RankCircuits.Pas.Mahler.Bounds

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false



namespace OAI.NumberTheory.RankCircuits

namespace HX.Hom

open NSA Growth
variable {G : Scale} {κ : Sig G} {C : HX G κ} {X : C.Obj} {f g : X ⟶ₕ X}

lemma Bijective.of_comp_outer (h : (f.comp g).Bijective) : f.Bijective := by
  apply Surjective.bijective _ le_rfl
  rw [surjective_iff]; intro y
  obtain ⟨x,hx⟩ := surjective_iff.mp h.2 y
  exact ⟨g x, by rwa [comp_apply] at hx⟩

lemma Bijective.of_comp_inner (h : (f.comp g).Bijective) : g.Bijective := by
  apply Injective.bijective _ le_rfl
  intro _ x y e
  apply h.1
  rw [comp_apply, comp_apply, e]

end HX.Hom

namespace Square.Plates
open NSA Growth HX Params
set_option synthInstance.maxSize 4096

def hdigit (p : HPrime) (n : ℕˢ) : ℕˢ := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Nat.Primes) × ℕ) (fun ρ => ℕ) (fun ρ => padicValNat (delta% (delta% ρ.1).2).val (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Nat.Primes) (fun ρ =>
  ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Nat.Primes) hPrimes Transfer.Prog.empty p) n) (fixed ℕ) (by
                                             (set_option backward.isDefEq.respectTransparency false in
                                              have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → Nat.Primes) (q3 : Rep q1 p q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ =>
                                                Nat.Primes) hPrimes _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                (fixed ℕ) _ n _ q4 q6 q5 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => padicValNat ρ.1.2.val ρ.2) _ (fixed ℕ) _ q7 (@Transfer.tr_std q1 Type ℕ) :);
                                                (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q11 :)
                                              exact Transfer.doneClose _ _ q13))

lemma split_digit (p : HPrime) {n : ℕˢ} (hn : 0 < n) :
    ∃ k : ℕˢ, p.nat ^ hdigit p n * k = n ∧ ¬p.nat ∣ k := by
  (suffices q0 : ∀ {x4 : ℕ}, (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) x4) → ∀ (x6 : Nat.Primes), @Exists ℕ (fun (k : ℕ) => @And (x6.val ^ padicValNat x6.val x4 * k = x4) (@Not (@Dvd.dvd ℕ
     (@semigroupDvd ℕ Nat.instMonoid.toSemigroup) x6.val k))) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q16 := @instPowHy._proof_1 ℕ ℕ NPow.toPow (HPrime.nat p) (hdigit p n)
      have q32 := fun (q20 : ShelfModel.Stage) => have q30 := (fun (q21 : ShelfModel.Sample → Nat.Primes) (q22 : Rep q20 p q21) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q21
        (@Transfer.Prog.models_empty q20) q22 :); have q28 := (fun (q23 : ShelfModel.Sample → ℕ) (q24 : Rep q20 n q23) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q23 q25 q24 :);
        have q27 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => padicValNat ρ.1.2.val ρ.2) _ (fixed ℕ) _ q26 (@Transfer.tr_std q20 Type ℕ) :); (Transfer.doneBase q20 _ q27 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q20 Type ℕ) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 Type Nat.Primes) q30 :)
      have q49 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q47 := (fun (q2 : ShelfModel.Sample → ℕ)
        (q3 : Rep q1 n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q46 := (fun (q7 : Reidx q1)
        (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q44 := (fun (q9 : ShelfModel.Sample → Nat.Primes) (q10 : Rep q7.stage p q9) => have q39 := (fun (q11 : NSA.Obj.El (fixed ℕ)) (q12 : Reidx q7.stage)
        (q13 : ShelfModel.Sample → ℕ) (q14 : Rep q12.stage q11 q13) => have q15 := (@instMulHy._proof_1 ℕ instMulNat (HPrime.nat p ^ hdigit p n) q11 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i =>
        q9 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q10 q12) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 p) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        (HPrime.nat p) _ (fun i => (q9 (q12.run i)).val) (@Transfer.Prog.models_empty q12.stage) q18 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _ q17
        (@Rep.reidx _ _ _ n _ (@Rep.reidx q1 _ _ n q2 q3 q7) q12)) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hdigit p n) _ (fun i => padicValNat (q9 (q12.run i)).val (q2 (q7.run (q12.run i)))) q19 q33 :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p ^ hdigit p n) _ (fun i => (q9 (q12.run i)).val ^ padicValNat (q9 (q12.run i)).val (q2 (q7.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q34) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ q13 q35 q14 :); have q37 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q36) (Rep.reidx
        (Rep.reidx q3 q7) q12) :); have q38 := (Transfer.tr_not _ _ (@Transfer.tr_rewrite _ _ _ (@internal_dvd ℕ _ _ q11) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ q11 _ q13 q19 q14))) :);
        (Transfer.tr_and _ _ _ _ q37 q38 :) :); have q40 := (Transfer.tr_ex _ _ (fun k => HPrime.nat p ^ hdigit p n * k = n ∧ ¬HPrime.nat p ∣ k) (fun i k => (q9 i).val ^ padicValNat (q9 i).val (q2 (q7.run i)) * k = q2
        (q7.run i) ∧ ¬(q9 i).val ∣ k) (@Transfer.tr_std q7.stage Type ℕ) q39 :); have q42 := (fun (q41 : ShelfModel.Sample) => q0 (q8 q41) (q9 q41) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q40 q42) :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type Nat.Primes) q44 :) :); (Transfer.dischargeProof _ _ _ hn _ q6 q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q47 :)
      exact Transfer.doneClose _ _ q49); clear p n hn; intro n hn p)
  obtain ⟨k,hk⟩ := (pow_padicValNat_dvd (p := p.val) (n := n))
  refine ⟨k,hk.symm, fun d => pow_succ_padicValNat_not_dvd (p := p.val) hn.ne' ?_⟩
  rw [pow_succ]
  exact dvd_trans (mul_dvd_mul_left _ d) (dvd_of_eq hk.symm)

variable {plain : Bool} (z : Plates plain)

lemma digit_inverse (p : HPrime) {n : ℕˢ} (hn : 0 < n) :
    ∃ A : z.mat, z.k.IntegralAt p A ∧
      z.natMat n * A = z.powMat p (hdigit p n) := by
  obtain ⟨k,hk,hu⟩ := split_digit p hn
  refine ⟨z.scalar (z.k.nn k)⁻¹, ?_, ?_⟩
  · (suffices q0 : ∀ (x9 : Nat.Primes), ∀ (x10 : ℕ), (@Not (@Dvd.dvd ℕ (@semigroupDvd ℕ Nat.instMonoid.toSemigroup) x9.val x10)) → ∀ (capture : StationField), ∀ (x13 : Type), ∀ (v : FinEmb capture.K x9), ∀ (i : x13), ∀ (j : x13), @LE.le ℝ _
       (@norm (Cp x9) _ (@DFunLike.coe (FinEmb capture.K x9) capture.K (fun x => Cp x9) _ v (@HSMul.hSMul capture.K (Matrix x13 x13 capture.K) (Matrix x13 x13 capture.K) _ ((Nat.cast x10)⁻¹) (@OfNat.ofNat (Matrix x13 x13 capture.K)
       (nat_lit 1) (@One.toOfNat1 (Matrix x13 x13 capture.K) (@Matrix.one x13 capture.K (fun a b => Classical.propDecidable (a = b)) _ _))) i j))) 1 from (by
        set_option backward.isDefEq.respectTransparency false in
        let q16 := z.toParams
        let q17 := q16.k
        let q20 := q16.L
        let q25 := NF.K q17
        let q26 := NF.nn q17 k
        let q27 := q26⁻¹
        let q35 := NF.mat q17 q20 q20
        let q38 := scalar q16 q27
        have q54 := fun (q1 : ShelfModel.Stage) => have q52 := (fun (q2 : ShelfModel.Sample → Nat.Primes) (q3 : Rep q1 p q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 p) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q2 i).val)
          (@Transfer.Prog.models_empty q1) q7 :); have q50 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 k q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q4 q8 q5 :); have q10 := (Transfer.Prog.tr_readProp _
          (fun ρ => ρ.1.2 ∣ ρ.2) _ _ q9 :); have q11 := (Transfer.tr_rewrite _ _ (@internal_dvd ℕ Nat.instMonoid (HPrime.nat p) k) _ q10 :); have q48 := (fun (q12 : Reidx q1) (q13 : ∀ (i : ShelfModel.Sample), ¬(q2 (q12.run i)).val ∣ q4
          (q12.run i)) => have q46 := (fun (q14 : ShelfModel.Sample → StationField) (q15 : Rep q12.stage q17 q14) => have q21 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q17 _ q14
          (@Transfer.Prog.models_empty q12.stage) q15 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q2 (q12.run i)) q21 (Rep.reidx q3 q12) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _
          (NF.nn._proof_1 q17 k) _ (@Transfer.Prog.models_push _ _ _ _ _ k _ _ q21 (@Rep.reidx q1 _ _ k q4 q5 q12)) :); have q29 := (@Transfer.Prog.models_push q12.stage ((_ : PUnit.{1}) × StationField) (fun ρ => ρ.2.K) q25
          (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty q17) q26 (fun i => ⟨PUnit.unit, q14 i⟩) (fun i => Nat.cast (q4 (q12.run i))) q21 q28 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _
          (NF.instInvElK._proof_1 q17 q26) _ q29 :); have q44 := (fun (q18 : ShelfModel.Sample → Type) (q19 : Rep q12.stage q20 q18) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ q20 _ q18 q22 q19 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ q18 q23 q19 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ q20 _ q18 q21 q19 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ q18 q31 q19 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K) q25 _ q27 _
          (fun i => (Nat.cast (q4 (q12.run i)))⁻¹) q32 q30 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElMat._proof_1 q17 q20) _ (@Transfer.Prog.models_push _ _ _ _ _ q17 _ q14 (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ q20 _ q18 (@Transfer.Prog.models_empty q12.stage) q19) q15) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) q35 _ 1 _ (fun (i : ShelfModel.Sample) => @OfNat.ofNat (Matrix
          (q18 i) (q18 i) (q14 i).K) (nat_lit 1) (@One.toOfNat1 (Matrix (q18 i) (q18 i) (q14 i).K) (@Matrix.one (q18 i) ((q14 i).K) (fun a b => Classical.propDecidable (a = b)) _ _))) q33 q34 :);
          have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instSMulElKMat._proof_1 q17 q20 q20 q27 1) _ q36 :); have q39 := (@Transfer.Prog.models_push q12.stage ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) × Type)
          (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.1.2.K) q35 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
          (fixed StationField) Transfer.Prog.empty q17) p) q20) q20) q38 (fun i => ⟨⟨⟨⟨PUnit.unit, q14 i⟩, q2 (q12.run i)⟩, q18 i⟩, q18 i⟩) (fun (i : ShelfModel.Sample) => @HSMul.hSMul ((q14 i).K) (Matrix (q18 i) (q18 i) (q14 i).K) (Matrix
          (q18 i) (q18 i) (q14 i).K) _ ((Nat.cast (q4 (q12.run i)))⁻¹) (@OfNat.ofNat (Matrix (q18 i) (q18 i) (q14 i).K) (nat_lit 1) (@One.toOfNat1 (Matrix (q18 i) (q18 i) (q14 i).K) (@Matrix.one (q18 i) ((q14 i).K) (fun a b =>
          Classical.propDecidable (a = b)) _ _)))) q24 q37 :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (v : FinEmb ρ.1.1.1.1.2.K ρ.1.1.1.2) (i : ρ.1.1.2) (j : ρ.1.2), ‖DFunLike.coe v (ρ.2 i j)‖ ≤ 1) _ _ q39 :); have q42 := (fun
          (q41 : ShelfModel.Sample) => q0 _ _ (q13 q41) (q14 q41) (q18 q41) :); have q43 := (Transfer.finish (NF.IntegralAt q17 p q38) _ q40 q42 :); (Transfer.doneBase q12.stage _ q43 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q12.stage (Type 1) Type) q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage (Type 1) StationField) q46 :) :); (Transfer.dischargeProof _ _ _ hu _ (Transfer.tr_not _ _ q11) q48 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q52 :)
        exact Transfer.doneClose _ _ q54); clear p k hk hu; intro p k hu capture capture)
    classical
    intro σ i j
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split
    · rw [mul_one, map_inv₀, map_natCast, norm_inv, cp_norm_nat_unit.mpr hu, inv_one]
    · simp
  · generalize hdigit p n = e at hk ⊢
    rw [powMat_ofNat, ← hk]
    have fin := z.finite
    (suffices q0 : ∀ (x12 : Nat.Primes), ∀ (x13 : ℕ), (@Not (@Dvd.dvd ℕ (@semigroupDvd ℕ Nat.instMonoid.toSemigroup) x12.val x13)) → ∀ (capture : Type), (Finite capture) → ∀ (x17 : StationField), ∀ (x18 : Finite capture), ∀ (x19 : ℕ), @Eq
       (Matrix capture capture x17.K) (@HMul.hMul (Matrix capture capture x17.K) (Matrix capture capture x17.K) (Matrix capture capture x17.K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid capture capture capture x17.K
       (@Fintype.ofFinite capture (@NF.instHMulElMatOfHFinite._proof_3 (@Sigma.mk ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun ρ =>
       Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (@Sigma.mk ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K)
       (⟨⟨⟨⟨⟨PUnit.unit, capture⟩, capture⟩, x17⟩, capture⟩, x18⟩) (@HSMul.hSMul x17.K (Matrix capture capture x17.K) (Matrix capture capture x17.K) _ (Nat.cast (x12.val ^ x19 * x13)) (@OfNat.ofNat (Matrix capture capture x17.K) (nat_lit 1)
       (@One.toOfNat1 (Matrix capture capture x17.K) (@Matrix.one capture x17.K (fun a b => Classical.propDecidable (a = b)) _ _))))) (@HSMul.hSMul x17.K (Matrix capture capture x17.K) (Matrix capture capture x17.K) _ ((Nat.cast x13)⁻¹)
       (@OfNat.ofNat (Matrix capture capture x17.K) (nat_lit 1) (@One.toOfNat1 (Matrix capture capture x17.K) (@Matrix.one capture x17.K (fun a b => Classical.propDecidable (a = b)) _ _))))))) _ _) (@HSMul.hSMul x17.K
       (Matrix capture capture x17.K) (Matrix capture capture x17.K) _ (Nat.cast (x12.val ^ x19 * x13)) (@OfNat.ofNat (Matrix capture capture x17.K) (nat_lit 1) (@One.toOfNat1 (Matrix capture capture x17.K) (@Matrix.one capture x17.K
       (fun a b => Classical.propDecidable (a = b)) _ _)))) (@HSMul.hSMul x17.K (Matrix capture capture x17.K) (Matrix capture capture x17.K) _ ((Nat.cast x13)⁻¹) (@OfNat.ofNat (Matrix capture capture x17.K) (nat_lit 1) (@One.toOfNat1
       (Matrix capture capture x17.K) (@Matrix.one capture x17.K (fun a b => Classical.propDecidable (a = b)) _ _))))) (@HSMul.hSMul x17.K (Matrix capture capture x17.K) (Matrix capture capture x17.K) _ (Nat.cast (x12.val ^ x19))
       (@OfNat.ofNat (Matrix capture capture x17.K) (nat_lit 1) (@One.toOfNat1 (Matrix capture capture x17.K) (@Matrix.one capture x17.K (fun a b => Classical.propDecidable (a = b)) _ _)))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q16 := z.toParams
        let q17 := q16.L
        let q23 := q16.k
        let q29 := HPrime.nat p ^ e
        let q30 := q29 * k
        let q31 := natMat q16 q30
        let q32 := NF.K q23
        let q33 := NF.nn q23 k
        let q34 := q33⁻¹
        let q35 := scalar q16 q34
        have q36 := @NF.instHMulElMatOfHFinite._proof_2 q23 q17 _ q17 (Settings.finite q16.toSettings) q31 q35
        let q42 := NF.nn q23 q30
        have q46 := @instPowHy._proof_1 ℕ ℕ NPow.toPow (HPrime.nat p) e
        let q58 := NF.mat q23 q17 q17
        have q61 := Settings.finite q16.toSettings
        let q70 := NF.nn q23 q29
        have q95 := fun (q1 : ShelfModel.Stage) => have q93 := (fun (q2 : ShelfModel.Sample → Nat.Primes) (q3 : Rep q1 p q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 p) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q2 i).val)
          (@Transfer.Prog.models_empty q1) q7 :); have q91 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 k q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q4 q8 q5 :); have q10 := (Transfer.Prog.tr_readProp _
          (fun ρ => ρ.1.2 ∣ ρ.2) _ _ q9 :); have q11 := (Transfer.tr_rewrite _ _ (@internal_dvd ℕ Nat.instMonoid (HPrime.nat p) k) _ q10 :); have q89 := (fun (q12 : Reidx q1) (q13 : ∀ (i : ShelfModel.Sample), ¬(q2 (q12.run i)).val ∣ q4
          (q12.run i)) => have q87 := (fun (q14 : ShelfModel.Sample → Type) (q15 : Rep q12.stage q17 q14) => have q18 := (Transfer.tr_fact (IsHFinite q17) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ q17 _ q14 (@Transfer.Prog.models_empty _) q15)) :); have q86 := (fun (q19 : Reidx q12.stage) (q20 : ∀ (i : ShelfModel.Sample), Finite (q14 (q19.run i))) => have q24 := (Transfer.tr_fact (IsHFinite q17) _
          (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q17 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ q14 q15 q19))) :); have q84 := (fun (q21 : ShelfModel.Sample → StationField)
          (q22 : Rep q19.stage q23 q21) => have q82 := (fun (q25 : Reidx q19.stage) (q26 : ∀ (i : ShelfModel.Sample), Finite (q14 (q19.run (q25.run i)))) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ q17 _ (fun i => q14 (q19.run (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q14 q15 q19) q25) :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) (GermKit.U.standard Type) _ q17 _ (fun i => q14 (q19.run (q25.run i))) q37 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q14 q15 q19) q25) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => StationField)
          (fixed StationField) _ q23 _ (fun i => q21 (q25.run i)) q38 (@Rep.reidx _ _ _ _ q21 q22 q25) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q17 _ (fun i => q14 (q19.run (q25.run i))) q39
          (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q14 q15 q19) q25) :); have q41 := (@Transfer.Prog.models_assumeProof q25.stage ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) _
          (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) (fixed StationField)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q17) q17) q23) q17)
          (Settings.finite q16.toSettings) (fun i => ⟨⟨⟨⟨PUnit.unit, q14 (q19.run (q25.run i))⟩, q14 (q19.run (q25.run i))⟩, q21 (q25.run i)⟩, q14 (q19.run (q25.run i))⟩) q26 q40 :); have q43 := (Transfer.Prog.models_push _ (fun ρ =>
          StationField) (fixed StationField) _ q23 _ (fun i => q21 (q25.run i)) (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx _ _ _ _ q21 q22 q25) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ q17 _ (fun i => q14 (q19.run (q25.run i))) q43 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q14 q15 q19) q25) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q17 _
          (fun i => q14 (q19.run (q25.run i))) q44 (Rep.reidx (@Rep.reidx _ _ _ _ q14 q15 q19) q25) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q2 (q12.run (q19.run (q25.run i))))
          (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q19) q25) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 p) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q2 (q12.run (q19.run (q25.run i)))).val) (@Transfer.Prog.models_empty q25.stage) q48 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElMat._proof_1 q23 q17) _
          (@Transfer.Prog.models_push _ _ _ _ _ q23 _ _ q37 (@Rep.reidx _ _ _ _ q21 q22 q25)) :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.nn._proof_1 q23 k) _ (@Transfer.Prog.models_push _ _ _ _ _ k _ _ q43 (Rep.reidx (Rep.reidx
          (Rep.reidx q5 q12) q19) q25)) :); have q64 := (@Transfer.Prog.models_push q25.stage ((_ : PUnit.{1}) × StationField) (fun ρ => ρ.2.K) q32 (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
          (fixed StationField) Transfer.Prog.empty q23) q33 (fun i => ⟨PUnit.unit, q21 (q25.run i)⟩) (fun i => Nat.cast (q4 (q12.run (q19.run (q25.run i))))) q43 q63 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _
          (NF.instInvElK._proof_1 q23 q33) _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K) q32 _ q34 _ (fun i => (Nat.cast (q4 (q12.run (q19.run (q25.run i)))))⁻¹) q45 q65 :); have q67 := (Transfer.Prog.models_push _
          (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) q58 _ 1 _ (fun (i : ShelfModel.Sample) => @OfNat.ofNat (Matrix (q14 (q19.run (q25.run i))) (q14 (q19.run (q25.run i))) (q21 (q25.run i)).K) (nat_lit 1) (@One.toOfNat1 (Matrix (q14
          (q19.run (q25.run i))) (q14 (q19.run (q25.run i))) (q21 (q25.run i)).K) (@Matrix.one (q14 (q19.run (q25.run i))) ((q21 (q25.run i)).K) (fun a b => Classical.propDecidable (a = b)) _ _))) q66 q57 :);
          have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instSMulElKMat._proof_1 q23 q17 q17 q34 1) _ q67 :); have q80 := (fun (q27 : ShelfModel.Sample → ℕ) (q28 : Rep q25.stage e q27) => have q50 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ e _ q27 q49 q28 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q29 _ (fun i => (q2 (q12.run (q19.run (q25.run i)))).val ^ q27 i) (@Transfer.Prog.models_empty q25.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q46 _ q50) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q4 (q12.run (q19.run (q25.run i)))) q51 (Rep.reidx (Rep.reidx (Rep.reidx q5 q12) q19) q25) :);
          have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q29 k) _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q30 _ (fun i => (q2 (q12.run (q19.run
          (q25.run i)))).val ^ q27 i * q4 (q12.run (q19.run (q25.run i)))) q43 q53 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.nn._proof_1 q23 q30) _ q54 :); have q56 := (@Transfer.Prog.models_push q25.stage
          ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => ρ.1.1.2.K) q32 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
          ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty q23) q17) q17) q42 (fun i => ⟨⟨⟨PUnit.unit, q21
          (q25.run i)⟩, q14 (q19.run (q25.run i))⟩, q14 (q19.run (q25.run i))⟩) (fun i => Nat.cast ((q2 (q12.run (q19.run (q25.run i)))).val ^ q27 i * q4 (q12.run (q19.run (q25.run i))))) q45 q55 :); have q59 := (Transfer.Prog.models_push _
          (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) q58 _ 1 _ (fun (i : ShelfModel.Sample) => @OfNat.ofNat (Matrix (q14 (q19.run (q25.run i))) (q14 (q19.run (q25.run i))) (q21 (q25.run i)).K) (nat_lit 1) (@One.toOfNat1 (Matrix (q14
          (q19.run (q25.run i))) (q14 (q19.run (q25.run i))) (q21 (q25.run i)).K) (@Matrix.one (q14 (q19.run (q25.run i))) ((q21 (q25.run i)).K) (fun a b => Classical.propDecidable (a = b)) _ _))) q56 q57 :);
          have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instSMulElKMat._proof_1 q23 q17 q17 q42 1) _ q59 :); have q62 := (@Transfer.Prog.models_push q25.stage
          ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q58 (Transfer.Prog.assumeProof
          ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) (HFinite q17) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Type)
          (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q17) q17) q23) q17) q61) q31 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q14 (q19.run (q25.run i))⟩, q14 (q19.run (q25.run i))⟩, q21 (q25.run i)⟩, q14
          (q19.run (q25.run i))⟩, q26 i⟩) (fun (i : ShelfModel.Sample) => @HSMul.hSMul ((q21 (q25.run i)).K) (Matrix (q14 (q19.run (q25.run i))) (q14 (q19.run (q25.run i))) (q21 (q25.run i)).K) (Matrix (q14 (q19.run (q25.run i))) (q14
          (q19.run (q25.run i))) (q21 (q25.run i)).K) _ (Nat.cast ((q2 (q12.run (q19.run (q25.run i)))).val ^ q27 i * q4 (q12.run (q19.run (q25.run i))))) (@OfNat.ofNat (Matrix (q14 (q19.run (q25.run i))) (q14 (q19.run (q25.run i))) (q21
          (q25.run i)).K) (nat_lit 1) (@One.toOfNat1 (Matrix (q14 (q19.run (q25.run i))) (q14 (q19.run (q25.run i))) (q21 (q25.run i)).K) (@Matrix.one (q14 (q19.run (q25.run i))) ((q21 (q25.run i)).K) (fun a b => Classical.propDecidable
          (a = b)) _ _)))) q41 q60 :); have q69 := (@Transfer.Prog.models_push q25.stage ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K)
          (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q58 (Transfer.Prog.push { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 } (fun
          (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q58 (Transfer.Prog.assumeProof
          ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) => Finite ρ.1.1.2) (HFinite q17) (Transfer.Prog.push
          ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun
          (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun
          (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty q17) q17) q23) q17) q61) q31) q35 (fun (i : ShelfModel.Sample) => @Sigma.mk
          ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (⟨⟨⟨⟨⟨PUnit.unit, q14 (q19.run (q25.run i))⟩, q14 (q19.run (q25.run i))⟩, q21
          (q25.run i)⟩, q14 (q19.run (q25.run i))⟩, q26 i⟩) (@HSMul.hSMul ((q21 (q25.run i)).K) (Matrix (q14 (q19.run (q25.run i))) (q14 (q19.run (q25.run i))) (q21 (q25.run i)).K) (Matrix (q14 (q19.run (q25.run i))) (q14 (q19.run
          (q25.run i))) (q21 (q25.run i)).K) _ (Nat.cast ((q2 (q12.run (q19.run (q25.run i)))).val ^ q27 i * q4 (q12.run (q19.run (q25.run i))))) (@OfNat.ofNat (Matrix (q14 (q19.run (q25.run i))) (q14 (q19.run (q25.run i))) (q21
          (q25.run i)).K) (nat_lit 1) (@One.toOfNat1 (Matrix (q14 (q19.run (q25.run i))) (q14 (q19.run (q25.run i))) (q21 (q25.run i)).K) (@Matrix.one (q14 (q19.run (q25.run i))) ((q21 (q25.run i)).K) (fun a b => Classical.propDecidable
          (a = b)) _ _))))) (fun (i : ShelfModel.Sample) => @HSMul.hSMul ((q21 (q25.run i)).K) (Matrix (q14 (q19.run (q25.run i))) (q14 (q19.run (q25.run i))) (q21 (q25.run i)).K) (Matrix (q14 (q19.run (q25.run i))) (q14 (q19.run
          (q25.run i))) (q21 (q25.run i)).K) _ ((Nat.cast (q4 (q12.run (q19.run (q25.run i)))))⁻¹) (@OfNat.ofNat (Matrix (q14 (q19.run (q25.run i))) (q14 (q19.run (q25.run i))) (q21 (q25.run i)).K) (nat_lit 1) (@One.toOfNat1 (Matrix (q14
          (q19.run (q25.run i))) (q14 (q19.run (q25.run i))) (q21 (q25.run i)).K) (@Matrix.one (q14 (q19.run (q25.run i))) ((q21 (q25.run i)).K) (fun a b => Classical.propDecidable (a = b)) _ _)))) q62 q68 :);
          have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.nn._proof_1 q23 q29) _ (@Transfer.Prog.models_push _ _ _ _ _ q29 _ _ q43 (Transfer.Prog.rep_read _ _ _ _ _ q46 _ q50)) :); have q72 := (@Transfer.Prog.models_push q25.stage
          ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => ρ.1.1.2.K) q32 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
          ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty q23) q17) q17) q70 (fun i => ⟨⟨⟨PUnit.unit, q21
          (q25.run i)⟩, q14 (q19.run (q25.run i))⟩, q14 (q19.run (q25.run i))⟩) (fun i => Nat.cast ((q2 (q12.run (q19.run (q25.run i)))).val ^ q27 i)) q45 q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ =>
          Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) q58 _ 1 _ (fun (i : ShelfModel.Sample) => @OfNat.ofNat (Matrix (q14 (q19.run (q25.run i))) (q14 (q19.run (q25.run i))) (q21 (q25.run i)).K) (nat_lit 1) (@One.toOfNat1 (Matrix (q14 (q19.run
          (q25.run i))) (q14 (q19.run (q25.run i))) (q21 (q25.run i)).K) (@Matrix.one (q14 (q19.run (q25.run i))) ((q21 (q25.run i)).K) (fun a b => Classical.propDecidable (a = b)) _ _))) q72 q57 :);
          have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instSMulElKMat._proof_1 q23 q17 q17 q70 1) _ q73 :); have q75 := (Transfer.tr_eq _ _ _ (natMat q16 q29) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q69) q74 :); have q78 := (fun
          (q76 : ShelfModel.Sample) => q0 _ _ (q13 (q19.run (q25.run q76))) _ (q20 (q25.run q76)) (q21 (q25.run q76)) (q26 q76) (q27 q76) :); (Transfer.doneBase q25.stage _ (Transfer.finish _ _ q75 q78) :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25.stage Type ℕ) q80 :) :); (Transfer.dischargeProof _ _ _ (id (Settings.finite q16.toSettings)) _ q24 q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19.stage
          (Type 1) StationField) q84 :) :); (Transfer.dischargeProof _ _ _ fin _ q18 q86 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage (Type 1) Type) q87 :) :); (Transfer.dischargeProof _ _ _ hu _
          (Transfer.tr_not _ _ q11) q89 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q91 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q93 :)
        exact Transfer.doneClose _ _ q95); clear p k hu e hk fin; intro p k hu capture fin capture capture e)
    classical
    let := @Fintype.ofFinite _ fin
    have k0 : k ≠ 0 := fun h => hu (h ▸ dvd_zero _)
    rw [smul_mul_assoc, one_mul, smul_smul, Nat.cast_mul, mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr k0), mul_one]

variable [FlightPage z] [HotPage z]
variable {s : Slot} {p : HPrime} {m : Mode}
variable (hs : z.Live s) (hp : z.Has p) (hm : z.Valid m)

include hs hp hm

set_option maxHeartbeats 4000000 in
lemma powY_bij {e : ℕˢ} (he : z.fare p e ≺ₐ[z.G.v] 1) :
    (z.powY s p m e).Bijective := by
  apply Hom.Surjective.bijective _ le_rfl
  rw [Hom.surjective_iff_dim_le_rank, Hom.rank, z.dim_powY hs hp hm (by (set_option backward.isDefEq.respectTransparency false in
                                                                         let q2 := z.toParams
                                                                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                         let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                         let q6 : (Hy ℝ) := hintCast (hnatCast e)
                                                                         let q7 := q2.toSettings
                                                                         let q8 : (Hy ℝ) := hnatCast q7.n
                                                                         let q9 := Tropic.Step.one q5
                                                                         have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                         let q14 := Tropic.Op.inv q5 2
                                                                         have q15 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q5 q9 2) (Tropic.Op.oneRow q5)
                                                                         let q16 := q6 * HPrime.log p
                                                                         let q17 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q16 / q8) fun h => q9) (Tropic.fork q5 2 (fun h =>
                                                                                                            q6) (Tropic.fork q5 3 (fun h => Tropic.Op.inv q5 q8) fun h => q6 / q8))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => HPrime.log p)
                                                                           fun h => q16) (Tropic.fork q5 7 (fun h => 1 / 2) (Tropic.fork q5 8 (fun h => q14) fun h => Tropic.Op.sub q5 (1 / 2) (HPrime.log p)))) }
                                                                         have q18 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q17 7 (1 / 2) 19 rfl rfl) _ _ (Tropic.spot_intro q5 q17 8 q14 19 rfl rfl) _ _ q15
                                                                         have q19 := Tropic.spot_intro q5 q17 5 (HPrime.log p) 19 rfl rfl
                                                                         have q20 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q17 9 _ 19 rfl rfl) _ _ q19 _ _ (Tropic.spot_intro q5 q17 7 (1 / 2) 19 rfl rfl) (Tropic.Op.subRow q5 (1 / 2)
                                                                           (HPrime.log p))
                                                                         have q21 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q20)
                                                                         have q22 := Tropic.spot_intro q5 q17 9 (Tropic.Op.sub q5 (1 / 2) (HPrime.log p)) 19 rfl rfl
                                                                         have q23 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q5 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                                                         have q25 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q5 2)
                                                                         have q27 := fun (q12 : ¬Tropic.Promo q5 true q14 (HPrime.log p)) => have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))
                                                                           (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q19 q12) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q22 q23) :);
                                                                           (Tropic.Lin.finish q5 q17 true q14 true (Tropic.Pack.spot (Nat.pow 19 8)) (@Tropic.spot_intro q5 _ 8 q14 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 8)) 1)))
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))
                                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))))
                                                                              (Tropic.Lin.plus _ _ _ _ _ q21 _ q24) 0 (@Tropic.checked q5 q17 _ 19 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q25) :)
                                                                         have q28 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q27)
                                                                         have q31 := fun (q29 : Tropic.Good q5 false false q14) => Tropic.Op.scalePos _ _ _ _ q25 (Tropic.Step.of_zero _ _ true q29)
                                                                         let q32 := Tropic.Step.two q5
                                                                         have q35 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q7.sharp) q8 (hnatCast q7.T ^ 4)) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q7))
                                                                         have q37 := fun (q34 : Tropic.Good q5 false false (Tropic.Op.inv q5 q8)) => have q36 := (Iff.mp (@Tropic.Step.inv_good q5 q8 _ rfl _ _) q34 :);
                                                                           (Tropic.Step.cmp_z _ _ _ _ q35 q36 :)
                                                                         let q39 := Scale.v q7.G
                                                                         have q40 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q7.h) q39 q9) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q7))
                                                                         have q41 := Tropic.Step.cmp_link q5 (Scale.v q7.sharp) q39 q9 (@And.right _ _ (@Settings.on_sharp q7)) (Tropic.Step.cmp_z _ _ _ _ q40)
                                                                         have q48 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q5 q17 _ (@Tropic.Lin.rscale q5 q17 q14 _ (Tropic.spot_intro q5 q17 8 q14 19 rfl rfl) q9 _
                                                                           (Tropic.spot_intro q5 q17 1 q9 19 rfl rfl) 2 1 q25) _ (@Tropic.Lin.rzPlus q5 q17 _ (@Tropic.Lin.rzTimes q5 q17 _ q18 2) _ (@Tropic.Lin.rzTimes q5 q17 _ q20 2)))
                                                                         have q50 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (@Tropic.Lin.ofGood q5 q17 _ q9 _ _ _ q22 q23) 2
                                                                         have q53 := fun (q47 : ¬Tropic.Cmp q5 q32 q9 (HPrime.log p)) => have q49 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))
                                                                           (Tropic.Lin.ofSmall _ _ true _ true _ _ q19 q47) 2 :); have q51 := (Tropic.Lin.plus _ _ _ _ _ q48 _ (Tropic.Lin.plus _ _ _ _ _ q49 _ q50) :);
                                                                           (Tropic.Lin.finish q5 q17 true q9 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q5 q17 1 q9 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 8)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 1)))
                                                                              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                              (Tropic.Pack.spot (Nat.pow 19 8)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot
                                                                              (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                              (Nat.pow 19 5))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) 2))) q51 0 (@Tropic.checked q5 q17 _ 19 rfl rfl)
                                                                              (Tropic.Step.pos_one q5) :)
                                                                         have q54 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 1 q9 19 rfl rfl) _ _ q19 (Classical.byContradiction q53) q41 (Tropic.Mag.twoMark q5 q39)
                                                                         have q56 := @Iff.mp _ (¬Tropic.Cmp q5 q39 q9 (q16 / q8)) (@Iff.refl _) he
                                                                         have q57 := Tropic.checked q5 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
                                                                           (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 19 1)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot
                                                                           (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                           (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5))
                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))))) 19 rfl rfl
                                                                         have q59 := fun (q1 : ¬Scale.Mod (d q2) (load q2 (hnatCast e))) => have q11 := (fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.cmp_z q5 (Scale.v (d q2))
                                                                           (q6 / q8) q9 q1 (@Tropic.Step.prod_left q5 q6 _ _ (@Tropic.Op.divRow q5 q6 _) q3) :); have q33 := (Tropic.Step.prod_nz q5 q6 (HPrime.log p) q16 rfl q11
                                                                           (Tropic.Step.cmp_link _ q32 _ _ q28 q31) :); have q38 := (Tropic.Step.prod_nz _ q16 _ (q16 / q8) (Tropic.Op.divRow q5 q16 q8) q33 q37 :);
                                                                           have q42 := (Tropic.Mag.strong _ _ q39 _ _ _ (Tropic.spot_intro q5 q17 1 q9 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 4 _ 19 rfl rfl) q1 q41 :);
                                                                           have q43 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q17 _ _ (@Tropic.Mag.ofMul q5 q17 q6 _ (@Tropic.spot_intro q5 q17 2 q6 19 rfl rfl) _ _
                                                                           (@Tropic.spot_intro q5 q17 3 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 4 _ 19 rfl rfl) (@Tropic.Op.divRow q5 q6 q8) (@Tropic.Step.cmp_z q5 _ _ q9 q1))) _ q42 :);
                                                                           have q44 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q17 _ _ (@Tropic.Mag.ofOne q5 q17 _ (@Tropic.spot_intro q5 q17 1 q9 19 rfl rfl))) _ q43 :);
                                                                           have q45 := (Tropic.Mag.ofUnit _ _ q39 _ (@Tropic.Mag.negUnit q5 q17 _ (@Tropic.Mag.ofMul q5 q17 q6 _ (@Tropic.spot_intro q5 q17 2 q6 19 rfl rfl) _ _ q19 q16 _
                                                                           (@Tropic.spot_intro q5 q17 6 q16 19 rfl rfl) rfl q33)) :); have q46 := (Tropic.Mag.ofUnit _ _ q39 _ (@Tropic.Mag.negUnit q5 q17 _ (@Tropic.Mag.ofMul q5 q17 q16 _
                                                                           (@Tropic.spot_intro q5 q17 6 q16 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 3 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 0 _ 19 rfl rfl)
                                                                           (Tropic.Op.divRow q5 q16 q8) q38)) :); have q55 := (Tropic.Mag.plus _ _ _ _ q45 _ (Tropic.Mag.plus _ _ _ _ q46 _ q54) :);
                                                                           have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 0 (q16 / q8) 19 rfl rfl) _ _ (Tropic.spot_intro q5 q17 1 q9 19 rfl rfl) q56 q38 _
                                                                           (Tropic.Mag.plus _ _ _ _ q44 _ q55) q57 :); (Tropic.Mag.finish _ _ q58 :)
                                                                         exact Classical.byContradiction q59)),
      (z.free_Y_mass hs hp hm).dim]
  have eq : z.G.res (z.fare p e * s.nu) = 0 := by
    apply Scale.res_eq; rw [Scale.R.val_zero]; (set_option backward.isDefEq.respectTransparency false in
                                                let q2 := z.toParams
                                                let q3 := q2.toSettings
                                                let q4 := Scale.v q3.G
                                                let q5 := fare q2 p (hnatCast e) * Slot.nu s
                                                have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                let q8 := HB.b (Slot.I s)
                                                let q9 := HB.a (Slot.I s)
                                                let q10 := Tropic.Op.sub q7 q8 q9
                                                let q11 := Slot.mu s / Slot.b s
                                                let q12 := Tropic.Op.sub q7 q11 (Slot.nu s)
                                                let q13 := Slot.mu s / Slot.a s
                                                let q14 := Tropic.Op.sub q7 (Slot.nu s) q13
                                                let q15 := hintCast (hnatCast e) * HPrime.log p / hnatCast q3.n
                                                let q16 := Tropic.Step.one q7
                                                let q17 := q5 - 0
                                                let q18 := HB.ell (Slot.I s)
                                                let q19 := Slot.t s * Slot.ell s
                                                let q20 := (Slot.a s)⁻¹
                                                let q21 := slotCap q2
                                                let q22 := floorWide q2
                                                let q23 := Scale.v (d q2)
                                                let q24 := q3.bar
                                                let q25 := Scale.v q3.h
                                                let q26 := Tropic.Step.zero q7
                                                let q27 := Tropic.Op.sub q7 (Slot.t s) q21
                                                let q28 := Tropic.Op.sub q7 q20 q21
                                                let q29 : (Tropic.Basis q7) := { base := 31, env := Tropic.fork q7 14 (Tropic.fork q7 6 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q10) (Tropic.fork q7 1 (fun h => q9) fun h => q8))
                                                                                   (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => q12) fun h => Slot.nu s) (Tropic.fork q7 5 (fun h => q11) fun h => q14))) (Tropic.fork q7 10 (Tropic.fork q7 8
                                                                                   (Tropic.fork q7 7 (fun h => q13) fun h => q15) (Tropic.fork q7 9 (fun h => q16) fun h => q5)) (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q17) fun h =>
                                                                                   Slot.t s) (Tropic.fork q7 13 (fun h => q18) fun h => q19)))) (Tropic.fork q7 22 (Tropic.fork q7 18 (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => q20)
                                                  fun h => Tropic.Step.cost q7 q21) (Tropic.fork q7 17 (fun h => q21) fun h => q22)) (Tropic.fork q7 20 (Tropic.fork q7 19 (fun h => Tropic.Step.cost q7 q22) fun h => q23) (Tropic.fork q7 21
                                                  (fun h => Tropic.Step.cost q7 q23) fun h => q24))) (Tropic.fork q7 26 (Tropic.fork q7 24 (Tropic.fork q7 23 (fun h => q25) fun h => Tropic.Step.cost q7 q25) (Tropic.fork q7 25 (fun h => q4)
                                                  fun h => Tropic.Step.cost q7 q4)) (Tropic.fork q7 28 (Tropic.fork q7 27 (fun h => q26) fun h => Tropic.Op.sub q7 q16 q18) (Tropic.fork q7 29 (fun h => q27) fun h => q28)))) }
                                                have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q29 0 q10 31 rfl rfl) _ _ (Tropic.spot_intro q7 q29 1 q9 31 rfl rfl) _ _ (Tropic.spot_intro q7 q29 2 q8 31 rfl rfl)
                                                  (Tropic.Op.subRow q7 q8 q9)
                                                have q31 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzNeg _ _ _ q30)
                                                have q34 := fun (q32 : ¬Tropic.Good q7 true false q20) => @Iff.mp (0 < q9) (¬Tropic.Good q7 true true q9) (Tropic.Op.ltNot q7 q26 q9) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                  (@Tropic.Step.inv_good q7 q9 q20 rfl _ _) (@Tropic.Step.sign_cover q7 q20 q32))
                                                have q35 := Iff.mp (Tropic.Step.inv_good q7 q9 q20 rfl true false) (Classical.byContradiction q34)
                                                have q36 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q7 q29 1 q9 31 rfl rfl) q35
                                                have q39 := fun (q37 : ¬Tropic.Good q7 true false q10) => Iff.mp (Tropic.Op.ltNot q7 q9 q8) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q8 q9) (@Tropic.Step.sign_cover q7 q10 q37))
                                                have q40 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q7 q29 0 q10 31 rfl rfl) (Classical.byContradiction q39)
                                                have q41 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 1)) q36 (Tropic.Pack.spot (Nat.pow 31 0)) q40
                                                have q44 := Tropic.spot_intro q7 q29 4 (Slot.nu s) 31 rfl rfl
                                                have q46 := @Iff.mp _ (Tropic.Good q7 true true q12) (Tropic.Op.leSub q7 q11 (Slot.nu s)) (And.left (Slot.nu_bounds s))
                                                have q47 := Tropic.Lin.ofGood _ _ _ (Slot.nu s) _ _ _ (Tropic.spot_intro q7 q29 3 q12 31 rfl rfl) q46
                                                let q52 := Tropic.Step.two q7
                                                have q53 := Tropic.Lin.ofZero _ _ false q17 _ (@Tropic.Lin.rzNeg q7 q29 _ (@Tropic.Lin.radd q7 q29 q17 _ (Tropic.spot_intro q7 q29 11 q17 31 rfl rfl) q26 _
                                                  (@Tropic.spot_intro q7 q29 27 q26 31 rfl rfl) q5 _ (@Tropic.spot_intro q7 q29 10 q5 31 rfl rfl) (@Tropic.Op.subRow q7 q5 q26)))
                                                have q54 := Tropic.Lin.ofGood _ _ false q17 false _ _ (Tropic.spot_intro q7 q29 27 q26 31 rfl rfl) rfl
                                                let q59 := Scale.v q3.u
                                                have q60 := @Iff.mp _ (¬Tropic.Cmp q7 q59 q24 q16) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                let q61 := Scale.v q3.r
                                                have q62 := Tropic.Step.cmp_link q7 q61 q24 q16 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q60)
                                                let q72 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q4 q21) q22) q23) q61) q25
                                                have q73 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q72)
                                                have q74 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q73)
                                                have q75 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q74)
                                                have q79 := Tropic.spot_intro q7 q29 12 (Slot.t s) 31 rfl rfl
                                                have q82 := fun (q80 : Tropic.Good q7 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) (Tropic.Op.ltNot q7 q26 (Slot.t s)) (Slot.t_pos s)
                                                  (Tropic.Step.of_zero q7 (Slot.t s) true q80)
                                                have q85 := fun (q83 : Tropic.Good q7 false false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q7 true true q18) (Tropic.Op.ltNot q7 q26 q18) (HB.ell_pos (Slot.I s))
                                                  (Tropic.Step.of_zero q7 q18 true q83)
                                                have q86 := Tropic.Step.prod_nz q7 (Slot.t s) q18 q19 rfl q82 q85
                                                have q87 := Tropic.Mag.ofMul _ _ _ _ q79 _ _ (Tropic.spot_intro q7 q29 13 q18 31 rfl rfl) _ _ (Tropic.spot_intro q7 q29 14 q19 31 rfl rfl) rfl q86
                                                have q90 := fun (q88 : Tropic.Good q7 false false q20) => @Iff.mp (0 < q9) (¬Tropic.Good q7 true true q9) (Tropic.Op.ltNot q7 q26 q9) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                  (@Tropic.Step.inv_good q7 q9 q20 rfl _ _) (@Tropic.Step.of_zero q7 q20 _ q88))
                                                have q91 := Tropic.Step.prod_nz q7 q19 q20 q13 (Tropic.Op.divRow q7 q19 q9) q86 q90
                                                have q92 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q29 14 q19 31 rfl rfl) _ _ (Tropic.spot_intro q7 q29 15 q20 31 rfl rfl) _ _ (Tropic.spot_intro q7 q29 7 q13 31 rfl rfl)
                                                  (Tropic.Op.divRow q7 q19 q9) q91
                                                have q93 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q74)
                                                have q94 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q29 16 _ 31 rfl rfl) q93
                                                have q95 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q72 _ q92) _ (Tropic.Mag.times _ _ _ _ q94 2)
                                                have q96 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q72 _ q87) _ q95
                                                have q97 := @Iff.mp _ (¬Tropic.Cmp q7 q59 q21 q16) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                                have q98 := Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q7 q29 17 q21 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q29 16 _ 31 rfl rfl) (Tropic.Step.cost_lb q7 q21)
                                                  (Tropic.Step.cmp_z _ _ _ _ q97) (Tropic.Mag.twoMark q7 q72)
                                                have q100 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q7 q29 _ (@Tropic.Lin.radd q7 q29 _ _ (@Tropic.spot_intro q7 q29 28 _ 31 rfl rfl) q18 _
                                                  (Tropic.spot_intro q7 q29 13 q18 31 rfl rfl) q16 _ (Tropic.spot_intro q7 q29 9 q16 31 rfl rfl) (@Tropic.Op.subRow q7 q16 q18)))
                                                have q104 := fun (q102 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q16 q18)) => @Iff.mp (q18 < 1) _ (Tropic.Op.ltNot q7 q18 q16) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q16 q18)
                                                  (@Tropic.Step.sign_cover q7 _ q102))
                                                have q105 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q7 q29 28 _ 31 rfl rfl) (Classical.byContradiction q104)
                                                have q108 := fun (q99 : ¬Tropic.Cmp q7 q52 q18 q16) => have q101 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q29 9 q16 31 rfl rfl) q99 :);
                                                  have q106 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) q101 (Tropic.Pack.spot (Nat.pow 31 28)) q105 :);
                                                  (Tropic.Lin.finish q7 q29 true q18 true (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.spot_intro q7 q29 13 q18 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 28)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.spot (Nat.pow 31 28)))) (Tropic.Lin.plus _ _ _ _ _ q100 _ q106) 0 (@Tropic.checked q7 q29 _ 31 rfl rfl) (@Iff.mp _ _
                                                  (Tropic.Op.ltNot q7 q26 q18) (HB.ell_pos (Slot.I s))) :)
                                                have q109 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q29 13 q18 31 rfl rfl) _ _ (Tropic.spot_intro q7 q29 9 q16 31 rfl rfl) (Classical.byContradiction q108) q85
                                                  (Tropic.Mag.twoMark q7 q72)
                                                have q114 := @Iff.mp _ (Tropic.Good q7 true true q27) (Tropic.Op.leSub q7 (Slot.t s) q21) (@And.right _ _ (@And.right _ _ hs))
                                                have q115 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q7 q29 29 q27 31 rfl rfl) q114
                                                have q119 := fun (q112 : ¬Tropic.Cmp q7 q52 (Slot.t s) q21) => have q113 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q29 17 q21 31 rfl rfl) q112 :);
                                                  have q116 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17))) q113 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 29))) q115 :);
                                                  have q117 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q29 _ _ _ (@Tropic.Lin.radd q7 q29 q27 _ (@Tropic.spot_intro q7 q29 29 q27 31 rfl rfl) q21 _
                                                  (Tropic.spot_intro q7 q29 17 q21 31 rfl rfl) _ _ q79 (@Tropic.Op.subRow q7 _ q21))) _ q116 :);
                                                  (Tropic.Lin.finish q7 q29 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 31 12)) q79 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 29))
                                                     (Tropic.Pack.spot (Nat.pow 31 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17))) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 31 29))))) q117 0 (@Tropic.checked q7 q29 _ 31 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q26 (Slot.t s)) (Slot.t_pos s)) :)
                                                have q120 := Tropic.Mag.weak _ _ _ _ _ _ q79 _ _ (Tropic.spot_intro q7 q29 17 q21 31 rfl rfl) (Classical.byContradiction q119) q82 (Tropic.Mag.twoMark q7 q72)
                                                have q128 := @Iff.mp _ (Tropic.Good q7 true true q28) (Tropic.Op.leSub q7 q20 q21) (@And.left _ _ (@And.right _ _ hs))
                                                have q129 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q7 q29 30 q28 31 rfl rfl) q128
                                                have q134 := fun (q132 : Tropic.Good q7 true true q20) => @Iff.mp (0 < q9) (¬Tropic.Good q7 true true q9) (Tropic.Op.ltNot q7 q26 q9) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                  (@Tropic.Step.inv_good q7 q9 q20 rfl _ _) q132)
                                                have q136 := fun (q126 : ¬Tropic.Promo q7 true q20 q21) => have q127 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q29 17 q21 31 rfl rfl) q126 :);
                                                  have q130 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17))) q127 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 30))) q129 :);
                                                  have q131 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q29 _ q20 _ (@Tropic.Lin.radd q7 q29 q28 _ (@Tropic.spot_intro q7 q29 30 q28 31 rfl rfl) q21 _
                                                  (Tropic.spot_intro q7 q29 17 q21 31 rfl rfl) q20 _ (Tropic.spot_intro q7 q29 15 q20 31 rfl rfl) (@Tropic.Op.subRow q7 q20 q21))) _ q130 :);
                                                  (Tropic.Lin.finish q7 q29 true q20 true (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.spot_intro q7 q29 15 q20 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 31 30)) (Tropic.Pack.spot (Nat.pow 31 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 31 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 30))))) q131 0 (@Tropic.checked q7 q29 _ 31 rfl rfl) q134 :)
                                                have q137 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q136)
                                                have q138 := Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q7 q29 15 q20 31 rfl rfl) _ _ (Tropic.spot_intro q7 q29 17 q21 31 rfl rfl) q137 q90 (Tropic.Mag.twoMark q7 q72)
                                                have q142 := @Iff.mp _ (¬Tropic.Cmp q7 q21 q22 q16) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                                have q143 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q29 9 q16 31 rfl rfl)
                                                have q144 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q29 19 _ 31 rfl rfl) (@Tropic.Mag.rightMark q7 q72 _ q22 q74)
                                                have q145 := @Iff.mp _ (¬Tropic.Cmp q7 q59 q22 q16) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                                have q146 := Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q7 q29 18 q22 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q29 19 _ 31 rfl rfl) (Tropic.Step.cost_lb q7 q22)
                                                  (Tropic.Step.cmp_z _ _ _ _ q145) (Tropic.Mag.twoMark q7 q72)
                                                have q147 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q72 _ q143) _ (Tropic.Mag.plus _ _ _ _ q144 _ q146)
                                                have q148 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q29 9 q16 31 rfl rfl) _ _ (Tropic.spot_intro q7 q29 18 q22 31 rfl rfl) q142 q62 _ q147 (@Tropic.checked q7 q29 _ 31 rfl rfl)
                                                have q149 := @Iff.mp _ (¬Tropic.Cmp q7 q22 q23 q16) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                                have q150 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q72 _ q143) _ (@Tropic.Mag.plus q7 q29 q72 _ (@Tropic.Mag.marked q7 q29 q72 q23 _ (@Tropic.spot_intro q7 q29 21 _ 31 rfl rfl)
                                                  (@Tropic.Mag.rightMark q7 q72 _ q23 (Tropic.Mag.leftMark _ _ _ _ q73))) _ (@Tropic.Mag.weak q7 q29 q72 q52 q23 _ (Tropic.spot_intro q7 q29 20 q23 31 rfl rfl) _ _
                                                  (@Tropic.spot_intro q7 q29 21 _ 31 rfl rfl) (@Tropic.Step.cost_lb q7 q23) (@Tropic.Step.cmp_z q7 q22 q23 q16 q149) (Tropic.Mag.twoMark q7 q72)))
                                                have q151 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q29 9 q16 31 rfl rfl) _ _ (Tropic.spot_intro q7 q29 20 q23 31 rfl rfl) q149 q62 _ q150 (@Tropic.checked q7 q29 _ 31 rfl rfl)
                                                have q153 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q29 22 q24 31 rfl rfl) _ _ (Tropic.spot_intro q7 q29 9 q16 31 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                                  (Tropic.Step.cmp_z _ _ _ _ q60) (@Tropic.Mag.rightMark q7 q72 _ q61 q73)
                                                have q154 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q29 9 q16 31 rfl rfl) _ _ (Tropic.spot_intro q7 q29 22 q24 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                  (@gaps_d q2))) q62 _ q153 (@Tropic.checked q7 q29 _ 31 rfl rfl)
                                                have q155 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                have q156 := @Iff.mp _ (¬Tropic.Cmp q7 q61 q25 q16) (@Iff.refl _) (And.left (And.right q155))
                                                have q157 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q72 _ q143) _ (@Tropic.Mag.plus q7 q29 q72 _ (@Tropic.Mag.marked q7 q29 q72 q25 _ (@Tropic.spot_intro q7 q29 24 _ 31 rfl rfl)
                                                  (@Tropic.Mag.rightMark q7 q72 _ q25 (Tropic.Mag.rootMark q7 q72))) _ (@Tropic.Mag.weak q7 q29 q72 q52 q25 _ (Tropic.spot_intro q7 q29 23 q25 31 rfl rfl) _ _
                                                  (@Tropic.spot_intro q7 q29 24 _ 31 rfl rfl) (@Tropic.Step.cost_lb q7 q25) (@Tropic.Step.cmp_z q7 q61 q25 q16 q156) (Tropic.Mag.twoMark q7 q72)))
                                                have q158 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q29 9 q16 31 rfl rfl) _ _ (Tropic.spot_intro q7 q29 23 q25 31 rfl rfl) q156 q62 _ q157 (@Tropic.checked q7 q29 _ 31 rfl rfl)
                                                have q160 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q29 26 _ 31 rfl rfl) q75
                                                have q161 := @Iff.mp _ (¬Tropic.Cmp q7 q25 q4 q16) (@Iff.refl _) (@And.right _ _ (And.right q155))
                                                have q162 := Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q7 q29 25 q4 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q29 26 _ 31 rfl rfl) (Tropic.Step.cost_lb q7 q4)
                                                  (Tropic.Step.cmp_z _ _ _ _ q161) (Tropic.Mag.twoMark q7 q72)
                                                have q163 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q72 _ q143) _ (Tropic.Mag.plus _ _ _ _ q160 _ q162)
                                                have q164 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q29 9 q16 31 rfl rfl) _ _ (Tropic.spot_intro q7 q29 25 q4 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                  (And.right q155))) q62 _ q163 (@Tropic.checked q7 q29 _ 31 rfl rfl)
                                                have q168 := @Iff.mp _ (Tropic.Good q7 true true q14) (Tropic.Op.leSub q7 (Slot.nu s) q13) (And.right (Slot.nu_bounds s))
                                                have q169 := Tropic.Lin.ofGood _ _ _ (Slot.nu s) _ _ _ (Tropic.spot_intro q7 q29 6 q14 31 rfl rfl) q168
                                                have q182 := fun (q180 : ¬Tropic.Good q7 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) (Tropic.Op.ltNot q7 q26 (Slot.t s)) (Slot.t_pos s)
                                                  (Tropic.Step.sign_cover _ _ q180)
                                                have q185 := fun (q183 : ¬Tropic.Good q7 true false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q7 true true q18) (Tropic.Op.ltNot q7 q26 q18) (HB.ell_pos (Slot.I s))
                                                  (Tropic.Step.sign_cover _ _ q183)
                                                have q186 := Tropic.Step.prod_sign q7 (Slot.t s) q18 q19 rfl false false (Classical.byContradiction q182) (Classical.byContradiction q185)
                                                have q191 := fun (q1 : ¬AlmostEq q4 q5 0) => have q58 := (fun (q57 : ¬Tropic.Cmp q7 q4 q16 q17) => q1 (@Iff.mpr _ _ (@Iff.refl _) q57) :); have q63 := (Tropic.Step.cmp_link _ _ _ _
                                                  (Classical.byContradiction q58) q62 :); have q65 := (fun (q51 : ¬Tropic.Cmp q7 q52 q17 q5) => have q55 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                  (Tropic.spot_intro q7 q29 10 q5 31 rfl rfl) q51 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 27)) q54 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) q55 :);
                                                  (Tropic.Lin.finish q7 q29 false q17 true (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.spot_intro q7 q29 11 q17 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                  (Nat.pow 31 27)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q56) 0 (@Tropic.checked q7 q29 _ 31 rfl rfl) q63 :) :); have q71 := (fun
                                                  (q68 : Tropic.Good q7 false false q15) => have q69 := (Tropic.Step.prod_left q7 q15 (Slot.nu s) q5 rfl q68 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q65) q63 q69 :) :);
                                                  have q76 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q29 9 q16 31 rfl rfl) _ _ (Tropic.spot_intro q7 q29 11 q17 31 rfl rfl) (Classical.byContradiction q58) q62 q75 :);
                                                  have q77 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q29 _ _ (@Tropic.Mag.ofMul q7 q29 q15 _ (Tropic.spot_intro q7 q29 8 q15 31 rfl rfl) _ _ q44 q5 _
                                                  (Tropic.spot_intro q7 q29 10 q5 31 rfl rfl) rfl (@Tropic.Step.cmp_link q7 q52 q17 q5 (Classical.byContradiction q65) q63))) _ q76 :); have q78 := (Tropic.Mag.plus _ _ _ _
                                                  (@Tropic.Mag.ofUnit q7 q29 _ _ (@Tropic.Mag.negUnit q7 q29 _ (@Tropic.Mag.ofOne q7 q29 _ (Tropic.spot_intro q7 q29 9 q16 31 rfl rfl)))) _ q77 :); have q110 := (Tropic.Mag.weak _ _ _ _ _ _
                                                  (Tropic.spot_intro q7 q29 11 q17 31 rfl rfl) _ _ (Tropic.spot_intro q7 q29 10 q5 31 rfl rfl) (Classical.byContradiction q65) q63 (Tropic.Mag.twoMark q7 q72) :);
                                                  have q111 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q98 2) _ (Tropic.Mag.plus _ _ _ _ q109 _ q110) :); have q124 := (fun (q121 : Tropic.Good q7 false false (Slot.nu s)) =>
                                                  have q122 := (Tropic.Step.prod_right q7 q15 (Slot.nu s) q5 rfl q121 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q65) q63 q122 :) :); have q166 := (fun
                                                  (q67 : Tropic.Cmp q7 q52 (Slot.nu s) q13) => have q125 := (Tropic.Mag.weak _ _ _ _ _ _ q44 _ _ (Tropic.spot_intro q7 q29 7 q13 31 rfl rfl) q67 q124 (Tropic.Mag.twoMark q7 q72) :);
                                                  have q139 := (Tropic.Mag.plus _ _ _ _ q120 _ (Tropic.Mag.plus _ _ _ _ q125 _ q138) :); have q140 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q78 _ q96) _
                                                  (Tropic.Mag.plus _ _ _ _ q111 _ q139) :); have q141 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q29 8 q15 31 rfl rfl) _ _ (Tropic.spot_intro q7 q29 9 q16 31 rfl rfl)
                                                  (@Iff.mp _ _ (@Iff.refl _) he) q71 _ q140 (@Tropic.checked q7 q29 _ 31 rfl rfl) :); have q152 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q141 q148) q151 :);
                                                  have q159 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q152 q154) q158 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q159 q164) :) :);
                                                  have q167 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q29 7 q13 31 rfl rfl) q166 :); have q170 := (Tropic.Lin.plus q7 q29 true (Slot.nu s) (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 31 7))) q167 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) q169 :); have q171 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q29 _ _ _
                                                  (@Tropic.Lin.radd q7 q29 q14 _ (@Tropic.spot_intro q7 q29 6 q14 31 rfl rfl) q13 _ (@Tropic.spot_intro q7 q29 7 q13 31 rfl rfl) _ _ q44 (@Tropic.Op.subRow q7 _ q13))) _ q170 :);
                                                  have q173 := (fun (q66 : ¬Tropic.Good q7 true true (Slot.nu s)) => Tropic.Lin.finish q7 q29 true (Slot.nu s) true (Tropic.Pack.spot (Nat.pow 31 4)) q44 (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))) q171 0 (@Tropic.checked q7 q29 _ 31 rfl rfl) q66 :); have q177 := (fun
                                                  (q50 : Tropic.Good q7 true false (Slot.nu s)) => have q174 := (Tropic.Step.sign_zero _ _ q50 (Classical.byContradiction q173) :); have q175 := (Tropic.Step.prod_right q7 q15
                                                  (Slot.nu s) q5 rfl q174 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q65) q63 q175 :) :); have q179 := (fun (q43 : ¬Tropic.Promo q7 false (Slot.nu s) q11) =>
                                                  have q45 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q29 5 q11 31 rfl rfl) q43 :); have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 5)) q45
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) q47 :); have q49 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q29 _ _ _ (@Tropic.Lin.radd q7 q29 q12 _
                                                  (@Tropic.spot_intro q7 q29 3 q12 31 rfl rfl) _ _ q44 q11 _ (@Tropic.spot_intro q7 q29 5 q11 31 rfl rfl) (@Tropic.Op.subRow q7 q11 _))) _ q48 :); (Tropic.Lin.finish q7 q29 true
                                                  (Slot.nu s) false (Tropic.Pack.spot (Nat.pow 31 4)) q44 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 4)))
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))))) q49 0
                                                  (@Tropic.checked q7 q29 _ 31 rfl rfl) q177 :) :); have q189 := (fun (q42 : Tropic.Good q7 true false q8) => have q187 := (Tropic.Step.prod_sign q7 q19 (Tropic.Op.inv q7 q8) q11
                                                  (Tropic.Op.divRow q7 q19 q8) false false q186 (@Iff.mpr _ _ (@Tropic.Step.inv_good q7 q8 _ rfl _ _) q42) :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q179) q187 :) :);
                                                  (Tropic.Lin.finish q7 q29 true q8 false (Tropic.Pack.spot (Nat.pow 31 2)) (@Tropic.spot_intro _ _ 2 _ 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1))
                                                     (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q41) 0 (@Tropic.checked q7 q29 _ 31 rfl rfl) q189 :)
                                                exact Classical.byContradiction q191)
  rw [eq]
  exact le_of_eq (by ring)

lemma natY_bij_of_digit {n : ℕˢ} (hn : 0 < n) (h : z.fare p (hdigit p n) ≺ₐ[z.G.v] 1) :
    (z.verY s p m m (z.natMat n)).Bijective := by
  obtain ⟨A,hA,eq⟩ := z.digit_inverse p hn
  apply Hom.Bijective.of_comp_outer (g := z.verY s p m m A)
  rw [← z.verY_mul hs hp hm hm hm ((z.ok_natMat _).flies ..) (z.fliesV hA ..), eq]
  exact z.powY_bij hs hp hm h

omit hs hm hp [FlightPage z] [HotPage z] in
lemma fare_digit_le {n k : ℕˢ} (h : p.nat ^ hdigit p n ≤ k) :
    z.fare p (hdigit p n) ≤ z.logSize k := by
  rw [← logSize_power]
  unfold logSize
  apply div_le_div_of_nonneg_right _ (by (set_option backward.isDefEq.respectTransparency false in
                                          let q2 : (Hy ℝ) := hnatCast z.n
                                          have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                          have q7 := fun (q3 : ¬Tropic.Good q5 true false q2) => @Iff.mp (q2 > 0) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (@And.left _ _ (@Settings.on_n _))
                                            (Tropic.Step.sign_cover _ _ q3)
                                          have q8 := fun (q1 : ¬0 ≤ q2) => q1 (Classical.byContradiction q7)
                                          exact Classical.byContradiction q8))
  (suffices q0 : ∀ {x7 : Nat.Primes}, ∀ {x8 : ℕ}, ∀ {x9 : ℕ}, (x7.val ^ padicValNat x7.val x8 ≤ x9) → @LE.le ℝ Real.partialOrder.toLE (Real.log (Nat.cast (x7.val ^ padicValNat x7.val x8))) (Real.log (Nat.cast x9)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q8 := @instPowHy._proof_1 ℕ ℕ NPow.toPow (HPrime.nat p) (hdigit p n)
      have q24 := fun (q12 : ShelfModel.Stage) => have q22 := (fun (q13 : ShelfModel.Sample → Nat.Primes) (q14 : Rep q12 p q13) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q13
        (@Transfer.Prog.models_empty q12) q14 :); have q20 := (fun (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q12 n q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q15 q17 q16 :);
        have q19 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => padicValNat ρ.1.2.val ρ.2) _ (fixed ℕ) _ q18 (@Transfer.tr_std q12 Type ℕ) :); (Transfer.doneBase q12 _ q19 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q12 Type ℕ) q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type Nat.Primes) q22 :)
      let q27 := HPrime.nat p ^ hdigit p n
      let q33 : (Hy ℝ) := hnatCast q27
      have q57 := fun (q1 : ShelfModel.Stage) => have q55 := (fun (q2 : ShelfModel.Sample → Nat.Primes) (q3 : Rep q1 p q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 p) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q2 i).val)
        (@Transfer.Prog.models_empty q1) q10 :); have q53 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _
        (@Transfer.Prog.models_push q1 _ _ _ _ n _ q4 q9 q5) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hdigit p n) _ (fun i => padicValNat (q2 i).val (q4 i)) q11 q25 :); have q28 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q27 _ (fun i => (q2 i).val ^ padicValNat (q2 i).val (q4 i)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q26) :); have q51 := (fun (q6 : ShelfModel.Sample → ℕ)
        (q7 : Rep q1 k q6) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q6 q28 q7 :); have q30 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q29 :); have q50 := (fun (q31 : Reidx q1)
        (q32 : ∀ (i : ShelfModel.Sample), (q2 (q31.run i)).val ^ padicValNat (q2 (q31.run i)).val (q4 (q31.run i)) ≤ q6 (q31.run i)) => have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q2
        (q31.run i)).val) (@Transfer.Prog.models_empty q31.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (HPrime.nat._proof_1 p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q31.stage)
        (@Rep.reidx q1 _ _ p q2 q3 q31))) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _
        (@Transfer.Prog.models_empty q31.stage) (@Rep.reidx q1 _ _ p q2 q3 q31)) (@Rep.reidx q1 _ _ n q4 q5 q31)) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hdigit p n) _ (fun i => padicValNat (q2
        (q31.run i)).val (q4 (q31.run i))) q34 q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q27 _ (fun i => (q2 (q31.run i)).val ^ padicValNat (q2 (q31.run i)).val (q4 (q31.run i)))
        (@Transfer.Prog.models_empty q31.stage) (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q36) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q27) _ q37 :); have q39 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ q33 _ (fun i => Nat.cast ((q2 (q31.run i)).val ^ padicValNat (q2 (q31.run i)).val (q4 (q31.run i)))) (@Transfer.Prog.models_empty q31.stage) q38 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _
        (hlog._proof_1 q33) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog q33) _ (fun i => Real.log (Nat.cast ((q2 (q31.run i)).val ^ padicValNat (q2 (q31.run i)).val (q4 (q31.run i)))))
        (@Transfer.Prog.models_empty q31.stage) q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q6 (q31.run i)) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx q7 q31) :);
        have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast k) _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast k) _ (fun i => Nat.cast (q6 (q31.run i)))
        (@Transfer.Prog.models_empty q31.stage) q43 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hnatCast k)) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog (hnatCast k)) _ (fun i =>
        Real.log (Nat.cast (q6 (q31.run i)))) q41 q45 :); have q47 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q46 :); have q49 := (Transfer.finish _ _ q47 (fun (q48 : ShelfModel.Sample) => q0 (q32 q48)) :);
        (Transfer.doneBase q31.stage _ q49 :) :); (Transfer.dischargeProof _ _ _ h _ q30 q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q51 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℕ) q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q55 :)
      exact Transfer.doneClose _ _ q57); clear p fare_digit_le n k h; intro p n k h)
  have p0 := p.prop.pos
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)

lemma natY_bij {n : ℕˢ} (hn : 0 < n) (h : z.logSize n ≺ₐ[z.G.v] 1) :
    (z.verY s p m m (z.natMat n)).Bijective := by
  apply z.natY_bij_of_digit hs hp hm hn
  have d := z.fare_digit_le (n := n) (k := n) (p := p) (by
    (suffices q0 : ∀ {x14 : ℕ}, (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) x14) → ∀ {p : Nat.Primes}, p.val ^ padicValNat p.val x14 ≤ x14 from (by
        set_option backward.isDefEq.respectTransparency false in
        have q11 := @instPowHy._proof_1 ℕ ℕ NPow.toPow (HPrime.nat p) (hdigit p n)
        have q27 := fun (q15 : ShelfModel.Stage) => have q25 := (fun (q16 : ShelfModel.Sample → Nat.Primes) (q17 : Rep q15 p q16) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q16
          (@Transfer.Prog.models_empty q15) q17 :); have q23 := (fun (q18 : ShelfModel.Sample → ℕ) (q19 : Rep q15 n q18) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q18 q20 q19 :);
          have q22 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => padicValNat ρ.1.2.val ρ.2) _ (fixed ℕ) _ q21 (@Transfer.tr_std q15 Type ℕ) :); (Transfer.doneBase q15 _ q22 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q15 Type ℕ) q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 Type Nat.Primes) q25 :)
        have q41 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q39 := (fun
          (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q38 := (fun
          (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q36 := (fun (q9 : ShelfModel.Sample → Nat.Primes) (q10 : Rep q7.stage p q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ =>
          Nat.Primes) hPrimes _ p _ q9 (@Transfer.Prog.models_empty q7.stage) q10 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 p) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
          (HPrime.nat p) _ (fun i => (q9 i).val) (@Transfer.Prog.models_empty q7.stage) q13 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q27) _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _ q12
          (@Rep.reidx q1 _ _ n q2 q3 q7)) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hdigit p n) _ (fun i => padicValNat (q9 i).val (q2 (q7.run i))) q14 q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
          ℕ) (fixed ℕ) _ (HPrime.nat p ^ hdigit p n) _ (fun i => (q9 i).val ^ padicValNat (q9 i).val (q2 (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q29) :);
          have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q7.run i)) q30 (Rep.reidx q3 q7) :); have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q31 :); have q34 := (fun
          (q33 : ShelfModel.Sample) => @q0 _ (q8 q33) (q9 q33) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q32 q34) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type Nat.Primes) q36 :) :);
          (Transfer.dischargeProof _ _ _ hn _ q6 q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q39 :)
        exact Transfer.doneClose _ _ q41); clear p hp natY_bij n hn h; intro n hn p)
    exact Nat.le_of_dvd hn pow_padicValNat_dvd)
  have nn : 0 ≤ z.fare p (hdigit p n) := by
    unfold fare; push_cast
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := hnatCast (hdigit p n) * HPrime.log p
     let q3 : (Hy ℝ) := hnatCast z.n
     let q4 := q2 / q3
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q9 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
     have q10 := Tropic.Op.scaleMul _ _ _ q9 _ _ (Tropic.Op.divRow q7 (Tropic.Step.one q7) 2) (Tropic.Op.oneRow q7)
     have q11 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
     have q13 := fun (q5 : ¬Tropic.Good q7 true false q9) => Tropic.Op.scalePos q7 q9 1 0 (Tropic.Op.chain _ q9 _ 1 1 _ _ q10 q11) (Tropic.Step.sign_cover _ _ q5)
     have q14 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 0 (fun h => Tropic.Op.sub q7 q9 (HPrime.log p)) (Tropic.fork q7 1 (fun h => HPrime.log p) fun h => q9) }) 2 q9 7 rfl rfl
     have q15 := Tropic.Lin.ofGood _ _ _ (HPrime.log p) _ _ _ q14 (Classical.byContradiction q13)
     have q16 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 0 (fun h => Tropic.Op.sub q7 q9 (HPrime.log p)) (Tropic.fork q7 1 (fun h => HPrime.log p) fun h => q9) }) 0 (Tropic.Op.sub q7 q9 (HPrime.log p)) 7 rfl rfl
     have q17 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q9 (HPrime.log p))) (Tropic.Op.leSub q7 q9 (HPrime.log p)) (And.left (HPrime.log_bounds p))
     have q18 := Tropic.Lin.ofGood _ _ _ (HPrime.log p) _ _ _ q16 q17
     have q19 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 2)) q15 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q18
     have q20 := Tropic.Lin.ofZero _ _ true (HPrime.log p) _ (@Tropic.Lin.radd q7 _ _ _ q16 _ _ (@Tropic.spot_intro q7 _ 1 _ 7 rfl rfl) q9 _ q14 (@Tropic.Op.subRow q7 q9 _))
     let q24 := Tropic.Op.inv q7 q3
     have q26 := fun (q23 : ¬Tropic.Good q7 true false q24) => @Iff.mp (q3 > 0) (¬Tropic.Good q7 true true q3) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q3) (@And.left _ _ (@Settings.on_n _)) (@Iff.mp _ _
       (@Tropic.Step.inv_good q7 q3 q24 rfl _ _) (@Tropic.Step.sign_cover q7 q24 q23))
     have q30 := fun (q1 : ¬0 ≤ q4) => have q28 := (fun (q21 : Tropic.Good q7 true false (HPrime.log p)) => have q22 := (Tropic.Step.prod_sign q7 (hnatCast (hdigit p n)) (HPrime.log p) q2 rfl false false (trop_hnatCast (hdigit p n)) q21 :);
       have q27 := (Tropic.Step.prod_sign q7 q2 q24 q4 (Tropic.Op.divRow q7 q2 q3) false false q22 (Classical.byContradiction q26) :); (q1 q27 :) :);
       (Tropic.Lin.finish q7 ({ base := 7, env := Tropic.fork q7 0 (fun h => Tropic.Op.sub q7 q9 (HPrime.log p)) (Tropic.fork q7 1 (fun h => HPrime.log p) fun h => q9) }) true (HPrime.log p) false (Tropic.Pack.spot (Nat.pow 7 1))
          (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q19) 0 (@Tropic.checked q7 _ _ 7 rfl rfl) q28 :)
     exact Classical.byContradiction q30)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toParams
   let q3 := q2.toSettings
   let q4 := Scale.v q3.G
   let q5 := fare q2 p (hnatCast (hdigit p n))
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 : (Hy ℝ) := hnatCast q3.n
   let q10 := hintCast (hnatCast (hdigit p n)) * HPrime.log p / q9
   let q11 := hlog (hnatCast n) / q9
   let q12 := Tropic.Step.one q8
   let q13 := Tropic.Op.sub q8 q10 q11
   let q14 : (Tropic.Basis q8) := { base := 7, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q11) fun h => q12) (Tropic.fork q8 2 (fun h => q10) fun h => q13) }
   have q16 := @Iff.mp (q5 ≤ logSize q2 n) (Tropic.Good q8 true true q13) (Tropic.Op.leSub q8 q10 q11) d
   have q17 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q8 q14 3 q13 7 rfl rfl) q16
   have q23 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
   let q24 := q3.bar
   have q25 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.u) q24 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
   have q26 := Tropic.Step.cmp_link q8 (Scale.v q3.r) q24 q12 (And.left q23) (Tropic.Step.cmp_z _ _ _ _ q25)
   have q34 := @Iff.mp _ (¬Tropic.Cmp q8 q4 q12 q11) (@Iff.refl _) h
   have q37 := Tropic.checked q8 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
   have q39 := fun (q1 : ¬Much q4 q5 1) => have q22 := (fun (q21 : ¬Tropic.Cmp q8 q4 q12 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q21) :); have q28 := (fun (q20 : Tropic.Good q8 true true q10) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q22) q26 (Tropic.Step.sign_zero q8 q10 nn q20) :); have q30 := (fun (q6 : ¬Tropic.Promo q8 true q10 q11) => have q15 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q14 0 q11 7 rfl rfl) q6 :);
     have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q15 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q17 :); have q19 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 _ _ q10 _
     (@Tropic.Lin.radd q8 _ _ _ (@Tropic.spot_intro q8 _ 3 _ 7 rfl rfl) q11 _ (@Tropic.spot_intro q8 _ 0 q11 7 rfl rfl) q10 _ (@Tropic.spot_intro q8 _ 2 q10 7 rfl rfl) (@Tropic.Op.subRow q8 q10 q11))) _ q18 :);
     (Tropic.Lin.finish q8 q14 true q10 true (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro q8 _ 2 q10 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 0)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q19 0 (@Tropic.checked q8 q14 _ 7 rfl rfl) q28 :) :);
     have q31 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q30) :); have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) q26 :); have q33 := (Tropic.Step.cmp_link _ (Tropic.Step.two q8) _ _ q31 q32 :);
     have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q14 1 q12 7 rfl rfl) _ _ (Tropic.spot_intro q8 q14 2 q10 7 rfl rfl) (Classical.byContradiction q22) q26 (Tropic.Mag.rootMark q8 q4) :); have q36 := (Tropic.Mag.weak _ _ _
     (Tropic.Step.two q8) _ _ (Tropic.spot_intro q8 q14 2 q10 7 rfl rfl) _ _ (Tropic.spot_intro q8 q14 0 q11 7 rfl rfl) q31 q32 (Tropic.Mag.twoMark q8 q4) :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q14 0 q11 7 rfl rfl) _ _ (Tropic.spot_intro q8 q14 1 q12 7 rfl rfl) q34 q33 _ (Tropic.Mag.plus _ _ _ _ q35 _ q36) q37 :); (Tropic.Mag.finish _ _ q38 :)
   exact Classical.byContradiction q39)

end Square.Plates

open NSA Square Growth

namespace Pas

def mahDenom (k : ℕˢ) : ℕˢ := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fun ρ => Int.natAbs (denom (delta% ρ.2))) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) (fixed ℕ) (by
                                  (set_option backward.isDefEq.respectTransparency false in
                                   have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2
                                     (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Int.natAbs (denom ρ.2)) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q6 :)
                                   exact Transfer.doneClose _ _ q8))

end Pas

namespace Square.Plates

open Params
variable {plain : Bool} (z : Plates plain)
set_option synthInstance.maxSize 4096

lemma mah_digit_le (p) {k} (hk : 0 < k) :
    z.fare p (hdigit p (Pas.mahDenom k)) ≤ z.logSize k := by
  apply z.fare_digit_le
  (suffices q0 : ∀ {x6 : ℕ}, (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) x6) → ∀ (p : Nat.Primes), p.val ^ padicValNat p.val (Int.natAbs (Pas.denom x6)) ≤ x6 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q11 := @instPowHy._proof_1 ℕ ℕ NPow.toPow (HPrime.nat p) (hdigit p (Pas.mahDenom k))
      have q27 := fun (q15 : ShelfModel.Stage) => have q25 := (fun (q16 : ShelfModel.Sample → Nat.Primes) (q17 : Rep q15 p q16) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q16
        (@Transfer.Prog.models_empty q15) q17 :); have q23 := (fun (q18 : ShelfModel.Sample → ℕ) (q19 : Rep q15 (Pas.mahDenom k) q18) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Pas.mahDenom k) _ q18 q20 q19 :);
        have q22 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => padicValNat ρ.1.2.val ρ.2) _ (fixed ℕ) _ q21 (@Transfer.tr_std q15 Type ℕ) :); (Transfer.doneBase q15 _ q22 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q15 Type ℕ) q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 Type Nat.Primes) q25 :)
      have q35 := fun (q28 : ShelfModel.Stage) => have q33 := (fun (q29 : ShelfModel.Sample → ℕ) (q30 : Rep q28 k q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q29 (@Transfer.Prog.models_empty q28) q30 :);
        have q32 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Int.natAbs (Pas.denom ρ.2)) _ (fixed ℕ) _ q31 (@Transfer.tr_std q28 Type ℕ) :); (Transfer.doneBase q28 _ q32 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 Type ℕ) q33 :)
      have q52 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q50 := (fun (q2 : ShelfModel.Sample → ℕ)
        (q3 : Rep q1 k q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q49 := (fun (q7 : Reidx q1)
        (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :);
        have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q35) _ q36 :); have q47 := (fun (q9 : ShelfModel.Sample → Nat.Primes) (q10 : Rep q7.stage p q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ p _ q9 (@Transfer.Prog.models_empty q7.stage) q10 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 p) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        (HPrime.nat p) _ (fun i => (q9 i).val) (@Transfer.Prog.models_empty q7.stage) q13 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Pas.mahDenom k) _ (fun i => Int.natAbs (Pas.denom (q2 (q7.run i)))) q12 q37 :);
        have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q27) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hdigit p (Pas.mahDenom k)) _ (fun i => padicValNat (q9 i).val (Int.natAbs
        (Pas.denom (q2 (q7.run i))))) q14 q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p ^ hdigit p (Pas.mahDenom k)) _ (fun i => (q9 i).val ^ padicValNat (q9 i).val (Int.natAbs (Pas.denom (q2
        (q7.run i))))) (@Transfer.Prog.models_empty q7.stage) (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q40) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q7.run i)) q41 (Rep.reidx q3 q7) :);
        have q43 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q42 :); have q45 := (fun (q44 : ShelfModel.Sample) => q0 (q8 q44) (q9 q44) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q43 q45) :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type Nat.Primes) q47 :) :); (Transfer.dischargeProof _ _ _ hk _ q6 q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q50 :)
      exact Transfer.doneClose _ _ q52); clear p k hk; intro k hk p)
  rw [Pas.padic_denom p.prop]
  exact Nat.pow_log_le_self _ hk.ne'

variable [FlightPage z] [HotPage z]

lemma mahY_bij {s p m} (hs : z.Live s) (hp : z.Has p) (hm : z.Valid m)
    {k} (hk : 0 < k) (h : z.logSize k ≺ₐ[z.G.v] 1) :
    (z.verY s p m m (z.natMat (Pas.mahDenom k))).Bijective := by
  apply z.natY_bij_of_digit hs hp hm
  · (suffices q0 : ∀ {x14 : ℕ}, @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (Int.natAbs (Pas.denom x14)) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q12 := fun (q5 : ShelfModel.Stage) => have q10 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q5 k q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q6 (@Transfer.Prog.models_empty q5) q7 :);
          have q9 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Int.natAbs (Pas.denom ρ.2)) _ (fixed ℕ) _ q8 (@Transfer.tr_std q5 Type ℕ) :); (Transfer.doneBase q5 _ q9 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type ℕ) q10 :)
        have q21 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q19 := (fun
          (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q12) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Pas.mahDenom k) _ (fun i => Int.natAbs (Pas.denom (q2 i))) q4 q14 :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 < ρ.2) _ _ q15 :); have q18 := (Transfer.finish _ _ q16 (fun (q17 : ShelfModel.Sample) => @q0 (q2 q17)) :); (Transfer.doneBase q1 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q19 :)
        exact Transfer.doneClose _ _ q21); clear k hk h; intro k); exact Int.natAbs_pos.mpr (Pas.denom_pos k).ne'
  have d := z.mah_digit_le p hk
  have nn : 0 ≤ z.fare p (hdigit p (Pas.mahDenom k)) := by
    unfold fare; push_cast
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := hnatCast (hdigit p (Pas.mahDenom k)) * HPrime.log p
     let q3 : (Hy ℝ) := hnatCast z.n
     let q4 := q2 / q3
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q9 : (Obj.El (fixed ℝ)) := 1 / 2
     have q10 := Tropic.Op.scaleMul _ _ _ q9 _ _ (Tropic.Op.divRow q7 (Tropic.Step.one q7) 2) (Tropic.Op.oneRow q7)
     have q11 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
     have q13 := fun (q5 : ¬Tropic.Good q7 true false q9) => Tropic.Op.scalePos q7 q9 1 0 (Tropic.Op.chain _ q9 _ 1 1 _ _ q10 q11) (Tropic.Step.sign_cover _ _ q5)
     have q14 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 0 (fun h => Tropic.Op.sub q7 q9 (HPrime.log p)) (Tropic.fork q7 1 (fun h => HPrime.log p) fun h => q9) }) 2 q9 7 rfl rfl
     have q15 := Tropic.Lin.ofGood _ _ _ (HPrime.log p) _ _ _ q14 (Classical.byContradiction q13)
     have q16 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 0 (fun h => Tropic.Op.sub q7 q9 (HPrime.log p)) (Tropic.fork q7 1 (fun h => HPrime.log p) fun h => q9) }) 0 (Tropic.Op.sub q7 q9 (HPrime.log p)) 7 rfl rfl
     have q17 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q9 (HPrime.log p))) (Tropic.Op.leSub q7 q9 (HPrime.log p)) (And.left (HPrime.log_bounds p))
     have q18 := Tropic.Lin.ofGood _ _ _ (HPrime.log p) _ _ _ q16 q17
     have q19 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 2)) q15 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q18
     have q20 := Tropic.Lin.ofZero _ _ true (HPrime.log p) _ (@Tropic.Lin.radd q7 _ _ _ q16 _ _ (@Tropic.spot_intro q7 _ 1 _ 7 rfl rfl) q9 _ q14 (@Tropic.Op.subRow q7 q9 _))
     let q24 := Tropic.Op.inv q7 q3
     have q26 := fun (q23 : ¬Tropic.Good q7 true false q24) => @Iff.mp (q3 > 0) (¬Tropic.Good q7 true true q3) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q3) (@And.left _ _ (@Settings.on_n _)) (@Iff.mp _ _
       (@Tropic.Step.inv_good q7 q3 q24 rfl _ _) (@Tropic.Step.sign_cover q7 q24 q23))
     have q30 := fun (q1 : ¬0 ≤ q4) => have q28 := (fun (q21 : Tropic.Good q7 true false (HPrime.log p)) => have q22 := (Tropic.Step.prod_sign q7 (hnatCast (hdigit p (Pas.mahDenom k))) (HPrime.log p) q2 rfl false false (trop_hnatCast
       (hdigit p (Pas.mahDenom k))) q21 :); have q27 := (Tropic.Step.prod_sign q7 q2 q24 q4 (Tropic.Op.divRow q7 q2 q3) false false q22 (Classical.byContradiction q26) :); (q1 q27 :) :);
       (Tropic.Lin.finish q7 ({ base := 7, env := Tropic.fork q7 0 (fun h => Tropic.Op.sub q7 q9 (HPrime.log p)) (Tropic.fork q7 1 (fun h => HPrime.log p) fun h => q9) }) true (HPrime.log p) false (Tropic.Pack.spot (Nat.pow 7 1))
          (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q19) 0 (@Tropic.checked q7 _ _ 7 rfl rfl) q28 :)
     exact Classical.byContradiction q30)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toParams
   let q3 := q2.toSettings
   let q4 := Scale.v q3.G
   let q5 := fare q2 p (hnatCast (hdigit p (Pas.mahDenom k)))
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 : (Hy ℝ) := hnatCast q3.n
   let q10 := hintCast (hnatCast (hdigit p (Pas.mahDenom k))) * HPrime.log p / q9
   let q11 := hlog (hnatCast k) / q9
   let q12 := Tropic.Step.one q8
   let q13 := Tropic.Op.sub q8 q10 q11
   let q14 : (Tropic.Basis q8) := { base := 7, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q11) fun h => q12) (Tropic.fork q8 2 (fun h => q10) fun h => q13) }
   have q16 := @Iff.mp (q5 ≤ logSize q2 k) (Tropic.Good q8 true true q13) (Tropic.Op.leSub q8 q10 q11) d
   have q17 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q8 q14 3 q13 7 rfl rfl) q16
   have q23 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
   let q24 := q3.bar
   have q25 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.u) q24 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
   have q26 := Tropic.Step.cmp_link q8 (Scale.v q3.r) q24 q12 (And.left q23) (Tropic.Step.cmp_z _ _ _ _ q25)
   have q34 := @Iff.mp _ (¬Tropic.Cmp q8 q4 q12 q11) (@Iff.refl _) h
   have q37 := Tropic.checked q8 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
   have q39 := fun (q1 : ¬Much q4 q5 1) => have q22 := (fun (q21 : ¬Tropic.Cmp q8 q4 q12 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q21) :); have q28 := (fun (q20 : Tropic.Good q8 true true q10) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q22) q26 (Tropic.Step.sign_zero q8 q10 nn q20) :); have q30 := (fun (q6 : ¬Tropic.Promo q8 true q10 q11) => have q15 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q14 0 q11 7 rfl rfl) q6 :);
     have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q15 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q17 :); have q19 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 _ _ q10 _
     (@Tropic.Lin.radd q8 _ _ _ (@Tropic.spot_intro q8 _ 3 _ 7 rfl rfl) q11 _ (@Tropic.spot_intro q8 _ 0 q11 7 rfl rfl) q10 _ (@Tropic.spot_intro q8 _ 2 q10 7 rfl rfl) (@Tropic.Op.subRow q8 q10 q11))) _ q18 :);
     (Tropic.Lin.finish q8 q14 true q10 true (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro q8 _ 2 q10 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 0)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q19 0 (@Tropic.checked q8 q14 _ 7 rfl rfl) q28 :) :);
     have q31 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q30) :); have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) q26 :); have q33 := (Tropic.Step.cmp_link _ (Tropic.Step.two q8) _ _ q31 q32 :);
     have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q14 1 q12 7 rfl rfl) _ _ (Tropic.spot_intro q8 q14 2 q10 7 rfl rfl) (Classical.byContradiction q22) q26 (Tropic.Mag.rootMark q8 q4) :); have q36 := (Tropic.Mag.weak _ _ _
     (Tropic.Step.two q8) _ _ (Tropic.spot_intro q8 q14 2 q10 7 rfl rfl) _ _ (Tropic.spot_intro q8 q14 0 q11 7 rfl rfl) q31 q32 (Tropic.Mag.twoMark q8 q4) :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q14 0 q11 7 rfl rfl) _ _ (Tropic.spot_intro q8 q14 1 q12 7 rfl rfl) q34 q33 _ (Tropic.Mag.plus _ _ _ _ q35 _ q36) q37 :); (Tropic.Mag.finish _ _ q38 :)
   exact Classical.byContradiction q39)

end Square.Plates
end OAI.NumberTheory.RankCircuits
