-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: station refactoring. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.FlightPage
public import OAI.NumberTheory.RankCircuits.Place.API

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Params
open Classical
set_option synthInstance.maxSize 4096
variable (z : Params)

theorem okLocal_atPrime {p A} : z.OkLocal (z.atPrime p A) ↔
    ∀ σ, z.k.IntegralAt p (A σ) := by
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : Type) {A : Gal(capture.K/ℚ) → Matrix capture_1 capture_1 capture.K}, (∀ (v : FinEmb capture.K p) (σ : Gal(capture.K/ℚ)) (i j : capture_1), ‖DFunLike.coe v
     (DFunLike.coe σ ((fun x => A) v σ i j))‖ ≤ 1) ↔ ∀ (σ : Gal(capture.K/ℚ)) (v : FinEmb capture.K p) (i j : capture_1), ‖DFunLike.coe v (A σ i j)‖ ≤ 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed StationField
      let q5 := z.k
      let q10 := GermKit.U.standard Type
      let q11 := z.L
      let q14 := NF.Gal q5
      have q64 := fun (q1 : ShelfModel.Stage) => have q62 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q14 _ (fun i => Gal((q2 i).K/ℚ))
        (@Transfer.Prog.models_empty q1) q13 :); have q60 := (fun (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q1 p q6) => have q58 := (fun (q8 : ShelfModel.Sample → Type) (q9 : Rep q1 q11 q8) => have q16 := (Transfer.Prog.models_push _
        (fun ρ => Type) q10 _ q11 _ q8 (@Transfer.Prog.models_empty q1) q9 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ q8 q16 q9 :); have q18 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ q5 _ q2 q17 q3 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (mat z) _ (fun i => Matrix (q8 i)
        (q8 i) (q2 i).K) q15 q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q57 := (fun (q22 : Reidx q1) (q23 : (i : ShelfModel.Sample) → Gal((q2 (q22.run i)).K/ℚ) → Matrix (q8 (q22.run i)) (q8
        (q22.run i)) (q2 (q22.run i)).K) (q24 : Rep q22.stage A q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q3 q22) :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q22.run i)) q25 (Rep.reidx q7 q22) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ z.L _ (fun i => q8 (q22.run i)) q26
        (Rep.reidx q9 q22) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (atPrime._proof_1 z p A) _ (@Transfer.Prog.models_push _ _ _ _ _ A _ q23 q27 q24) :); have q29 := (@Transfer.Prog.models_push q22.stage
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) (fun ρ => FinEmb ρ.1.1.2.K ρ.1.2 → Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K) (localMat z p) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes)
        (fun ρ => Type) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) p) q11) (atPrime z p A) (fun i =>
        ⟨⟨⟨PUnit.unit, q2 (q22.run i)⟩, q6 (q22.run i)⟩, q8 (q22.run i)⟩) (fun i x => q23 i) q27 q28 :); have q30 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (v : FinEmb ρ.1.1.1.2.K ρ.1.1.2) (σ : Gal(ρ.1.1.1.2.K/ℚ))
        (i j : ρ.1.2), ‖DFunLike.coe v (DFunLike.coe σ (ρ.2 v σ i j))‖ ≤ 1) _ _ q29 :); have q50 := (fun (q31 : Obj.El q14) (q32 : Reidx q22.stage) (q33 : (i : ShelfModel.Sample) → Gal((q2 (q22.run (q32.run i))).K/ℚ))
        (q34 : Rep q32.stage q31 q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q22.run (q32.run i))) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx q3 q22) q32) :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q22.run (q32.run i))) q35 (Rep.reidx (Rep.reidx q7 q22) q32) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _
        (fun i => q8 (q22.run (q32.run i))) q36 (Rep.reidx (Rep.reidx q9 q22) q32) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => q8 (q22.run (q32.run i))) q37 (Rep.reidx (Rep.reidx q9 q22) q32) :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => q8 (q22.run (q32.run i))) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx q9 q22) q32) :); have q40 := (Transfer.Prog.models_push _
        (fun ρ => Type) q10 _ q11 _ (fun i => q8 (q22.run (q32.run i))) q39 (Rep.reidx (Rep.reidx q9 q22) q32) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q22.run (q32.run i))) q40 (Rep.reidx
        (Rep.reidx q3 q22) q32) :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q14 _ (fun i => Gal((q2 (q22.run
        (q32.run i))).K/ℚ)) (@Transfer.Prog.models_empty q32.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q35) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (mat z) _ (fun i => Matrix (q8 (q22.run (q32.run i))) (q8
        (q22.run (q32.run i))) (q2 (q22.run (q32.run i))).K) q43 q42 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q14 (mat z)) _ A _ (fun i => q23 (q32.run i)) q44 (@Rep.reidx _ _ _ A q23 q24 q32) :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q14 _ q31 _ q33 q45 q34 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q14 (mat z) A q31) _ q46 :); have q48 := (@Transfer.Prog.models_push q32.stage
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.1.2.K) (NF.mat q5 q11 q11) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) (fun ρ =>
        Type) q10 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => Type) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty q5) p) q11) q11) (ieval A q31) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q22.run (q32.run i))⟩, q6 (q22.run (q32.run i))⟩, q8 (q22.run (q32.run i))⟩, q8 (q22.run (q32.run i))⟩) (fun i => q23 (q32.run i)
        (q33 i)) q38 q47 :); (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (v : FinEmb ρ.1.1.1.1.2.K ρ.1.1.1.2) (i : ρ.1.1.2) (j : ρ.1.2), ‖DFunLike.coe v (ρ.2 i j)‖ ≤ 1) _ _ q48 :) :); have q51 := (Transfer.tr_all q14 _ (fun σ =>
        NF.IntegralAt q5 p (ieval A σ)) (fun i σ => ∀ (v : FinEmb (q2 (q22.run i)).K (q6 (q22.run i))) (i_1 j : q8 (q22.run i)), ‖DFunLike.coe v (q23 i σ i_1 j)‖ ≤ 1) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q3 q22))) q50 :); have q52 := (Transfer.tr_iff (OkLocal z (atPrime z p A)) _ _ _ q30 q51 :); have q55 := (fun (q53 : ShelfModel.Sample) => @q0 (q2
        (q22.run q53)) (q6 (q22.run q53)) (q8 (q22.run q53)) (q23 q53) :); (Transfer.doneBase q22.stage _ (Transfer.finish _ _ q52 q55) :) :); (Transfer.discharge _ _ (branch z) _ _ q21 q57 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 (Type 1) Type) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q62 :)
      exact Transfer.doneClose _ _ q64); clear p A; intro capture p capture A)
  constructor
  · intro h σ v i j
    have e := h (v.comp σ.symm.toRingEquiv.toRingHom) σ i j
    change ‖v (σ.symm (σ _))‖ ≤ 1 at e
    simpa using e
  · intro h v σ i j
    exact h σ (v.comp σ.toRingEquiv.toRingHom) i j

theorem okLocal_vertical {p A} :
    z.OkLocal (z.vertical p A) ↔ z.k.IntegralAt p A := by
  rw [vertical, okLocal_atPrime]
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : Type) {A : Matrix capture_1 capture_1 capture.K}, (∀ (σ : Gal(capture.K/ℚ)) (v : FinEmb capture.K p) (i j : capture_1), ‖DFunLike.coe v ((fun x =>
     A) σ i j)‖ ≤ 1) ↔ ∀ (v : FinEmb capture.K p) (i j : capture_1), ‖DFunLike.coe v (A i j)‖ ≤ 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed StationField
      let q5 := z.k
      let q10 := GermKit.U.standard Type
      let q11 := z.L
      let q20 := NF.Gal q5
      let q38 := NF.mat q5 q11 q11
      have q61 := fun (q1 : ShelfModel.Stage) => have q59 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q57 := (fun (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q1 p q6) => have q55 := (fun
        (q8 : ShelfModel.Sample → Type) (q9 : Rep q1 q11 q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ q8 (@Transfer.Prog.models_empty q1) q9 :); have q13 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q10 _ q11 _ q8 q12 q9 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ q2 q13 q3 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q14 :); have q54 := (fun
        (q16 : Reidx q1) (q17 : (i : ShelfModel.Sample) → Matrix (q8 (q16.run i)) (q8 (q16.run i)) (q2 (q16.run i)).K) (q18 : Rep q16.stage A q17) => have q41 := (fun (q19 : Obj.El q20) (q21 : Reidx q16.stage)
        (q22 : (i : ShelfModel.Sample) → Gal((q2 (q16.run (q21.run i))).K/ℚ)) (q23 : Rep q21.stage q19 q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q16.run (q21.run i)))
        (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx q3 q16) q21) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q16.run (q21.run i))) q24 (Rep.reidx
        (Rep.reidx q7 q16) q21) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => q8 (q16.run (q21.run i))) q25 (Rep.reidx (Rep.reidx q9 q16) q21) :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q10 _ q11 _ (fun i => q8 (q16.run (q21.run i))) q26 (Rep.reidx (Rep.reidx q9 q16) q21) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => q8 (q16.run (q21.run i)))
        (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx q9 q16) q21) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => q8 (q16.run (q21.run i))) q28 (Rep.reidx (Rep.reidx q9 q16) q21) :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q16.run (q21.run i))) q29 (Rep.reidx (Rep.reidx q3 q16) q21) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q20 _ (fun i => Gal((q2 (q16.run (q21.run i))).K/ℚ)) (@Transfer.Prog.models_empty q21.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ q24) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (mat z) _ (fun i => Matrix (q8 (q16.run (q21.run i))) (q8 (q16.run (q21.run i))) (q2 (q16.run
        (q21.run i))).K) q32 q31 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (vert._proof_1 z A) _ (@Transfer.Prog.models_push _ _ _ _ _ A _ _ (@Transfer.Prog.models_push _ _ _ q10 _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx q3 q16) q21)) (Rep.reidx (Rep.reidx q9 q16) q21)) (@Rep.reidx _ _ _ A q17 q18 q21)) :); have q35 := (@Transfer.Prog.models_push q21.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q20 (mat z)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q10 Transfer.Prog.empty q20) (mat z))
        (vert z A) (fun i => ⟨⟨PUnit.unit, Gal((q2 (q16.run (q21.run i))).K/ℚ)⟩, Matrix (q8 (q16.run (q21.run i))) (q8 (q16.run (q21.run i))) (q2 (q16.run (q21.run i))).K⟩) (fun i x => q17 (q21.run i)) q33 q34 :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q20 _ q19 _ q22 q35 q23 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q20 (mat z) (vert z A) q19) _ q36 :);
        have q39 := (@Transfer.Prog.models_push q21.stage ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.1.2.K) q38 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) (fun ρ => Type) q10 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => Type) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) p) q11) q11) (ieval (vert z A) q19) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q16.run (q21.run i))⟩, q6 (q16.run (q21.run i))⟩, q8
        (q16.run (q21.run i))⟩, q8 (q16.run (q21.run i))⟩) (fun i => q17 (q21.run i)) q27 q37 :); (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (v : FinEmb ρ.1.1.1.1.2.K ρ.1.1.1.2) (i : ρ.1.1.2) (j : ρ.1.2), ‖DFunLike.coe v
        (ρ.2 i j)‖ ≤ 1) _ _ q39 :) :); have q42 := (Transfer.tr_all q20 _ (fun σ => NF.IntegralAt q5 p (ieval (vert z A) σ)) (fun i σ => ∀ (v : FinEmb (q2 (q16.run i)).K (q6 (q16.run i))) (i_1 j : q8 (q16.run i)), ‖DFunLike.coe v
        (q17 i i_1 j)‖ ≤ 1) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ _ q2 q3 q16))) q41 :); have q43 := (Transfer.Prog.models_push _
        (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q16.run i)) q43
        (Rep.reidx q7 q16) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => q8 (q16.run i)) q44 (Rep.reidx q9 q16) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => q8
        (q16.run i)) q45 (Rep.reidx q9 q16) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.1.2.K) q38 _ A _ q17 q46 q18 :); have q48 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∀ (v : FinEmb ρ.1.1.1.1.2.K ρ.1.1.1.2) (i : ρ.1.1.2) (j : ρ.1.2), ‖DFunLike.coe v (ρ.2 i j)‖ ≤ 1) _ _ q47 :); have q49 := (Transfer.tr_iff _ (NF.IntegralAt q5 p A) _ _ q42 q48 :); have q52 := (fun (q50 : ShelfModel.Sample) => @q0
        (q2 (q16.run q50)) (q6 (q16.run q50)) (q8 (q16.run q50)) (q17 q50) :); (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q49 q52) :) :); (Transfer.discharge _ _ (mat z) _ _ q15 q54 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 (Type 1) Type) q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q59 :)
      exact Transfer.doneClose _ _ q61); clear p A; intro capture p capture A); simp

theorem OK.integralAt {z A} (h : OK z A) (p) : z.k.IntegralAt p A := by
  (suffices q0 : ∀ (capture : StationField) (capture_1 : Type) {A : Matrix capture_1 capture_1 capture.K}, Integral A → ∀ (p : Nat.Primes) (v : FinEmb capture.K p) (i j : capture_1), ‖DFunLike.coe v (A i j)‖ ≤ 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := z.k
      let q7 := z.L
      let q18 := NF.mat q4 q7 q7
      have q42 := fun (q1 : ShelfModel.Stage) => have q40 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4 q2) => have q38 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 q7 q5) => have q8 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ q5 q8 q6 :);
        have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ q2 q9 q3 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q10 :); have q37 := (fun (q12 : Reidx q1)
        (q13 : (i : ShelfModel.Sample) → Matrix (q5 (q12.run i)) (q5 (q12.run i)) (q2 (q12.run i)).K) (q14 : Rep q12.stage A q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ (fun i => q2
        (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => q5 (q12.run i)) q15 (Rep.reidx q6 q12) :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => q5 (q12.run i)) q16 (Rep.reidx q6 q12) :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q18 _ A _ q13 q17 q14 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => Integral ρ.2) _ _ q19 :); have q36 := (fun (q21 : Reidx q12.stage) (q22 : ∀ (i : ShelfModel.Sample), Integral (q13
        (q21.run i))) => have q25 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ (fun i => q2 (q12.run (q21.run i))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx q3 q12) q21) :);
        have q34 := (fun (q23 : ShelfModel.Sample → Nat.Primes) (q24 : Rep q21.stage p q23) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q23 q25 q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ q7 _ (fun i => q5 (q12.run (q21.run i))) q26 (Rep.reidx (Rep.reidx q6 q12) q21) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => q5 (q12.run
        (q21.run i))) q27 (Rep.reidx (Rep.reidx q6 q12) q21) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.1.2.K) q18 _ A _ (fun i => q13 (q21.run i)) q28 (@Rep.reidx _ _ _ A q13 q14 q21) :);
        have q30 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (v : FinEmb ρ.1.1.1.1.2.K ρ.1.1.1.2) (i : ρ.1.1.2) (j : ρ.1.2), ‖DFunLike.coe v (ρ.2 i j)‖ ≤ 1) _ _ q29 :); have q32 := (fun (q31 : ShelfModel.Sample) => q0 _ _ (q22 q31)
        (q23 q31) :); (Transfer.doneBase q21.stage _ (Transfer.finish (NF.IntegralAt q4 p A) _ q30 q32) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21.stage Type Nat.Primes) q34 :) :);
        (Transfer.dischargeProof _ _ _ h _ q20 q36 :) :); (Transfer.discharge _ _ (mat z) _ _ q11 q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q38 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q40 :)
      exact Transfer.doneClose _ _ q42); clear A h p; intro capture capture A h p)
  exact fun v i j => finEmb_norm_le_one v ⟨_, h i j⟩

theorem OkB.okLocal {z A} (h : OkB z A) (p) : z.OkLocal (z.atPrime p A) :=
  (z.okLocal_atPrime).mpr (fun σ => (h σ).integralAt p)

theorem coherent_vertical (p A) : z.Coherent (z.vertical p A) := by
  (suffices q0 : ∀ (capture : StationField) (p : Nat.Primes) (capture_1 : Type) (A : Matrix capture_1 capture_1 capture.K) (v : FinEmb capture.K p) (g : Gal(capture.K/ℚ)) (σ : Gal(capture.K/ℚ)), IsInertia v g → (fun x x_1 => A) v
     (g * σ) = (fun x x_1 => A) v σ from (by
      set_option backward.isDefEq.respectTransparency false in
      have q34 := fun (q1 : ShelfModel.Stage) => have q32 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q30 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q28 := (fun
        (q6 : ShelfModel.Sample → Type) (q7 : Rep q1 z.L q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ q6 q8 q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2 q9 q3 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q10 :); have q27 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → Matrix (q6 (q12.run i)) (q6 (q12.run i)) (q2 (q12.run i)).K) (q14 : Rep q12.stage A q13) =>
        have q15 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q16 := (Transfer.Prog.models_push _
        (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q12.run i)) q15 (Rep.reidx q5 q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q6 (q12.run i)) q16 (Rep.reidx q7 q12) :);
        have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (vert._proof_1 z A) _ (@Transfer.Prog.models_push _ _ _ _ _ A _ q13 (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q15 (Rep.reidx q7 q12)) q14) :);
        have q19 := (@Transfer.Prog.models_push q12.stage ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) (fun ρ => Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K) (branch z) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
        (fixed StationField) Transfer.Prog.empty z.k) p) z.L) (vert z A) (fun i => ⟨⟨⟨PUnit.unit, q2 (q12.run i)⟩, q4 (q12.run i)⟩, q6 (q12.run i)⟩) (fun i x => q13 i) q17 q18 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _
        (atPrime._proof_1 z p (vert z A)) _ q19 :); have q21 := (@Transfer.Prog.models_push q12.stage ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) (fun ρ =>
        FinEmb ρ.1.1.2.K ρ.1.2 → Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K) (localMat z p) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.L) (vertical z p A) (fun i => ⟨⟨⟨PUnit.unit, q2 (q12.run i)⟩, q4
        (q12.run i)⟩, q6 (q12.run i)⟩) (fun i x x_1 => q13 i) q17 q20 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (v : FinEmb ρ.1.1.1.2.K ρ.1.1.2) (g : Gal(ρ.1.1.1.2.K/ℚ)) (σ : Gal(ρ.1.1.1.2.K/ℚ)), IsInertia v g → ρ.2 v
        (g * σ) = ρ.2 v σ) _ _ q21 :); have q25 := (fun (q23 : ShelfModel.Sample) => q0 (q2 (q12.run q23)) (q4 (q12.run q23)) (q6 (q12.run q23)) (q13 q23) :); have q26 := (Transfer.finish (Coherent z (vertical z p A)) _ q22 q25 :);
        (Transfer.doneBase q12.stage _ q26 :) :); (Transfer.discharge _ _ (mat z) _ _ q11 q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type Nat.Primes) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q32 :)
      exact Transfer.doneClose _ _ q34); clear p A; intro capture p capture A); intros; rfl

theorem coherent_unram [PlaceAPI] {p} (h : ¬ z.k.Ram p) (A : z.localMat p) :
    z.Coherent A := by
  (suffices q0 : ∀ {p : Nat.Primes} (capture : StationField), ¬Nat.cast p.val ∣ NumberField.discr capture.K → ∀ (capture_1 : Type) (A : FinEmb capture.K p → Gal(capture.K/ℚ) → Matrix capture_1 capture_1 capture.K) (v : FinEmb capture.K p)
     (g : Gal(capture.K/ℚ)) (σ : Gal(capture.K/ℚ)), IsInertia v g → A v (g * σ) = A v σ from (by
      set_option backward.isDefEq.respectTransparency false in
      have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → Nat.Primes) (q3 : Rep q1 p q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q44 := (fun (q4 : ShelfModel.Sample → StationField) (q5 : Rep q1 z.k q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q4 q6 q5 :);
        have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => Nat.cast ρ.1.2.val ∣ NumberField.discr ρ.2.K) _ _ q7 :); have q42 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), ¬Nat.cast (q2 (q9.run i)).val ∣ NumberField.discr (q4
        (q9.run i)).K) => have q13 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q4 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :);
        have q14 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ (fun i => q2 (q9.run i)) q13 (Rep.reidx q3 q9) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q14 :);
        have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NF.fin z.k p) _ (fun i => FinEmb (q4 (q9.run i)).K (q2 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q15 :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NF.Gal z.k) _ (fun i => Gal((q4 (q9.run i)).K/ℚ)) (@Transfer.Prog.models_empty q9.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q13) :);
        have q40 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q9.stage z.L q11) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ q11 (@Transfer.Prog.models_empty q9.stage) q12 :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ q11 q17 q12 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q4 (q9.run i)) q18
        (Rep.reidx q5 q9) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (mat z) _ (fun i => Matrix
        (q11 i) (q11 i) (q4 (q9.run i)).K) q21 q20 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (branch z) _ (fun i =>
        Gal((q4 (q9.run i)).K/ℚ) → Matrix (q11 i) (q11 i) (q4 (q9.run i)).K) q16 q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q38 := (fun (q26 : Reidx q9.stage)
        (q27 : (i : ShelfModel.Sample) → FinEmb (q4 (q9.run (q26.run i))).K (q2 (q9.run (q26.run i))) → Gal((q4 (q9.run (q26.run i))).K/ℚ) → Matrix (q11 (q26.run i)) (q11 (q26.run i)) (q4 (q9.run (q26.run i))).K)
        (q28 : Rep q26.stage A q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q4 (q9.run (q26.run i))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx
        (Rep.reidx q5 q9) q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q2 (q9.run (q26.run i))) q29 (Rep.reidx (Rep.reidx q3 q9) q26) :); have q31 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ z.L _ (fun i => q11 (q26.run i)) q30 (Rep.reidx q12 q26) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => FinEmb ρ.1.1.2.K ρ.1.2 → Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K)
        (localMat z p) _ A _ q27 q31 q28 :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (v : FinEmb ρ.1.1.1.2.K ρ.1.1.2) (g : Gal(ρ.1.1.1.2.K/ℚ)) (σ : Gal(ρ.1.1.1.2.K/ℚ)), IsInertia v g → ρ.2 v (g * σ) = ρ.2 v σ) _ _ q32 :);
        have q36 := (fun (q34 : ShelfModel.Sample) => q0 _ (q10 (q26.run q34)) (q11 (q26.run q34)) (q27 q34) :); (Transfer.doneBase q26.stage _ (Transfer.finish (Coherent z A) _ q33 q36) :) :); (Transfer.discharge _ _
        (localMat z p) _ _ q25 q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage (Type 1) Type) q40 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not (NF.Ram z.k p) _ q8) q42 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q46 :)
      exact Transfer.doneClose _ _ q48); clear p h A; intro p capture h capture A)
  intro v g σ i
  rw [(PlaceAPI.unram_iff v).mp h g i, one_mul]

theorem vertical_one (p) : z.vertical p 1 = 1 := by (suffices q0 : ∀ (capture : StationField), ∀ (x4 : Nat.Primes), ∀ (x5 : Type), @Eq ((FinEmb capture.K x4) → (@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _
                                                       (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x5 x5 capture.K) (fun x x_1 => 1) 1 from (by
                                                        set_option backward.isDefEq.respectTransparency false in
                                                        let q4 := z.k
                                                        have q18 := NF.instOneElArrMat_1._proof_1 q4 (NF.fin q4 p) (NF.Gal q4) z.L
                                                        have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4 q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ =>
                                                          StationField) (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ q2
                                                          (@Transfer.Prog.models_empty q1) q3 :); have q32 := (fun (q5 : ShelfModel.Sample → Nat.Primes) (q6 : Rep q1 p q5) => have q10 := (Transfer.Prog.models_push _ (fun ρ =>
                                                          Nat.Primes) hPrimes _ p _ q5 q9 q6 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ q5 q19 q6 :); have q21 := (Transfer.Prog.rep_readType _
                                                          (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NF.fin q4 p) _ (fun i => FinEmb (q2 i).K (q5 i))
                                                          (@Transfer.Prog.models_empty q1) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NF.Gal q4) _ (fun i => Gal((q2 i).K/ℚ)) q22
                                                          (@Transfer.Prog.rep_readType q1 _ _ _ _ q19) :); have q30 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 z.L q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                          (GermKit.U.standard Type) _ z.L _ q7 q10 q8 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElMat._proof_1 q4 z.L) _ (@Transfer.Prog.models_push q1 _ _ _ _ q4 _ q2
                                                          (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q7 (@Transfer.Prog.models_empty q1) q8) q3) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                          (GermKit.U.standard Type) _ z.L _ q7 q9 q8 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ρ.1.2.K) (mat z) _ 1 _ (fun i => 1) q13 q12 :);
                                                          have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (vert._proof_1 z 1) _ q14 :); have q16 := (@Transfer.Prog.models_push q1
                                                          ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) (fun ρ => Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K) (branch z) (Transfer.Prog.push
                                                          ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
                                                          (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty q4) p) z.L) (vert z 1) (fun i => ⟨⟨⟨PUnit.unit, q2 i⟩, q5 i⟩, q7 i⟩) (fun i x =>
                                                          1) q11 q15 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (atPrime._proof_1 z p (vert z 1)) _ q16 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                          (GermKit.U.standard Type) _ z.L _ q7 q23 q8 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ q2 q24 q3 :);
                                                          have q26 := (Transfer.tr_eq _ _ (vertical z p 1) _ _ _ q17 (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q25) :); have q28 := (fun (q27 : ShelfModel.Sample) => q0 (q2 q27) (q5 q27)
                                                          (q7 q27) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q26 q28) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q30 :) :);
                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q34 :)
                                                        exact Transfer.doneClose _ _ q36); clear p; intro capture p capture); rfl
theorem vertical_zero (p) : z.vertical p 0 = 0 := by (suffices q0 : ∀ (capture : StationField), ∀ (x4 : Nat.Primes), ∀ (x5 : Type), @Eq ((FinEmb capture.K x4) → (@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _
                                                        (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x5 x5 capture.K) (fun x x_1 => 0) 0 from (by
                                                         set_option backward.isDefEq.respectTransparency false in
                                                         let q4 := z.k
                                                         let q9 := z.L
                                                         have q19 := NF.instZeroElArrMat_1._proof_1 q4 (NF.fin q4 p) (NF.Gal q4) q9
                                                         have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4 q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           StationField) (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ q2
                                                           (@Transfer.Prog.models_empty q1) q3 :); have q33 := (fun (q5 : ShelfModel.Sample → Nat.Primes) (q6 : Rep q1 p q5) => have q11 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Nat.Primes) hPrimes _ p _ q5 q10 q6 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ q5 q20 q6 :);
                                                           have q22 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                                           (NF.fin q4 p) _ (fun i => FinEmb (q2 i).K (q5 i)) (@Transfer.Prog.models_empty q1) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                                           (NF.Gal q4) _ (fun i => Gal((q2 i).K/ℚ)) q23 (@Transfer.Prog.rep_readType q1 _ _ _ _ q20) :); have q31 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 q9 q7) =>
                                                           have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ q7 q11 q8 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
                                                           (NF.instZeroElMat._proof_1 q4 q9 q9) _ (@Transfer.Prog.models_push q1 _ _ _ _ q4 _ q2 (@Transfer.Prog.models_push q1 _ _ _ _ q9 _ q7 (@Transfer.Prog.models_push q1
                                                           (PUnit.{1}) _ _ _ q9 _ q7 (@Transfer.Prog.models_empty q1) q8) q8) q3) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ q7 q10 q8 :);
                                                           have q15 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ρ.1.2.K) (mat z) _ 0 _ (fun i => 0) q14 q13 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _
                                                           (vert._proof_1 z 0) _ q15 :); have q17 := (@Transfer.Prog.models_push q1 ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) (fun ρ =>
                                                           Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K) (branch z) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => Type) (GermKit.U.standard Type)
                                                           (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
                                                           (fixed StationField) Transfer.Prog.empty q4) p) q9) (vert z 0) (fun i => ⟨⟨⟨PUnit.unit, q2 i⟩, q5 i⟩, q7 i⟩) (fun i x => 0) q12 q16 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
                                                           (atPrime._proof_1 z p (vert z 0)) _ q17 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q9 _ q7 q24 q8 :);
                                                           have q26 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ q2 q25 q3 :); have q27 := (Transfer.tr_eq _ _ (vertical z p 0) _ _ _ q18
                                                           (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q26) :); have q29 := (fun (q28 : ShelfModel.Sample) => q0 (q2 q28) (q5 q28) (q7 q28) :); (Transfer.doneBase q1 _
                                                           (Transfer.finish _ _ q27 q29) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q31 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                           (@Transfer.tr_std q1 Type Nat.Primes) q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q35 :)
                                                         exact Transfer.doneClose _ _ q37); clear p; intro capture p capture); rfl
theorem vertical_add (p A B) :
    z.vertical p (A+B) = z.vertical p A + z.vertical p B := by (suffices q0 : ∀ (capture : StationField) (p : Nat.Primes) (capture_1 : Type) (A B : Matrix capture_1 capture_1 capture.K), (fun (x : FinEmb capture.K p)
                                                                  (x_1 : Gal(capture.K/ℚ)) => A + B) = (fun (x : FinEmb capture.K p) (x_1 : Gal(capture.K/ℚ)) => A) + fun (x : FinEmb capture.K p) (x_1 : Gal(capture.K/ℚ)) => B from (by
                                                                   set_option backward.isDefEq.respectTransparency false in
                                                                   let q4 := fixed StationField
                                                                   let q5 := z.k
                                                                   let q10 := z.L
                                                                   let q28 := NF.mat q5 q10 q10
                                                                   let q40 := NF.fin q5 p
                                                                   let q41 := NF.Gal q5
                                                                   have q42 := NF.instAddElArrMat_1._proof_1 q5 q40 q41 q10 (vertical z p A) (vertical z p B)
                                                                   let q50 := Arr q40 (Arr q41 q28)
                                                                   have q69 := fun (q1 : ShelfModel.Stage) => have q67 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q65 := (fun
                                                                     (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q1 p q6) => have q63 := (fun (q8 : ShelfModel.Sample → Type) (q9 : Rep q1 q10 q8) =>
                                                                     have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ q8 (@Transfer.Prog.models_empty q1) q9 :);
                                                                     have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ q8 q11 q9 :); have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                     StationField) q4 _ q5 _ q2 q12 q3 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q13 :); have q62 := (fun (q15 : Reidx q1)
                                                                     (q16 : (i : ShelfModel.Sample) → Matrix (q8 (q15.run i)) (q8 (q15.run i)) (q2 (q15.run i)).K) (q17 : Rep q15.stage A q16) => have q18 := (Transfer.Prog.models_push _
                                                                     (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => q8 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q9 q15) :);
                                                                     have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => q8 (q15.run i)) q18 (Rep.reidx q9 q15) :);
                                                                     have q20 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q15.run i)) q19 (Rep.reidx q3 q15) :); have q21 := (Transfer.Prog.rep_readType _
                                                                     (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q20 :); have q61 := (fun (q22 : Reidx q15.stage) (q23 : (i : ShelfModel.Sample) → Matrix (q8 (q15.run (q22.run i))) (q8 (q15.run
                                                                     (q22.run i))) (q2 (q15.run (q22.run i))).K) (q24 : Rep q22.stage B q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2
                                                                     (q15.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx q3 q15) q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                     Nat.Primes) hPrimes _ p _ (fun i => q6 (q15.run (q22.run i))) q25 (Rep.reidx (Rep.reidx q7 q15) q22) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                     (GermKit.U.standard Type) _ z.L _ (fun i => q8 (q15.run (q22.run i))) q26 (Rep.reidx (Rep.reidx q9 q15) q22) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                     (GermKit.U.standard Type) _ q10 _ (fun i => q8 (q15.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx q9 q15) q22) :);
                                                                     have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => q8 (q15.run (q22.run i))) q29 (Rep.reidx (Rep.reidx q9 q15) q22) :);
                                                                     have q31 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q15.run (q22.run i))) q30 (Rep.reidx (Rep.reidx q3 q15) q22) :);
                                                                     have q32 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) q28 _ A _ (fun i => q16 (q22.run i)) q31 (Rep.reidx q17 q22) :);
                                                                     have q33 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.2.K) q28 _ B _ q23 q32 q24 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                     (NF.instAddElMat._proof_1 q5 q10 q10 A B) _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q8 (q15.run
                                                                     (q22.run i))) q25 (Rep.reidx (Rep.reidx q9 q15) q22) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ρ.1.2.K) (mat z) _ (A + B) _ (fun i => q16
                                                                     (q22.run i) + q23 i) q35 q34 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (vert._proof_1 z (A + B)) _ q36 :); have q38 := (@Transfer.Prog.models_push q22.stage
                                                                     ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) (fun ρ => Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K) (branch z) (Transfer.Prog.push
                                                                     ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ =>
                                                                     Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) p) q10) (vert z (A + B)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q15.run
                                                                     (q22.run i))⟩, q6 (q15.run (q22.run i))⟩, q8 (q15.run (q22.run i))⟩) (fun i x => q16 (q22.run i) + q23 i) q27 q37 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                     (atPrime._proof_1 z p (vert z (A + B))) _ q38 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q40 _ (fun i => FinEmb (q2 (q15.run
                                                                     (q22.run i))).K (q6 (q15.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _
                                                                     (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx q3 q15) q22)) (Rep.reidx
                                                                     (Rep.reidx q7 q15) q22))) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q41 _ (fun i => Gal((q2 (q15.run (q22.run i))).K/ℚ)) q43
                                                                     (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q22.stage) (Rep.reidx
                                                                     (Rep.reidx q3 q15) q22))) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => q8 (q15.run (q22.run i))) q44 (Rep.reidx
                                                                     (Rep.reidx q9 q15) q22) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q15.run (q22.run i))) q45 (Rep.reidx
                                                                     (Rep.reidx q3 q15) q22) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (vert._proof_1 z A) _ (@Transfer.Prog.models_push _ _ _ _ _ A _ _ q35 (Rep.reidx q17 q22)) :);
                                                                     have q48 := (@Transfer.Prog.models_push q22.stage ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) (fun ρ => Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K)
                                                                     (branch z) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
                                                                     ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) p) q10) (vert z A)
                                                                     (fun i => ⟨⟨⟨PUnit.unit, q2 (q15.run (q22.run i))⟩, q6 (q15.run (q22.run i))⟩, q8 (q15.run (q22.run i))⟩) (fun i x => q16 (q22.run i)) q27 q47 :);
                                                                     have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (atPrime._proof_1 z p (vert z A)) _ q48 :); have q51 := (@Transfer.Prog.models_push q22.stage
                                                                     ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) q50 (Transfer.Prog.push
                                                                     ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => StationField) q4 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type)
                                                                     (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                     (GermKit.U.standard Type) Transfer.Prog.empty q40) q41) q10) q5) (vertical z p A) (fun i => ⟨⟨⟨⟨PUnit.unit, FinEmb (q2 (q15.run (q22.run i))).K (q6 (q15.run
                                                                     (q22.run i)))⟩, Gal((q2 (q15.run (q22.run i))).K/ℚ)⟩, q8 (q15.run (q22.run i))⟩, q2 (q15.run (q22.run i))⟩) (fun i x x_1 => q16 (q22.run i)) q46 q49 :);
                                                                     have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (vert._proof_1 z B) _ (@Transfer.Prog.models_push _ _ _ _ _ B _ q23 q35 q24) :);
                                                                     have q53 := (@Transfer.Prog.models_push q22.stage ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) (fun ρ => Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K)
                                                                     (branch z) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
                                                                     ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) p) q10) (vert z B)
                                                                     (fun i => ⟨⟨⟨PUnit.unit, q2 (q15.run (q22.run i))⟩, q6 (q15.run (q22.run i))⟩, q8 (q15.run (q22.run i))⟩) (fun i x => q23 i) q27 q52 :);
                                                                     have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (atPrime._proof_1 z p (vert z B)) _ q53 :); have q55 := (@Transfer.Prog.models_push q22.stage
                                                                     ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) × (ρ.1.1.1.2 → ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K)) (fun ρ =>
                                                                     ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q50 (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ =>
                                                                     ρ.1.1.1.2 → ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) q50 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => StationField) q4 (Transfer.Prog.push
                                                                     ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                                     (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q40) q41) q10) q5) (vertical z p A)) (vertical z p B) (fun i =>
                                                                     ⟨⟨⟨⟨⟨PUnit.unit, FinEmb (q2 (q15.run (q22.run i))).K (q6 (q15.run (q22.run i)))⟩, Gal((q2 (q15.run (q22.run i))).K/ℚ)⟩, q8 (q15.run (q22.run i))⟩, q2 (q15.run
                                                                     (q22.run i))⟩, fun x x_1 => q16 (q22.run i)⟩) (fun i x x_1 => q23 i) q51 q54 :); have q56 := (Transfer.tr_eq _ _ (vertical z p (A + B)) _ _ _ q39
                                                                     (Transfer.Prog.rep_read _ _ _ _ _ q42 _ q55) :); have q59 := (fun (q57 : ShelfModel.Sample) => q0 (q2 (q15.run (q22.run q57))) (q6 (q15.run (q22.run q57))) (q8 (q15.run
                                                                     (q22.run q57))) (q16 (q22.run q57)) (q23 q57) :); (Transfer.doneBase q22.stage _ (Transfer.finish _ _ q56 q59) :) :); (Transfer.discharge _ _ (mat z) _ _ q21 q61 :) :);
                                                                     (Transfer.discharge _ _ (mat z) _ _ q14 q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q63 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                     (@Transfer.tr_std q1 Type Nat.Primes) q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q67 :)
                                                                   exact Transfer.doneClose _ _ q69); clear p A B; intro capture p capture A B); rfl
theorem vertical_neg (p A) : z.vertical p (-A) = -z.vertical p A := by (suffices q0 : ∀ (capture : StationField) (p : Nat.Primes) (capture_1 : Type) (A : Matrix capture_1 capture_1 capture.K), (fun (x : FinEmb capture.K p)
                                                                          (x_1 : Gal(capture.K/ℚ)) => -A) = -fun (x : FinEmb capture.K p) (x_1 : Gal(capture.K/ℚ)) => A from (by
                                                                           set_option backward.isDefEq.respectTransparency false in
                                                                           let q4 := fixed StationField
                                                                           let q5 := z.k
                                                                           let q10 := GermKit.U.standard Type
                                                                           let q11 := z.L
                                                                           let q25 := NF.mat q5 q11 q11
                                                                           let q31 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => Type) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ =>
                                                                             Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) p) q11
                                                                           let q34 := NF.fin q5 p
                                                                           let q35 := NF.Gal q5
                                                                           have q36 := NF.instNegElArrMat_1._proof_1 q5 q34 q35 q11 (vertical z p A)
                                                                           have q57 := fun (q1 : ShelfModel.Stage) => have q55 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q53 := (fun
                                                                             (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q1 p q6) => have q51 := (fun (q8 : ShelfModel.Sample → Type) (q9 : Rep q1 q11 q8) =>
                                                                             have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ q8 (@Transfer.Prog.models_empty q1) q9 :); have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                             Type) q10 _ q11 _ q8 q12 q9 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ q2 q13 q3 :); have q15 := (Transfer.Prog.rep_readType _
                                                                             (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q14 :); have q50 := (fun (q16 : Reidx q1) (q17 : (i : ShelfModel.Sample) → Matrix (q8 (q16.run i)) (q8 (q16.run i)) (q2
                                                                             (q16.run i)).K) (q18 : Rep q16.stage A q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run i))
                                                                             (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6
                                                                             (q16.run i)) q19 (Rep.reidx q7 q16) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ z.L _ (fun i => q8 (q16.run i)) q20 (Rep.reidx q9 q16) :);
                                                                             have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => q8 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q9 q16) :);
                                                                             have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => q8 (q16.run i)) q22 (Rep.reidx q9 q16) :); have q24 := (Transfer.Prog.models_push _
                                                                             (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q16.run i)) q23 (Rep.reidx q3 q16) :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                             Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) q25 _ A _ q17 q24 q18 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instNegElMat._proof_1 q5 q11 q11 A) _ q26 :);
                                                                             have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ z.L _ (fun i => q8 (q16.run i)) q19 (Rep.reidx q9 q16) :); have q29 := (Transfer.Prog.models_push _
                                                                             (fun ρ => Matrix ρ.2 ρ.2 ρ.1.2.K) (mat z) _ (-A) _ (fun i => -q17 i) q28 q27 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (vert._proof_1 z (-A)) _ q29 :);
                                                                             have q32 := (@Transfer.Prog.models_push q16.stage ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) (fun ρ =>
                                                                             Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K) (branch z) q31 (vert z (-A)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q16.run i)⟩, q6 (q16.run i)⟩, q8 (q16.run i)⟩) (fun i x =>
                                                                             -q17 i) q21 q30 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (atPrime._proof_1 z p (vert z (-A))) _ q32 :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                             Type) q10 _ q34 _ (fun i => FinEmb (q2 (q16.run i)).K (q6 (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                                                                             (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16))
                                                                             (Rep.reidx q7 q16))) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q35 _ (fun i => Gal((q2 (q16.run i)).K/ℚ)) q37
                                                                             (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16))) :);
                                                                             have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => q8 (q16.run i)) q38 (Rep.reidx q9 q16) :); have q40 := (Transfer.Prog.models_push _
                                                                             (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q16.run i)) q39 (Rep.reidx q3 q16) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (vert._proof_1 z A) _
                                                                             (@Transfer.Prog.models_push _ _ _ _ _ A _ q17 q28 q18) :); have q42 := (@Transfer.Prog.models_push q16.stage
                                                                             ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) (fun ρ => Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K) (branch z) q31 (vert z A) (fun i =>
                                                                             ⟨⟨⟨PUnit.unit, q2 (q16.run i)⟩, q6 (q16.run i)⟩, q8 (q16.run i)⟩) (fun i x => q17 i) q21 q41 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                             (atPrime._proof_1 z p (vert z A)) _ q42 :); have q44 := (@Transfer.Prog.models_push q16.stage
                                                                             ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) (Arr q34 (Arr q35 q25))
                                                                             (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => StationField) q4 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
                                                                             (fun ρ => Type) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q10 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                             Type) q10 Transfer.Prog.empty q34) q35) q11) q5) (vertical z p A) (fun i => ⟨⟨⟨⟨PUnit.unit, FinEmb (q2 (q16.run i)).K (q6 (q16.run i))⟩, Gal((q2
                                                                             (q16.run i)).K/ℚ)⟩, q8 (q16.run i)⟩, q2 (q16.run i)⟩) (fun i x x_1 => q17 i) q40 q43 :); have q45 := (Transfer.tr_eq _ _ (vertical z p (-A)) _ _ _ q33
                                                                             (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q44) :); have q48 := (fun (q46 : ShelfModel.Sample) => q0 (q2 (q16.run q46)) (q6 (q16.run q46)) (q8 (q16.run q46))
                                                                             (q17 q46) :); (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q45 q48) :) :); (Transfer.discharge _ _ (mat z) _ _ q15 q50 :) :);
                                                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q51 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                             (@Transfer.tr_std q1 Type Nat.Primes) q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q55 :)
                                                                           exact Transfer.doneClose _ _ q57); clear p A; intro capture p capture A); rfl
theorem vertical_mul (p A B) :
    z.vertical p (A*B) = z.vertical p A * z.vertical p B := by (suffices q0 : ∀ (capture : StationField), ∀ (x6 : Nat.Primes), ∀ (x7 : Type), ∀ (x8 : Finite x7), ∀ (x9 : Matrix x7 x7 capture.K), ∀ (x10 : Matrix x7 x7 capture.K), @Eq
                                                                  ((FinEmb capture.K x6) → (@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))
                                                                  (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x7 x7 capture.K) (fun (x11 : FinEmb capture.K x6) => fun
                                                                  (x12 : @AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (@vert._proof_2 (@Sigma.mk ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ =>
                                                                  Matrix ρ.2 ρ.2 ρ.1.2.K) (⟨⟨PUnit.unit, capture⟩, x7⟩) (@HMul.hMul (Matrix x7 x7 capture.K) (Matrix x7 x7 capture.K) (Matrix x7 x7 capture.K)
                                                                  (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x7 x7 x7 capture.K (@Fintype.ofFinite x7 (NF.instHMulElMatOfHFinite._proof_3
                                                                  ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, x7⟩, x7⟩, capture⟩, x7⟩, x8⟩, x9⟩, x10⟩)) _ _) x9 x10)))) (@DivisionRing.toRatAlgebra capture.K _ (@vert._proof_2 (@Sigma.mk
                                                                  ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Matrix ρ.2 ρ.2 ρ.1.2.K) (⟨⟨PUnit.unit, capture⟩, x7⟩) (@HMul.hMul (Matrix x7 x7 capture.K) (Matrix x7 x7 capture.K)
                                                                  (Matrix x7 x7 capture.K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x7 x7 x7 capture.K (@Fintype.ofFinite x7 (NF.instHMulElMatOfHFinite._proof_3
                                                                  ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, x7⟩, x7⟩, capture⟩, x7⟩, x8⟩, x9⟩, x10⟩)) _ _) x9 x10))))) => @HMul.hMul (Matrix x7 x7 capture.K) (Matrix x7 x7 capture.K) (Matrix x7 x7 capture.K)
                                                                  (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x7 x7 x7 capture.K (@Fintype.ofFinite x7 (NF.instHMulElMatOfHFinite._proof_3
                                                                  ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, x7⟩, x7⟩, capture⟩, x7⟩, x8⟩, x9⟩, x10⟩)) _ _) x9 x10) (@HMul.hMul ((FinEmb capture.K x6) → (@AlgEquiv ℚ capture.K capture.K _ _ _
                                                                  (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1
                                                                  ⟨PUnit.unit, capture⟩))) → Matrix x7 x7 capture.K) ((FinEmb capture.K x6) → (@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1
                                                                  ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x7 x7 capture.K)
                                                                  ((FinEmb capture.K x6) → (@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))
                                                                  (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x7 x7 capture.K) (@instHMul
                                                                  ((FinEmb capture.K x6) → (@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))
                                                                  (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x7 x7 capture.K) (@Pi.instMul (FinEmb capture.K x6) (fun
                                                                  (x11 : FinEmb capture.K x6) => (@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))
                                                                  (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x7 x7 capture.K) (fun (i : FinEmb capture.K x6) => @Pi.instMul
                                                                  (@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _
                                                                  (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) (fun a => Matrix x7 x7 capture.K) (fun (x12 : @AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _
                                                                  (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) =>
                                                                  @Matrix.instMulOfFintypeOfAddCommMonoid x7 capture.K (@Fintype.ofFinite x7 (@NF.instMulElArrMatOfHFinite_1._proof_1 (@Sigma.mk
                                                                  ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ =>
                                                                  ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (@Sigma.mk ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 })
                                                                  (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (@Subtype.mk ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ =>
                                                                  Finite ρ.1.2) (@Sigma.mk ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => StationField) (@Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type)
                                                                  (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Type) (⟨PUnit.unit, FinEmb capture.K x6⟩) (@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _
                                                                  (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)))) x7) capture) x8) (fun x x_1 => x9)) (fun x x_1 =>
                                                                  x10)))) _ _)))) (fun x x_1 => x9) (fun x x_1 => x10)) from (by
                                                                   set_option backward.isDefEq.respectTransparency false in
                                                                   let q4 := fixed StationField
                                                                   let q5 := z.k
                                                                   let q10 := GermKit.U.standard Type
                                                                   let q11 := z.L
                                                                   let q29 := NF.mat q5 q11 q11
                                                                   have q30 := Settings.finite z.toSettings
                                                                   have q34 := @NF.instHMulElMatOfHFinite._proof_2 q5 q11 _ q11 q30 A B
                                                                   let q49 := NF.fin q5 p
                                                                   let q50 := NF.Gal q5
                                                                   have q51 := @NF.instMulElArrMatOfHFinite_1._proof_2 q5 q49 q50 _ q30 (vertical z p A) (vertical z p B)
                                                                   let q60 := Arr q49 (Arr q50 q29)
                                                                   have q81 := fun (q1 : ShelfModel.Stage) => have q79 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q77 := (fun
                                                                     (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q1 p q6) => have q75 := (fun (q8 : ShelfModel.Sample → Type) (q9 : Rep q1 q11 q8) => have q12 := (Transfer.tr_fact
                                                                     (IsHFinite q11) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q10 _ q11 _ q8 (@Transfer.Prog.models_empty q1) q9)) :);
                                                                     have q73 := (fun (q13 : Reidx q1) (q14 : ∀ (i : ShelfModel.Sample), Finite (q8 (q13.run i))) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _
                                                                     (fun i => q8 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q9 q13) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => q8
                                                                     (q13.run i)) q15 (Rep.reidx q9 q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q13.run i)) q16 (Rep.reidx q3 q13) :);
                                                                     have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q17 :); have q72 := (fun (q19 : Reidx q13.stage)
                                                                     (q20 : (i : ShelfModel.Sample) → Matrix (q8 (q13.run (q19.run i))) (q8 (q13.run (q19.run i))) (q2 (q13.run (q19.run i))).K) (q21 : Rep q19.stage A q20) =>
                                                                     have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => q8 (q13.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx
                                                                     (Rep.reidx q9 q13) q19) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => q8 (q13.run (q19.run i))) q22 (Rep.reidx
                                                                     (Rep.reidx q9 q13) q19) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q13.run (q19.run i))) q23 (Rep.reidx
                                                                     (Rep.reidx q3 q13) q19) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q24 :); have q71 := (fun (q26 : Reidx q19.stage)
                                                                     (q27 : (i : ShelfModel.Sample) → Matrix (q8 (q13.run (q19.run (q26.run i)))) (q8 (q13.run (q19.run (q26.run i)))) (q2 (q13.run (q19.run (q26.run i)))).K)
                                                                     (q28 : Rep q26.stage B q27) => have q31 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q13.run (q19.run (q26.run i))))
                                                                     (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q19) q26) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _
                                                                     (fun i => q6 (q13.run (q19.run (q26.run i)))) q31 (Rep.reidx (Rep.reidx (Rep.reidx q7 q13) q19) q26) :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                     Type) q10 _ z.L _ (fun i => q8 (q13.run (q19.run (q26.run i)))) q32 (Rep.reidx (Rep.reidx (Rep.reidx q9 q13) q19) q26) :); have q36 := (fun (q35 : ShelfModel.Sample) =>
                                                                     q14 (q19.run (q26.run q35)) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => q8 (q13.run (q19.run (q26.run i))))
                                                                     (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx (Rep.reidx q9 q13) q19) q26) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _
                                                                     (fun i => q8 (q13.run (q19.run (q26.run i)))) q37 (Rep.reidx (Rep.reidx (Rep.reidx q9 q13) q19) q26) :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                     StationField) q4 _ q5 _ (fun i => q2 (q13.run (q19.run (q26.run i)))) q38 (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q19) q26) :); have q40 := (Transfer.Prog.models_push _
                                                                     (fun ρ => Type) q10 _ q11 _ (fun i => q8 (q13.run (q19.run (q26.run i)))) q39 (Rep.reidx (Rep.reidx (Rep.reidx q9 q13) q19) q26) :);
                                                                     have q41 := (@Transfer.Prog.models_assumeProof q26.stage ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) _
                                                                     (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Type) q10 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                                                     StationField) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q10 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                     Type) q10 Transfer.Prog.empty q11) q11) q5) q11) q30 (fun i => ⟨⟨⟨⟨PUnit.unit, q8 (q13.run (q19.run (q26.run i)))⟩, q8 (q13.run (q19.run (q26.run i)))⟩, q2 (q13.run
                                                                     (q19.run (q26.run i)))⟩, q8 (q13.run (q19.run (q26.run i)))⟩) q36 q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                     Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q29 _ A _ (fun i => q20 (q26.run i)) q41 (@Rep.reidx _ _ _ A q20 q21 q26) :); have q43 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                     Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q29 _ B _ q27 q42 q28 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ z.L _ (fun i => q8 (q13.run (q19.run
                                                                     (q26.run i)))) q31 (Rep.reidx (Rep.reidx (Rep.reidx q9 q13) q19) q26) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ρ.1.2.K) (mat z) _ (A * B) _
                                                                     (fun (i : ShelfModel.Sample) => @HMul.hMul (Matrix (q8 (q13.run (q19.run (q26.run i)))) (q8 (q13.run (q19.run (q26.run i)))) (q2 (q13.run (q19.run (q26.run i)))).K)
                                                                     (Matrix (q8 (q13.run (q19.run (q26.run i)))) (q8 (q13.run (q19.run (q26.run i)))) (q2 (q13.run (q19.run (q26.run i)))).K) (Matrix (q8 (q13.run (q19.run (q26.run i)))) (q8
                                                                     (q13.run (q19.run (q26.run i)))) (q2 (q13.run (q19.run (q26.run i)))).K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (q8 (q13.run (q19.run (q26.run i)))) (q8 (q13.run
                                                                     (q19.run (q26.run i)))) (q8 (q13.run (q19.run (q26.run i)))) ((q2 (q13.run (q19.run (q26.run i)))).K) (Fintype.ofFinite (q8 (q13.run (q19.run (q26.run i))))) _ _) (q20
                                                                     (q26.run i)) (q27 i)) q44 (Transfer.Prog.rep_read _ _ _ _ _ q34 _ q43) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (vert._proof_1 z (A * B)) _ q45 :);
                                                                     have q47 := (@Transfer.Prog.models_push q26.stage ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) (fun ρ => Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K)
                                                                     (branch z) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => Type) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ =>
                                                                     Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) p) q11) (vert z (A * B)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q13.run (q19.run
                                                                     (q26.run i)))⟩, q6 (q13.run (q19.run (q26.run i)))⟩, q8 (q13.run (q19.run (q26.run i)))⟩) (fun (i : ShelfModel.Sample) => fun (x52 : Gal((q2 (q13.run (q19.run
                                                                     (q26.run i)))).K/ℚ)) => @HMul.hMul (Matrix (q8 (q13.run (q19.run (q26.run i)))) (q8 (q13.run (q19.run (q26.run i)))) (q2 (q13.run (q19.run (q26.run i)))).K) (Matrix (q8
                                                                     (q13.run (q19.run (q26.run i)))) (q8 (q13.run (q19.run (q26.run i)))) (q2 (q13.run (q19.run (q26.run i)))).K) (Matrix (q8 (q13.run (q19.run (q26.run i)))) (q8 (q13.run
                                                                     (q19.run (q26.run i)))) (q2 (q13.run (q19.run (q26.run i)))).K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (q8 (q13.run (q19.run (q26.run i)))) (q8 (q13.run (q19.run
                                                                     (q26.run i)))) (q8 (q13.run (q19.run (q26.run i)))) ((q2 (q13.run (q19.run (q26.run i)))).K) (Fintype.ofFinite (q8 (q13.run (q19.run (q26.run i))))) _ _) (q20 (q26.run i))
                                                                     (q27 i)) q33 q46 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (atPrime._proof_1 z p (vert z (A * B))) _ q47 :); have q52 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                     Type) q10 _ q49 _ (fun i => FinEmb (q2 (q13.run (q19.run (q26.run i)))).K (q6 (q13.run (q19.run (q26.run i))))) (@Transfer.Prog.models_empty q26.stage)
                                                                     (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _
                                                                     (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q19) q26)) (Rep.reidx (Rep.reidx (Rep.reidx q7 q13) q19) q26))) :);
                                                                     have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q50 _ (fun i => Gal((q2 (q13.run (q19.run (q26.run i)))).K/ℚ)) q52 (@Transfer.Prog.rep_readType _ _ _ _ _
                                                                     (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q19) q26))) :);
                                                                     have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => q8 (q13.run (q19.run (q26.run i)))) q53 (Rep.reidx (Rep.reidx
                                                                     (Rep.reidx q9 q13) q19) q26) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q13.run (q19.run (q26.run i)))) q54 (Rep.reidx
                                                                     (Rep.reidx (Rep.reidx q3 q13) q19) q26) :); have q56 := (@Transfer.Prog.models_assumeProof q26.stage
                                                                     ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) _ (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type)
                                                                     (fun ρ => StationField) q4 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q10
                                                                     (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q10 Transfer.Prog.empty q49) q50) q11) q5) q30 (fun i => ⟨⟨⟨⟨PUnit.unit, FinEmb (q2 (q13.run (q19.run (q26.run i)))).K (q6
                                                                     (q13.run (q19.run (q26.run i))))⟩, Gal((q2 (q13.run (q19.run (q26.run i)))).K/ℚ)⟩, q8 (q13.run (q19.run (q26.run i)))⟩, q2 (q13.run (q19.run (q26.run i)))⟩) q36 q55 :);
                                                                     have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (vert._proof_1 z A) _ (@Transfer.Prog.models_push _ _ _ _ _ A _ _ q44 (@Rep.reidx _ _ _ A q20 q21 q26)) :);
                                                                     have q58 := (@Transfer.Prog.models_push q26.stage ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) (fun ρ => Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K)
                                                                     (branch z) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => Type) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ =>
                                                                     Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) p) q11) (vert z A) (fun i => ⟨⟨⟨PUnit.unit, q2 (q13.run (q19.run
                                                                     (q26.run i)))⟩, q6 (q13.run (q19.run (q26.run i)))⟩, q8 (q13.run (q19.run (q26.run i)))⟩) (fun i x => q20 (q26.run i)) q33 q57 :);
                                                                     have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (atPrime._proof_1 z p (vert z A)) _ q58 :); have q61 := (@Transfer.Prog.models_push q26.stage
                                                                     ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q60
                                                                     (Transfer.Prog.assumeProof ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) (HFinite q11) (Transfer.Prog.push
                                                                     ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => StationField) q4 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q10
                                                                     (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q10 Transfer.Prog.empty q49) q50) q11) q5) q30)
                                                                     (vertical z p A) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, FinEmb (q2 (q13.run (q19.run (q26.run i)))).K (q6 (q13.run (q19.run (q26.run i))))⟩, Gal((q2 (q13.run (q19.run
                                                                     (q26.run i)))).K/ℚ)⟩, q8 (q13.run (q19.run (q26.run i)))⟩, q2 (q13.run (q19.run (q26.run i)))⟩, q14 (q19.run (q26.run i))⟩) (fun i x x_1 => q20 (q26.run i)) q56 q59 :);
                                                                     have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (vert._proof_1 z B) _ (@Transfer.Prog.models_push _ _ _ _ _ B _ q27 q44 q28) :);
                                                                     have q63 := (@Transfer.Prog.models_push q26.stage ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) (fun ρ => Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K)
                                                                     (branch z) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => Type) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ =>
                                                                     Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) p) q11) (vert z B) (fun i => ⟨⟨⟨PUnit.unit, q2 (q13.run (q19.run
                                                                     (q26.run i)))⟩, q6 (q13.run (q19.run (q26.run i)))⟩, q8 (q13.run (q19.run (q26.run i)))⟩) (fun i x => q27 i) q33 q62 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                     (atPrime._proof_1 z p (vert z B)) _ q63 :); have q65 := (@Transfer.Prog.models_push q26.stage
                                                                     ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K))
                                                                     (fun ρ => ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q60
                                                                     (Transfer.Prog.push { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 } (fun
                                                                     (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) => ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q60
                                                                     (Transfer.Prog.assumeProof ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun
                                                                     (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) => Finite ρ.1.2) (HFinite q11) (Transfer.Prog.push
                                                                     ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) => StationField) q4 (Transfer.Prog.push
                                                                     ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Type) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun
                                                                     (ρ : (_ : PUnit.{1}) × Type) => Type) q10 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q10 Transfer.Prog.empty q49) q50) q11) q5) q30) (vertical z p A))
                                                                     (vertical z p B) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, FinEmb (q2 (q13.run (q19.run (q26.run i)))).K (q6 (q13.run (q19.run (q26.run i))))⟩, Gal((q2 (q13.run (q19.run
                                                                     (q26.run i)))).K/ℚ)⟩, q8 (q13.run (q19.run (q26.run i)))⟩, q2 (q13.run (q19.run (q26.run i)))⟩, q14 (q19.run (q26.run i))⟩, fun x x_1 => q20 (q26.run i)⟩) (fun i x x_1 =>
                                                                     q27 i) q61 q64 :); have q66 := (Transfer.tr_eq _ _ (vertical z p (A * B)) _ _ _ q48 (Transfer.Prog.rep_read _ _ _ _ _ q51 _ q65) :); have q69 := (fun
                                                                     (q67 : ShelfModel.Sample) => q0 (q2 (q13.run (q19.run (q26.run q67)))) (q6 (q13.run (q19.run (q26.run q67)))) _ (q14 (q19.run (q26.run q67))) (q20 (q26.run q67))
                                                                     (q27 q67) :); (Transfer.doneBase q26.stage _ (Transfer.finish _ _ q66 q69) :) :); (Transfer.discharge _ _ (mat z) _ _ q25 q71 :) :); (Transfer.discharge _ _
                                                                     (mat z) _ _ q18 q72 :) :); (Transfer.dischargeProof _ _ _ (id (Settings.finite z.toSettings)) _ q12 q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                                                                     (Type 1) Type) q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q77 :) :);
                                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q79 :)
                                                                   exact Transfer.doneClose _ _ q81); clear p A B; intro capture p capture capture A B); rfl

theorem atPrime_one (p) : z.atPrime p 1 = 1 := by (suffices q0 : ∀ (capture : StationField), ∀ (x4 : Nat.Primes), ∀ (x5 : Type), @Eq ((FinEmb capture.K x4) → (@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _
                                                     (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x5 x5 capture.K) (fun x => 1) 1 from (by
                                                      set_option backward.isDefEq.respectTransparency false in
                                                      let q4 := z.k
                                                      let q9 := z.L
                                                      let q10 := NF.Gal q4
                                                      have q22 := NF.instOneElArrMat_1._proof_1 q4 (NF.fin q4 p) q10 q9
                                                      have q39 := fun (q1 : ShelfModel.Stage) => have q37 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4 q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ =>
                                                        StationField) (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ q2
                                                        (@Transfer.Prog.models_empty q1) q3 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                        (GermKit.U.standard Type) _ q10 _ (fun i => Gal((q2 i).K/ℚ)) (@Transfer.Prog.models_empty q1) q15 :); have q35 := (fun (q5 : ShelfModel.Sample → Nat.Primes) (q6 : Rep q1 p q5) =>
                                                        have q12 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q5 q11 q6 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes)
                                                        (fixed Nat.Primes) _ p _ q5 q14 q6 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                        (GermKit.U.standard Type) _ (NF.fin q4 p) _ (fun i => FinEmb (q2 i).K (q5 i)) (@Transfer.Prog.models_empty q1) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                        (GermKit.U.standard Type) _ q10 _ (fun i => Gal((q2 i).K/ℚ)) q25 q15 :); have q33 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 q9 q7) =>
                                                        have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ q7 q12 q8 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                        (GermKit.U.standard Type) _ q9 _ q7 q16 q8 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ q2 q17 q3 :);
                                                        have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElArrMat._proof_1 q4 q10 q9) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ =>
                                                        Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K) (branch z) _ 1 _ (fun i => 1) q13 q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (atPrime._proof_1 z p 1) _ q20 :);
                                                        have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q9 _ q7 q26 q8 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                                        (fixed StationField) _ q4 _ q2 q27 q3 :); have q29 := (Transfer.tr_eq _ _ (atPrime z p 1) _ _ _ q21 (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q28) :); have q31 := (fun
                                                        (q30 : ShelfModel.Sample) => q0 (q2 q30) (q5 q30) (q7 q30) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q29 q31) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                                                        (Type 1) Type) q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q35 :) :);
                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q37 :)
                                                      exact Transfer.doneClose _ _ q39); clear p; intro capture p capture); rfl
theorem atPrime_zero (p) : z.atPrime p 0 = 0 := by (suffices q0 : ∀ (capture : StationField), ∀ (x4 : Nat.Primes), ∀ (x5 : Type), @Eq ((FinEmb capture.K x4) → (@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _
                                                      (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x5 x5 capture.K) (fun x => 0) 0 from (by
                                                       set_option backward.isDefEq.respectTransparency false in
                                                       let q4 := z.k
                                                       let q9 := z.L
                                                       let q10 := NF.Gal q4
                                                       have q22 := NF.instZeroElArrMat_1._proof_1 q4 (NF.fin q4 p) q10 q9
                                                       have q39 := fun (q1 : ShelfModel.Stage) => have q37 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4 q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ =>
                                                         StationField) (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ q2
                                                         (@Transfer.Prog.models_empty q1) q3 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                         (GermKit.U.standard Type) _ q10 _ (fun i => Gal((q2 i).K/ℚ)) (@Transfer.Prog.models_empty q1) q15 :); have q35 := (fun (q5 : ShelfModel.Sample → Nat.Primes) (q6 : Rep q1 p q5) =>
                                                         have q12 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q5 q11 q6 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes)
                                                         (fixed Nat.Primes) _ p _ q5 q14 q6 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                         (GermKit.U.standard Type) _ (NF.fin q4 p) _ (fun i => FinEmb (q2 i).K (q5 i)) (@Transfer.Prog.models_empty q1) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                         (GermKit.U.standard Type) _ q10 _ (fun i => Gal((q2 i).K/ℚ)) q25 q15 :); have q33 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 q9 q7) =>
                                                         have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ q7 q12 q8 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                         (GermKit.U.standard Type) _ q9 _ q7 q16 q8 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ q2 q17 q3 :);
                                                         have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instZeroElArrMat._proof_1 q4 q10 q9) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ =>
                                                         Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K) (branch z) _ 0 _ (fun i => 0) q13 q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (atPrime._proof_1 z p 0) _ q20 :);
                                                         have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q9 _ q7 q26 q8 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                                         (fixed StationField) _ q4 _ q2 q27 q3 :); have q29 := (Transfer.tr_eq _ _ (atPrime z p 0) _ _ _ q21 (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q28) :); have q31 := (fun
                                                         (q30 : ShelfModel.Sample) => q0 (q2 q30) (q5 q30) (q7 q30) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q29 q31) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                                                         (Type 1) Type) q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q35 :) :);
                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q37 :)
                                                       exact Transfer.doneClose _ _ q39); clear p; intro capture p capture); rfl
theorem atPrime_add (p A B) :
    z.atPrime p (A+B) = z.atPrime p A + z.atPrime p B := by (suffices q0 : ∀ (capture : StationField) (p : Nat.Primes) (capture_1 : Type) (A B : Gal(capture.K/ℚ) → Matrix capture_1 capture_1 capture.K), (fun (x : FinEmb capture.K p) =>
                                                               A + B) = (fun (x : FinEmb capture.K p) => A) + fun (x : FinEmb capture.K p) => B from (by
                                                                set_option backward.isDefEq.respectTransparency false in
                                                                let q4 := fixed StationField
                                                                let q5 := z.k
                                                                let q10 := GermKit.U.standard Type
                                                                let q11 := z.L
                                                                let q14 := NF.Gal q5
                                                                let q41 := Arr q14 (NF.mat q5 q11 q11)
                                                                let q47 := NF.fin q5 p
                                                                have q48 := NF.instAddElArrMat_1._proof_1 q5 q47 q14 q11 (atPrime z p A) (atPrime z p B)
                                                                let q54 := Arr q47 q41
                                                                let q55 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => StationField) q4 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                                                  Type) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q10 Transfer.Prog.empty q47) q14) q11) q5
                                                                have q72 := fun (q1 : ShelfModel.Stage) => have q70 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  StationField) q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q12 :);
                                                                  have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q14 _ (fun i => Gal((q2 i).K/ℚ)) (@Transfer.Prog.models_empty q1) q13 :); have q68 := (fun
                                                                  (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q1 p q6) => have q66 := (fun (q8 : ShelfModel.Sample → Type) (q9 : Rep q1 q11 q8) => have q16 := (Transfer.Prog.models_push _
                                                                  (fun ρ => Type) q10 _ q11 _ q8 (@Transfer.Prog.models_empty q1) q9 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ q8 q16 q9 :);
                                                                  have q18 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ q2 q17 q3 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                  Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (mat z) _ (fun i => Matrix (q8 i) (q8 i) (q2 i).K) q15 q19 :);
                                                                  have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q65 := (fun (q22 : Reidx q1) (q23 : (i : ShelfModel.Sample) → Gal((q2
                                                                  (q22.run i)).K/ℚ) → Matrix (q8 (q22.run i)) (q8 (q22.run i)) (q2 (q22.run i)).K) (q24 : Rep q22.stage A q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  Type) q10 _ q14 _ (fun i => Gal((q2 (q22.run i)).K/ℚ)) (@Transfer.Prog.models_empty q22.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                                  (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q22.stage) (@Rep.reidx q1 q4 _ _ q2 q3 q22))) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _
                                                                  (fun i => q8 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q9 q22) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => q8
                                                                  (q22.run i)) q26 (Rep.reidx q9 q22) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q22.run i)) q27 (Rep.reidx q3 q22) :);
                                                                  have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (mat z) _ (fun i =>
                                                                  Matrix (q8 (q22.run i)) (q8 (q22.run i)) (q2 (q22.run i)).K) q25 q29 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q64 := (fun
                                                                  (q32 : Reidx q22.stage) (q33 : (i : ShelfModel.Sample) → Gal((q2 (q22.run (q32.run i))).K/ℚ) → Matrix (q8 (q22.run (q32.run i))) (q8 (q22.run (q32.run i))) (q2 (q22.run
                                                                  (q32.run i))).K) (q34 : Rep q32.stage B q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q22.run (q32.run i)))
                                                                  (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx q3 q22) q32) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6
                                                                  (q22.run (q32.run i))) q35 (Rep.reidx (Rep.reidx q7 q22) q32) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ z.L _ (fun i => q8 (q22.run (q32.run i))) q36
                                                                  (Rep.reidx (Rep.reidx q9 q22) q32) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q14 _ (fun i => Gal((q2 (q22.run (q32.run i))).K/ℚ))
                                                                  (@Transfer.Prog.models_empty q32.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q32.stage)
                                                                  (Rep.reidx (Rep.reidx q3 q22) q32))) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => q8 (q22.run (q32.run i))) q38 (Rep.reidx
                                                                  (Rep.reidx q9 q22) q32) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q22.run (q32.run i))) q39 (Rep.reidx
                                                                  (Rep.reidx q3 q22) q32) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) q41 _ A _ (fun i => q23 (q32.run i)) q40
                                                                  (@Rep.reidx _ _ _ A q23 q24 q32) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q41 _ B _ q33 q42 q34 :);
                                                                  have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instAddElArrMat._proof_1 q5 q14 q11 A B) _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K) (branch z) _ (A + B) _ (fun i => q23 (q32.run i) + q33 i) q37 q44 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                  (atPrime._proof_1 z p (A + B)) _ q45 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q47 _ (fun i => FinEmb (q2 (q22.run (q32.run i))).K (q6 (q22.run
                                                                  (q32.run i)))) (@Transfer.Prog.models_empty q32.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _
                                                                  (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx q3 q22) q32)) (Rep.reidx (Rep.reidx q7 q22) q32))) :);
                                                                  have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q14 _ (fun i => Gal((q2 (q22.run (q32.run i))).K/ℚ)) q49 (@Transfer.Prog.rep_readType _ _ _ _ _
                                                                  (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx q3 q22) q32))) :);
                                                                  have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => q8 (q22.run (q32.run i))) q50 (Rep.reidx (Rep.reidx q9 q22) q32) :);
                                                                  have q52 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q22.run (q32.run i))) q51 (Rep.reidx (Rep.reidx q3 q22) q32) :);
                                                                  have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (atPrime._proof_1 z p A) _ (@Transfer.Prog.models_push _ _ _ _ _ A _ _ q37 (@Rep.reidx _ _ _ A q23 q24 q32)) :);
                                                                  have q56 := (@Transfer.Prog.models_push q32.stage ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ =>
                                                                  ρ.1.1.1.2 → ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) q54 q55 (atPrime z p A) (fun i => ⟨⟨⟨⟨PUnit.unit, FinEmb (q2 (q22.run (q32.run i))).K (q6 (q22.run (q32.run i)))⟩, Gal((q2
                                                                  (q22.run (q32.run i))).K/ℚ)⟩, q8 (q22.run (q32.run i))⟩, q2 (q22.run (q32.run i))⟩) (fun i x => q23 (q32.run i)) q52 q53 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                  (atPrime._proof_1 z p B) _ (@Transfer.Prog.models_push _ _ _ _ _ B _ q33 q37 q34) :); have q58 := (@Transfer.Prog.models_push q32.stage
                                                                  ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) × (ρ.1.1.1.2 → ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K)) (fun ρ =>
                                                                  ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q54 (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ =>
                                                                  ρ.1.1.1.2 → ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) q54 q55 (atPrime z p A)) (atPrime z p B) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, FinEmb (q2 (q22.run (q32.run i))).K (q6 (q22.run
                                                                  (q32.run i)))⟩, Gal((q2 (q22.run (q32.run i))).K/ℚ)⟩, q8 (q22.run (q32.run i))⟩, q2 (q22.run (q32.run i))⟩, fun x => q23 (q32.run i)⟩) (fun i x => q33 i) q56 q57 :);
                                                                  have q59 := (Transfer.tr_eq _ _ (atPrime z p (A + B)) _ _ _ q46 (Transfer.Prog.rep_read _ _ _ _ _ q48 _ q58) :); have q62 := (fun (q60 : ShelfModel.Sample) => q0 (q2 (q22.run
                                                                  (q32.run q60))) (q6 (q22.run (q32.run q60))) (q8 (q22.run (q32.run q60))) (q23 (q32.run q60)) (q33 q60) :); (Transfer.doneBase q32.stage _
                                                                  (Transfer.finish _ _ q59 q62) :) :); (Transfer.discharge _ _ (branch z) _ _ q31 q64 :) :); (Transfer.discharge _ _ (branch z) _ _ q21 q65 :) :);
                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q68 :) :);
                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q70 :)
                                                                exact Transfer.doneClose _ _ q72); clear p A B; intro capture p capture A B); rfl
theorem atPrime_neg (p A) : z.atPrime p (-A) = -z.atPrime p A := by (suffices q0 : ∀ (capture : StationField) (p : Nat.Primes) (capture_1 : Type) (A : Gal(capture.K/ℚ) → Matrix capture_1 capture_1 capture.K), (fun
                                                                       (x : FinEmb capture.K p) => -A) = -fun (x : FinEmb capture.K p) => A from (by
                                                                        set_option backward.isDefEq.respectTransparency false in
                                                                        let q4 := fixed StationField
                                                                        let q5 := z.k
                                                                        let q10 := GermKit.U.standard Type
                                                                        let q11 := z.L
                                                                        let q14 := NF.Gal q5
                                                                        let q31 := Arr q14 (NF.mat q5 q11 q11)
                                                                        let q36 := NF.fin q5 p
                                                                        have q37 := NF.instNegElArrMat_1._proof_1 q5 q36 q14 q11 (atPrime z p A)
                                                                        have q56 := fun (q1 : ShelfModel.Stage) => have q54 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q12 := (Transfer.Prog.models_push _
                                                                          (fun ρ => StationField) q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q12 :);
                                                                          have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q14 _ (fun i => Gal((q2 i).K/ℚ)) (@Transfer.Prog.models_empty q1) q13 :); have q52 := (fun
                                                                          (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q1 p q6) => have q50 := (fun (q8 : ShelfModel.Sample → Type) (q9 : Rep q1 q11 q8) =>
                                                                          have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ q8 (@Transfer.Prog.models_empty q1) q9 :); have q17 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                          Type) q10 _ q11 _ q8 q16 q9 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ q2 q17 q3 :); have q19 := (Transfer.Prog.rep_readType _
                                                                          (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (mat z) _ (fun i => Matrix (q8 i) (q8 i)
                                                                          (q2 i).K) q15 q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q49 := (fun (q22 : Reidx q1)
                                                                          (q23 : (i : ShelfModel.Sample) → Gal((q2 (q22.run i)).K/ℚ) → Matrix (q8 (q22.run i)) (q8 (q22.run i)) (q2 (q22.run i)).K) (q24 : Rep q22.stage A q23) =>
                                                                          have q25 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q3 q22) :);
                                                                          have q26 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q22.run i)) q25 (Rep.reidx q7 q22) :);
                                                                          have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ z.L _ (fun i => q8 (q22.run i)) q26 (Rep.reidx q9 q22) :); have q28 := (Transfer.Prog.models_push _
                                                                          (fun ρ => Type) q10 _ q14 _ (fun i => Gal((q2 (q22.run i)).K/ℚ)) (@Transfer.Prog.models_empty q22.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                                                                          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q3 q22))) :); have q29 := (Transfer.Prog.models_push _
                                                                          (fun ρ => Type) q10 _ q11 _ (fun i => q8 (q22.run i)) q28 (Rep.reidx q9 q22) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i =>
                                                                          q2 (q22.run i)) q29 (Rep.reidx q3 q22) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) q31 _ A _ q23 q30 q24 :);
                                                                          have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instNegElArrMat._proof_1 q5 q14 q11 A) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                          Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K) (branch z) _ (-A) _ (fun i => -q23 i) q27 q33 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (atPrime._proof_1 z p
                                                                          (-A)) _ q34 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q36 _ (fun i => FinEmb (q2 (q22.run i)).K (q6 (q22.run i)))
                                                                          (@Transfer.Prog.models_empty q22.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _
                                                                          (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q3 q22)) (Rep.reidx q7 q22))) :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                          Type) q10 _ q14 _ (fun i => Gal((q2 (q22.run i)).K/ℚ)) q38 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _
                                                                          (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q3 q22))) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => q8 (q22.run i)) q39
                                                                          (Rep.reidx q9 q22) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q22.run i)) q40 (Rep.reidx q3 q22) :);
                                                                          have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (atPrime._proof_1 z p A) _ (@Transfer.Prog.models_push _ _ _ _ _ A _ q23 q27 q24) :);
                                                                          have q43 := (@Transfer.Prog.models_push q22.stage ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ =>
                                                                          ρ.1.1.1.2 → ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) (Arr q36 q31) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => StationField) q4
                                                                          (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q10
                                                                          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q10 Transfer.Prog.empty q36) q14) q11) q5) (atPrime z p A) (fun i => ⟨⟨⟨⟨PUnit.unit, FinEmb (q2 (q22.run i)).K (q6
                                                                          (q22.run i))⟩, Gal((q2 (q22.run i)).K/ℚ)⟩, q8 (q22.run i)⟩, q2 (q22.run i)⟩) (fun i x => q23 i) q41 q42 :); have q44 := (Transfer.tr_eq _ _ (atPrime z p
                                                                          (-A)) _ _ _ q35 (Transfer.Prog.rep_read _ _ _ _ _ q37 _ q43) :); have q47 := (fun (q45 : ShelfModel.Sample) => q0 (q2 (q22.run q45)) (q6 (q22.run q45)) (q8
                                                                          (q22.run q45)) (q23 q45) :); (Transfer.doneBase q22.stage _ (Transfer.finish _ _ q44 q47) :) :); (Transfer.discharge _ _ (branch z) _ _ q21 q49 :) :);
                                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q52 :) :);
                                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q54 :)
                                                                        exact Transfer.doneClose _ _ q56); clear p A; intro capture p capture A); rfl
theorem atPrime_mul (p A B) :
    z.atPrime p (A*B) = z.atPrime p A * z.atPrime p B := by (suffices q0 : ∀ (capture : StationField), ∀ (x6 : Nat.Primes), ∀ (x7 : Type), ∀ (x8 : Finite x7), ∀ (x9 : (@AlgEquiv ℚ capture.K capture.K _ _ _
                                                               (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1
                                                               ⟨PUnit.unit, capture⟩))) → Matrix x7 x7 capture.K), ∀ (x10 : (@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1
                                                               ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x7 x7 capture.K), @Eq
                                                               ((FinEmb capture.K x6) → (@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))
                                                               (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x7 x7 capture.K) (fun (x11 : FinEmb capture.K x6) => @HMul.hMul
                                                               ((@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1
                                                               ⟨PUnit.unit, capture⟩))) → Matrix x7 x7 capture.K) ((@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))
                                                               (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x7 x7 capture.K) ((@AlgEquiv ℚ capture.K capture.K _ _ _
                                                               (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1
                                                               ⟨PUnit.unit, capture⟩))) → Matrix x7 x7 capture.K) (@instHMul ((@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1
                                                               ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x7 x7 capture.K) (@Pi.instMul
                                                               (@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1
                                                               ⟨PUnit.unit, capture⟩))) (fun a => Matrix x7 x7 capture.K) (fun (i : @AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1
                                                               ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) => @Matrix.instMulOfFintypeOfAddCommMonoid x7 capture.K
                                                               (@Fintype.ofFinite x7 (@NF.instMulElArrMatOfHFinite._proof_1 (@Sigma.mk
                                                               ((ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ =>
                                                               ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (@Sigma.mk ({ ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ =>
                                                               ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (@Subtype.mk ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) (@Sigma.mk
                                                               ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Type) (@Sigma.mk (PUnit.{1}) (fun ρ => Type) PUnit.unit
                                                               (@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1
                                                               ⟨PUnit.unit, capture⟩)))) x7) capture) x8) x9) x10))) _ _))) x9 x10) (@HMul.hMul ((FinEmb capture.K x6) → (@AlgEquiv ℚ capture.K capture.K _ _ _
                                                               (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1
                                                               ⟨PUnit.unit, capture⟩))) → Matrix x7 x7 capture.K) ((FinEmb capture.K x6) → (@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1
                                                               ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x7 x7 capture.K)
                                                               ((FinEmb capture.K x6) → (@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))
                                                               (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x7 x7 capture.K) (@instHMul
                                                               ((FinEmb capture.K x6) → (@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))
                                                               (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x7 x7 capture.K) (@Pi.instMul (FinEmb capture.K x6) (fun
                                                               (x11 : FinEmb capture.K x6) => (@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))
                                                               (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x7 x7 capture.K) (fun (i : FinEmb capture.K x6) => @Pi.instMul
                                                               (@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1
                                                               ⟨PUnit.unit, capture⟩))) (fun a => Matrix x7 x7 capture.K) (fun (x12 : @AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1
                                                               ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) => @Matrix.instMulOfFintypeOfAddCommMonoid x7 capture.K
                                                               (@Fintype.ofFinite x7 (@NF.instMulElArrMatOfHFinite_1._proof_1 (@Sigma.mk
                                                               ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ =>
                                                               ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (@Sigma.mk ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 })
                                                               (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (@Subtype.mk ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2)
                                                               (@Sigma.mk ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => StationField) (@Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (@Sigma.mk
                                                               ((_ : PUnit.{1}) × Type) (fun ρ => Type) (⟨PUnit.unit, FinEmb capture.K x6⟩) (@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1
                                                               ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)))) x7) capture) x8) (fun x => x9)) (fun x => x10)))) _ _)))) (fun x =>
                                                               x9) (fun x => x10)) from (by
                                                                set_option backward.isDefEq.respectTransparency false in
                                                                let q4 := fixed StationField
                                                                let q5 := z.k
                                                                let q10 := GermKit.U.standard Type
                                                                let q11 := z.L
                                                                let q15 := NF.Gal q5
                                                                have q36 := Settings.finite z.toSettings
                                                                have q40 := @NF.instMulElArrMatOfHFinite._proof_2 q5 q15 _ q36 A B
                                                                let q47 := Arr q15 (NF.mat q5 q11 q11)
                                                                let q52 := NF.fin q5 p
                                                                have q53 := @NF.instMulElArrMatOfHFinite_1._proof_2 q5 q52 q15 _ q36 (atPrime z p A) (atPrime z p B)
                                                                let q58 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => StationField) q4 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                                                  Type) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q10 Transfer.Prog.empty q52) q15) q11) q5
                                                                let q61 := Arr q52 q47
                                                                let q62 := Transfer.Prog.assumeProof ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) (HFinite q11) q58 q36
                                                                have q81 := fun (q1 : ShelfModel.Stage) => have q79 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q77 := (fun
                                                                  (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q1 p q6) => have q75 := (fun (q8 : ShelfModel.Sample → Type) (q9 : Rep q1 q11 q8) => have q12 := (Transfer.tr_fact
                                                                  (IsHFinite q11) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q10 _ q11 _ q8 (@Transfer.Prog.models_empty q1) q9)) :);
                                                                  have q73 := (fun (q13 : Reidx q1) (q14 : ∀ (i : ShelfModel.Sample), Finite (q8 (q13.run i))) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q15 _ (fun i =>
                                                                  Gal((q2 (q13.run i)).K/ℚ)) (@Transfer.Prog.models_empty q13.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _
                                                                  (@Transfer.Prog.models_empty q13.stage) (@Rep.reidx q1 q4 _ _ q2 q3 q13))) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => q8 (q13.run i))
                                                                  (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q9 q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => q8 (q13.run i)) q17
                                                                  (Rep.reidx q9 q13) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q13.run i)) q18 (Rep.reidx q3 q13) :);
                                                                  have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (mat z) _ (fun i =>
                                                                  Matrix (q8 (q13.run i)) (q8 (q13.run i)) (q2 (q13.run i)).K) q16 q20 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q72 := (fun
                                                                  (q23 : Reidx q13.stage) (q24 : (i : ShelfModel.Sample) → Gal((q2 (q13.run (q23.run i))).K/ℚ) → Matrix (q8 (q13.run (q23.run i))) (q8 (q13.run (q23.run i))) (q2 (q13.run
                                                                  (q23.run i))).K) (q25 : Rep q23.stage A q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q15 _ (fun i => Gal((q2 (q13.run (q23.run i))).K/ℚ))
                                                                  (@Transfer.Prog.models_empty q23.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q23.stage)
                                                                  (@Rep.reidx _ q4 _ _ _ (Rep.reidx q3 q13) q23))) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => q8 (q13.run (q23.run i)))
                                                                  (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx q9 q13) q23) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => q8 (q13.run
                                                                  (q23.run i))) q27 (Rep.reidx (Rep.reidx q9 q13) q23) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q13.run (q23.run i))) q28
                                                                  (Rep.reidx (Rep.reidx q3 q13) q23) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q29 :); have q31 := (Transfer.Prog.models_push _
                                                                  (fun ρ => Type) q10 _ (mat z) _ (fun i => Matrix (q8 (q13.run (q23.run i))) (q8 (q13.run (q23.run i))) (q2 (q13.run (q23.run i))).K) q26 q30 :);
                                                                  have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q71 := (fun (q33 : Reidx q23.stage) (q34 : (i : ShelfModel.Sample) → Gal((q2 (q13.run
                                                                  (q23.run (q33.run i)))).K/ℚ) → Matrix (q8 (q13.run (q23.run (q33.run i)))) (q8 (q13.run (q23.run (q33.run i)))) (q2 (q13.run (q23.run (q33.run i)))).K)
                                                                  (q35 : Rep q33.stage B q34) => have q37 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q13.run (q23.run (q33.run i))))
                                                                  (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q23) q33) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _
                                                                  (fun i => q6 (q13.run (q23.run (q33.run i)))) q37 (Rep.reidx (Rep.reidx (Rep.reidx q7 q13) q23) q33) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ z.L _
                                                                  (fun i => q8 (q13.run (q23.run (q33.run i)))) q38 (Rep.reidx (Rep.reidx (Rep.reidx q9 q13) q23) q33) :); have q42 := (fun (q41 : ShelfModel.Sample) => q14 (q23.run
                                                                  (q33.run q41)) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q15 _ (fun i => Gal((q2 (q13.run (q23.run (q33.run i)))).K/ℚ))
                                                                  (@Transfer.Prog.models_empty q33.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q33.stage)
                                                                  (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q23) q33))) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => q8 (q13.run (q23.run
                                                                  (q33.run i)))) q43 (Rep.reidx (Rep.reidx (Rep.reidx q9 q13) q23) q33) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q13.run
                                                                  (q23.run (q33.run i)))) q44 (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q23) q33) :); have q46 := (@Transfer.Prog.models_assumeProof q33.stage
                                                                  ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) _ (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) q4
                                                                  (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q10 Transfer.Prog.empty q15) q11) q5) q36 (fun i =>
                                                                  ⟨⟨⟨PUnit.unit, Gal((q2 (q13.run (q23.run (q33.run i)))).K/ℚ)⟩, q8 (q13.run (q23.run (q33.run i)))⟩, q2 (q13.run (q23.run (q33.run i)))⟩) q42 q45 :);
                                                                  have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q47 _ A _ (fun i => q24 (q33.run i)) q46 (@Rep.reidx _ _ _ A q24 q25 q33) :);
                                                                  have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q47 _ B _ q34 q48 q35 :); have q50 := (Transfer.Prog.models_push _
                                                                  (fun ρ => Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K) (branch z) _ (A * B) _ (fun (i : ShelfModel.Sample) => @HMul.hMul (Gal((q2 (q13.run (q23.run
                                                                  (q33.run i)))).K/ℚ) → Matrix (q8 (q13.run (q23.run (q33.run i)))) (q8 (q13.run (q23.run (q33.run i)))) (q2 (q13.run (q23.run (q33.run i)))).K) (Gal((q2 (q13.run (q23.run
                                                                  (q33.run i)))).K/ℚ) → Matrix (q8 (q13.run (q23.run (q33.run i)))) (q8 (q13.run (q23.run (q33.run i)))) (q2 (q13.run (q23.run (q33.run i)))).K) (Gal((q2 (q13.run (q23.run
                                                                  (q33.run i)))).K/ℚ) → Matrix (q8 (q13.run (q23.run (q33.run i)))) (q8 (q13.run (q23.run (q33.run i)))) (q2 (q13.run (q23.run (q33.run i)))).K) (@instHMul (Gal((q2 (q13.run
                                                                  (q23.run (q33.run i)))).K/ℚ) → Matrix (q8 (q13.run (q23.run (q33.run i)))) (q8 (q13.run (q23.run (q33.run i)))) (q2 (q13.run (q23.run (q33.run i)))).K) (@Pi.instMul (Gal((q2
                                                                  (q13.run (q23.run (q33.run i)))).K/ℚ)) (fun a => Matrix (q8 (q13.run (q23.run (q33.run i)))) (q8 (q13.run (q23.run (q33.run i)))) (q2 (q13.run (q23.run (q33.run i)))).K) (fun
                                                                  (x55 : Gal((q2 (q13.run (q23.run (q33.run i)))).K/ℚ)) => @Matrix.instMulOfFintypeOfAddCommMonoid (q8 (q13.run (q23.run (q33.run i)))) ((q2 (q13.run (q23.run (q33.run i)))).K)
                                                                  (Fintype.ofFinite (q8 (q13.run (q23.run (q33.run i))))) _ _))) (q24 (q33.run i)) (q34 i)) q39 (Transfer.Prog.rep_read _ _ _ _ _ q40 _ q49) :);
                                                                  have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (atPrime._proof_1 z p (A * B)) _ q50 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q52 _ (fun i => FinEmb
                                                                  (q2 (q13.run (q23.run (q33.run i)))).K (q6 (q13.run (q23.run (q33.run i))))) (@Transfer.Prog.models_empty q33.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                                                                  (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx
                                                                  (Rep.reidx q3 q13) q23) q33)) (Rep.reidx (Rep.reidx (Rep.reidx q7 q13) q23) q33))) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q15 _ (fun i => Gal((q2
                                                                  (q13.run (q23.run (q33.run i)))).K/ℚ)) q54 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _
                                                                  (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q23) q33))) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _
                                                                  (fun i => q8 (q13.run (q23.run (q33.run i)))) q55 (Rep.reidx (Rep.reidx (Rep.reidx q9 q13) q23) q33) :); have q57 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  StationField) q4 _ q5 _ (fun i => q2 (q13.run (q23.run (q33.run i)))) q56 (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q23) q33) :);
                                                                  have q59 := (@Transfer.Prog.models_assumeProof q33.stage ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) _ q58 q36 (fun i =>
                                                                  ⟨⟨⟨⟨PUnit.unit, FinEmb (q2 (q13.run (q23.run (q33.run i)))).K (q6 (q13.run (q23.run (q33.run i))))⟩, Gal((q2 (q13.run (q23.run (q33.run i)))).K/ℚ)⟩, q8 (q13.run (q23.run
                                                                  (q33.run i)))⟩, q2 (q13.run (q23.run (q33.run i)))⟩) q42 q57 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (atPrime._proof_1 z p A) _
                                                                  (@Transfer.Prog.models_push _ _ _ _ _ A _ _ q39 (@Rep.reidx _ _ _ A q24 q25 q33)) :); have q63 := (@Transfer.Prog.models_push q33.stage
                                                                  ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q61 q62
                                                                  (atPrime z p A) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, FinEmb (q2 (q13.run (q23.run (q33.run i)))).K (q6 (q13.run (q23.run (q33.run i))))⟩, Gal((q2 (q13.run (q23.run
                                                                  (q33.run i)))).K/ℚ)⟩, q8 (q13.run (q23.run (q33.run i)))⟩, q2 (q13.run (q23.run (q33.run i)))⟩, q14 (q23.run (q33.run i))⟩) (fun i x => q24 (q33.run i)) q59 q60 :);
                                                                  have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (atPrime._proof_1 z p B) _ (@Transfer.Prog.models_push _ _ _ _ _ B _ q34 q39 q35) :);
                                                                  have q65 := (@Transfer.Prog.models_push q33.stage
                                                                  ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ =>
                                                                  ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q61
                                                                  (Transfer.Prog.push { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 } (fun
                                                                  (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) => ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q61 q62
                                                                  (atPrime z p A)) (atPrime z p B) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, FinEmb (q2 (q13.run (q23.run (q33.run i)))).K (q6 (q13.run (q23.run (q33.run i))))⟩, Gal((q2 (q13.run (q23.run
                                                                  (q33.run i)))).K/ℚ)⟩, q8 (q13.run (q23.run (q33.run i)))⟩, q2 (q13.run (q23.run (q33.run i)))⟩, q14 (q23.run (q33.run i))⟩, fun x => q24 (q33.run i)⟩) (fun i x =>
                                                                  q34 i) q63 q64 :); have q66 := (Transfer.tr_eq _ _ (atPrime z p (A * B)) _ _ _ q51 (Transfer.Prog.rep_read _ _ _ _ _ q53 _ q65) :); have q69 := (fun
                                                                  (q67 : ShelfModel.Sample) => q0 (q2 (q13.run (q23.run (q33.run q67)))) (q6 (q13.run (q23.run (q33.run q67)))) _ (q14 (q23.run (q33.run q67))) (q24 (q33.run q67))
                                                                  (q34 q67) :); (Transfer.doneBase q33.stage _ (Transfer.finish _ _ q66 q69) :) :); (Transfer.discharge _ _ (branch z) _ _ q32 q71 :) :); (Transfer.discharge _ _
                                                                  (branch z) _ _ q22 q72 :) :); (Transfer.dischargeProof _ _ _ (id (Settings.finite z.toSettings)) _ q12 q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                                                                  (Type 1) Type) q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q77 :) :);
                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q79 :)
                                                                exact Transfer.doneClose _ _ q81); clear p A B; intro capture p capture capture A B); rfl

theorem one_mulL {p} (A : z.localMat p) : 1*A = A := by
  have f := z.finite
  (suffices q0 : ∀ (capture : Type), (Finite capture) → ∀ (x7 : StationField), ∀ {x8 : Nat.Primes}, ∀ (x9 : Finite capture), ∀ (x10 : (FinEmb x7.K x8) → (@AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1
     ⟨PUnit.unit, x7⟩)) (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) → Matrix capture capture x7.K), @Eq ((FinEmb x7.K x8) → (@AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1
     ⟨PUnit.unit, x7⟩)) (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) → Matrix capture capture x7.K) (@HMul.hMul ((FinEmb x7.K x8) → (@AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1
     ⟨PUnit.unit, x7⟩)) (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) → Matrix capture capture x7.K) ((FinEmb x7.K x8) → (@AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1
     ⟨PUnit.unit, x7⟩)) (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) → Matrix capture capture x7.K) ((FinEmb x7.K x8) → (@AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1
     ⟨PUnit.unit, x7⟩)) (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) → Matrix capture capture x7.K) (@instHMul ((FinEmb x7.K x8) → (@AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1
     ⟨PUnit.unit, x7⟩)) (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) → Matrix capture capture x7.K) (@Pi.instMul (FinEmb x7.K x8) (fun (x11 : FinEmb x7.K x8) => (@AlgEquiv ℚ x7.K x7.K _ _ _
     (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩)) (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) → Matrix capture capture x7.K) (fun (i : FinEmb x7.K x8) => @Pi.instMul
     (@AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩)) (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) (fun a => Matrix capture capture x7.K) (fun
     (x12 : @AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩)) (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) => @Matrix.instMulOfFintypeOfAddCommMonoid capture x7.K
     (@Fintype.ofFinite capture (@NF.instMulElArrMatOfHFinite_1._proof_1 (@Sigma.mk
     ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ =>
     ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (@Sigma.mk ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ =>
     ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (@Subtype.mk ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) (@Sigma.mk ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type)
     (fun ρ => StationField) (@Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Type) (⟨PUnit.unit, FinEmb x7.K x8⟩) (@AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _
     (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩)) (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩)))) capture) x7) x9) 1) x10))) _ _)))) 1 x10) x10 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q5 := z.L
      let q11 := fixed StationField
      let q12 := z.k
      let q21 := NF.fin q12 p
      let q27 := NF.Gal q12
      have q36 := @NF.instMulElArrMatOfHFinite_1._proof_2 q12 q21 q27 _ (Settings.finite z.toSettings) 1 A
      let q46 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => StationField) q11 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q21) q27) q5) q12
      let q49 := Arr q21 (Arr q27 (NF.mat q12 q5 q5))
      have q50 := Settings.finite z.toSettings
      have q69 := fun (q1 : ShelfModel.Stage) => have q67 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q6 := (Transfer.tr_fact (IsHFinite q5) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q66 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), Finite (q2 (q7.run i))) => have q15 := (Transfer.tr_fact (IsHFinite q5) _
        (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ _ q2 q3 q7))) :); have q64 := (fun (q9 : ShelfModel.Sample → StationField)
        (q10 : Rep q7.stage q12 q9) => have q62 := (fun (q13 : ShelfModel.Sample → Nat.Primes) (q14 : Rep q7.stage p q13) => have q60 := (fun (q16 : Reidx q7.stage) (q17 : ∀ (i : ShelfModel.Sample), Finite (q2 (q7.run (q16.run i)))) =>
        have q18 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q9 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q10 q16) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes)
        (fixed Nat.Primes) _ p _ (fun i => q13 (q16.run i)) q18 (Rep.reidx q14 q16) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _
        (fun i => FinEmb (q9 (q16.run i)).K (q13 (q16.run i))) (@Transfer.Prog.models_empty q16.stage) q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q16.run i)))
        (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q7) q16) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q16.run i))) q23 (Rep.reidx (Rep.reidx q3 q7) q16) :);
        have q25 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q9 (q16.run i)) q24 (Rep.reidx q10 q16) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q25 :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q27 _ (fun i => Gal((q9 (q16.run i)).K/ℚ)) (@Transfer.Prog.models_empty q16.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q18) :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (mat z) _ (fun i => Matrix (q2 (q7.run (q16.run i))) (q2 (q7.run (q16.run i))) (q9 (q16.run i)).K) q28 q26 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (branch z) _ (fun i => Gal((q9 (q16.run i)).K/ℚ) → Matrix (q2 (q7.run (q16.run i))) (q2 (q7.run (q16.run i))) (q9 (q16.run i)).K) q22 q30 :);
        have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q58 := (fun (q33 : Reidx q16.stage) (q34 : (i : ShelfModel.Sample) → FinEmb (q9 (q16.run (q33.run i))).K (q13 (q16.run (q33.run i))) → Gal((q9
        (q16.run (q33.run i))).K/ℚ) → Matrix (q2 (q7.run (q16.run (q33.run i)))) (q2 (q7.run (q16.run (q33.run i)))) (q9 (q16.run (q33.run i))).K) (q35 : Rep q33.stage A q34) => have q38 := (fun (q37 : ShelfModel.Sample) => q17
        (q33.run q37) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q9 (q16.run (q33.run i))) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx q10 q16) q33) :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ (fun i => q13 (q16.run (q33.run i))) q39 (Rep.reidx (Rep.reidx q14 q16) q33) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ =>
        FinEmb ρ.1.2.K ρ.2) _ _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _ (fun i => FinEmb (q9 (q16.run (q33.run i))).K (q13 (q16.run (q33.run i)))) (@Transfer.Prog.models_empty q33.stage) q41 :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q27 _ (fun i => Gal((q9 (q16.run (q33.run i))).K/ℚ)) q42 (@Transfer.Prog.rep_readType _ _ _ _ _ q39) :); have q44 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q5 _ (fun i => q2 (q7.run (q16.run (q33.run i)))) q43 (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q16) q33) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q9 (q16.run
        (q33.run i))) q44 (Rep.reidx (Rep.reidx q10 q16) q33) :); have q47 := (@Transfer.Prog.models_assumeProof q33.stage ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) _ q46
        (Settings.finite z.toSettings) (fun i => ⟨⟨⟨⟨PUnit.unit, FinEmb (q9 (q16.run (q33.run i))).K (q13 (q16.run (q33.run i)))⟩, Gal((q9 (q16.run (q33.run i))).K/ℚ)⟩, q2 (q7.run (q16.run (q33.run i)))⟩, q9 (q16.run
        (q33.run i))⟩) q38 q45 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElArrMat_1._proof_1 q12 q21 q27 q5) _ q45 :); have q51 := (@Transfer.Prog.models_push q33.stage
        ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q49 (Transfer.Prog.assumeProof
        ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) (HFinite q5) q46 q50) 1 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, FinEmb (q9 (q16.run (q33.run i))).K (q13 (q16.run (q33.run i)))⟩, Gal((q9 (q16.run
        (q33.run i))).K/ℚ)⟩, q2 (q7.run (q16.run (q33.run i)))⟩, q9 (q16.run (q33.run i))⟩, q17 (q33.run i)⟩) (fun i => 1) q47 q48 :); have q52 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q49 _ A _ q34 q51 q35 :); have q53 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q52) q35 :); have q56 := (fun (q54 : ShelfModel.Sample) =>
        @q0 _ (q8 (q16.run (q33.run q54))) (q9 (q16.run (q33.run q54))) (q13 (q16.run (q33.run q54))) (q17 (q33.run q54)) (q34 q54) :); (Transfer.doneBase q33.stage _ (Transfer.finish _ _ q53 q56) :) :); (Transfer.discharge _ _
        (localMat z p) _ _ q32 q58 :) :); (Transfer.dischargeProof _ _ _ (id (Settings.finite z.toSettings)) _ q15 q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type Nat.Primes) q62 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage (Type 1) StationField) q64 :) :); (Transfer.dischargeProof _ _ _ f _ q6 q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q67 :)
      exact Transfer.doneClose _ _ q69); clear p A f; intro capture f capture p capture A)
  let := @Fintype.ofFinite _ f
  rw [one_mul]

theorem mul_oneL {p} (A : z.localMat p) : A*1 = A := by
  have f := z.finite
  (suffices q0 : ∀ (capture : Type), (Finite capture) → ∀ (x7 : StationField), ∀ {x8 : Nat.Primes}, ∀ (x9 : Finite capture), ∀ (x10 : (FinEmb x7.K x8) → (@AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1
     ⟨PUnit.unit, x7⟩)) (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) → Matrix capture capture x7.K), @Eq ((FinEmb x7.K x8) → (@AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1
     ⟨PUnit.unit, x7⟩)) (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) → Matrix capture capture x7.K) (@HMul.hMul ((FinEmb x7.K x8) → (@AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1
     ⟨PUnit.unit, x7⟩)) (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) → Matrix capture capture x7.K) ((FinEmb x7.K x8) → (@AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1
     ⟨PUnit.unit, x7⟩)) (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) → Matrix capture capture x7.K) ((FinEmb x7.K x8) → (@AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1
     ⟨PUnit.unit, x7⟩)) (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) → Matrix capture capture x7.K) (@instHMul ((FinEmb x7.K x8) → (@AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1
     ⟨PUnit.unit, x7⟩)) (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) → Matrix capture capture x7.K) (@Pi.instMul (FinEmb x7.K x8) (fun (x11 : FinEmb x7.K x8) => (@AlgEquiv ℚ x7.K x7.K _ _ _
     (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩)) (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) → Matrix capture capture x7.K) (fun (i : FinEmb x7.K x8) => @Pi.instMul
     (@AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩)) (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) (fun a => Matrix capture capture x7.K) (fun
     (x12 : @AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩)) (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) => @Matrix.instMulOfFintypeOfAddCommMonoid capture x7.K
     (@Fintype.ofFinite capture (@NF.instMulElArrMatOfHFinite_1._proof_1 (@Sigma.mk
     ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ =>
     ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (@Sigma.mk ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ =>
     ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (@Subtype.mk ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) (@Sigma.mk ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type)
     (fun ρ => StationField) (@Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Type) (⟨PUnit.unit, FinEmb x7.K x8⟩) (@AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _
     (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩)) (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩)))) capture) x7) x9) x10) 1))) _ _)))) x10 1) x10 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q5 := z.L
      let q11 := fixed StationField
      let q12 := z.k
      let q21 := NF.fin q12 p
      let q27 := NF.Gal q12
      have q36 := @NF.instMulElArrMatOfHFinite_1._proof_2 q12 q21 q27 _ (Settings.finite z.toSettings) A 1
      let q46 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => StationField) q11 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q21) q27) q5) q12
      let q48 := Arr q21 (Arr q27 (NF.mat q12 q5 q5))
      have q51 := Settings.finite z.toSettings
      have q69 := fun (q1 : ShelfModel.Stage) => have q67 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q6 := (Transfer.tr_fact (IsHFinite q5) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q66 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), Finite (q2 (q7.run i))) => have q15 := (Transfer.tr_fact (IsHFinite q5) _
        (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ _ q2 q3 q7))) :); have q64 := (fun (q9 : ShelfModel.Sample → StationField)
        (q10 : Rep q7.stage q12 q9) => have q62 := (fun (q13 : ShelfModel.Sample → Nat.Primes) (q14 : Rep q7.stage p q13) => have q60 := (fun (q16 : Reidx q7.stage) (q17 : ∀ (i : ShelfModel.Sample), Finite (q2 (q7.run (q16.run i)))) =>
        have q18 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q9 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q10 q16) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes)
        (fixed Nat.Primes) _ p _ (fun i => q13 (q16.run i)) q18 (Rep.reidx q14 q16) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _
        (fun i => FinEmb (q9 (q16.run i)).K (q13 (q16.run i))) (@Transfer.Prog.models_empty q16.stage) q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q16.run i)))
        (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q7) q16) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q16.run i))) q23 (Rep.reidx (Rep.reidx q3 q7) q16) :);
        have q25 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q9 (q16.run i)) q24 (Rep.reidx q10 q16) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q25 :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q27 _ (fun i => Gal((q9 (q16.run i)).K/ℚ)) (@Transfer.Prog.models_empty q16.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q18) :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (mat z) _ (fun i => Matrix (q2 (q7.run (q16.run i))) (q2 (q7.run (q16.run i))) (q9 (q16.run i)).K) q28 q26 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (branch z) _ (fun i => Gal((q9 (q16.run i)).K/ℚ) → Matrix (q2 (q7.run (q16.run i))) (q2 (q7.run (q16.run i))) (q9 (q16.run i)).K) q22 q30 :);
        have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q58 := (fun (q33 : Reidx q16.stage) (q34 : (i : ShelfModel.Sample) → FinEmb (q9 (q16.run (q33.run i))).K (q13 (q16.run (q33.run i))) → Gal((q9
        (q16.run (q33.run i))).K/ℚ) → Matrix (q2 (q7.run (q16.run (q33.run i)))) (q2 (q7.run (q16.run (q33.run i)))) (q9 (q16.run (q33.run i))).K) (q35 : Rep q33.stage A q34) => have q38 := (fun (q37 : ShelfModel.Sample) => q17
        (q33.run q37) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q9 (q16.run (q33.run i))) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx q10 q16) q33) :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ (fun i => q13 (q16.run (q33.run i))) q39 (Rep.reidx (Rep.reidx q14 q16) q33) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ =>
        FinEmb ρ.1.2.K ρ.2) _ _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _ (fun i => FinEmb (q9 (q16.run (q33.run i))).K (q13 (q16.run (q33.run i)))) (@Transfer.Prog.models_empty q33.stage) q41 :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q27 _ (fun i => Gal((q9 (q16.run (q33.run i))).K/ℚ)) q42 (@Transfer.Prog.rep_readType _ _ _ _ _ q39) :); have q44 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q5 _ (fun i => q2 (q7.run (q16.run (q33.run i)))) q43 (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q16) q33) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q9 (q16.run
        (q33.run i))) q44 (Rep.reidx (Rep.reidx q10 q16) q33) :); have q47 := (@Transfer.Prog.models_assumeProof q33.stage ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) _ q46
        (Settings.finite z.toSettings) (fun i => ⟨⟨⟨⟨PUnit.unit, FinEmb (q9 (q16.run (q33.run i))).K (q13 (q16.run (q33.run i)))⟩, Gal((q9 (q16.run (q33.run i))).K/ℚ)⟩, q2 (q7.run (q16.run (q33.run i)))⟩, q9 (q16.run
        (q33.run i))⟩) q38 q45 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q48 _ A _ q34 q47 q35 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _
        (NF.instOneElArrMat_1._proof_1 q12 q21 q27 q5) _ q45 :); have q52 := (@Transfer.Prog.models_push q33.stage
        ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ =>
        ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q48 (Transfer.Prog.push { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 } (fun
        (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) => ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q48 (Transfer.Prog.assumeProof
        ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) => Finite ρ.1.2) (HFinite q5) q46 q51) A) 1 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, FinEmb
        (q9 (q16.run (q33.run i))).K (q13 (q16.run (q33.run i)))⟩, Gal((q9 (q16.run (q33.run i))).K/ℚ)⟩, q2 (q7.run (q16.run (q33.run i)))⟩, q9 (q16.run (q33.run i))⟩, q17 (q33.run i)⟩, q34 i⟩) (fun i => 1) q49 q50 :);
        have q53 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q52) q35 :); have q56 := (fun (q54 : ShelfModel.Sample) => @q0 _ (q8 (q16.run (q33.run q54))) (q9 (q16.run (q33.run q54))) (q13 (q16.run (q33.run q54)))
        (q17 (q33.run q54)) (q34 q54) :); (Transfer.doneBase q33.stage _ (Transfer.finish _ _ q53 q56) :) :); (Transfer.discharge _ _ (localMat z p) _ _ q32 q58 :) :); (Transfer.dischargeProof _ _ _ (id
        (Settings.finite z.toSettings)) _ q15 q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type Nat.Primes) q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage
        (Type 1) StationField) q64 :) :); (Transfer.dischargeProof _ _ _ f _ q6 q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q67 :)
      exact Transfer.doneClose _ _ q69); clear p A f; intro capture f capture p capture A)
  let := @Fintype.ofFinite _ f
  rw [mul_one]

theorem scalar_commL {p} (x) (A : z.localMat p) :
    z.vertical p (z.scalar x) * A = A * z.vertical p (z.scalar x) := by
  have f := z.finite
  (suffices q0 : ∀ (capture : Type), (Finite capture) → ∀ (x8 : StationField), ∀ {x9 : Nat.Primes}, ∀ (x10 : Finite capture), ∀ (x11 : x8.K), ∀ (x12 : (FinEmb x8.K x9) → (@AlgEquiv ℚ x8.K x8.K _ _ _ (@DivisionRing.toRatAlgebra x8.K _
     (NF.Gal._proof_1 ⟨PUnit.unit, x8⟩)) (@DivisionRing.toRatAlgebra x8.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x8⟩))) → Matrix capture capture x8.K), @Eq ((FinEmb x8.K x9) → (@AlgEquiv ℚ x8.K x8.K _ _ _ (@DivisionRing.toRatAlgebra x8.K _
     (NF.Gal._proof_1 ⟨PUnit.unit, x8⟩)) (@DivisionRing.toRatAlgebra x8.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x8⟩))) → Matrix capture capture x8.K) (@HMul.hMul ((FinEmb x8.K x9) → (@AlgEquiv ℚ x8.K x8.K _ _ _ (@DivisionRing.toRatAlgebra x8.K _
     (NF.Gal._proof_1 ⟨PUnit.unit, x8⟩)) (@DivisionRing.toRatAlgebra x8.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x8⟩))) → Matrix capture capture x8.K) ((FinEmb x8.K x9) → (@AlgEquiv ℚ x8.K x8.K _ _ _ (@DivisionRing.toRatAlgebra x8.K _
     (NF.Gal._proof_1 ⟨PUnit.unit, x8⟩)) (@DivisionRing.toRatAlgebra x8.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x8⟩))) → Matrix capture capture x8.K) ((FinEmb x8.K x9) → (@AlgEquiv ℚ x8.K x8.K _ _ _ (@DivisionRing.toRatAlgebra x8.K _
     (NF.Gal._proof_1 ⟨PUnit.unit, x8⟩)) (@DivisionRing.toRatAlgebra x8.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x8⟩))) → Matrix capture capture x8.K) (@instHMul ((FinEmb x8.K x9) → (@AlgEquiv ℚ x8.K x8.K _ _ _ (@DivisionRing.toRatAlgebra x8.K _
     (NF.Gal._proof_1 ⟨PUnit.unit, x8⟩)) (@DivisionRing.toRatAlgebra x8.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x8⟩))) → Matrix capture capture x8.K) (@Pi.instMul (FinEmb x8.K x9) (fun (x13 : FinEmb x8.K x9) => (@AlgEquiv ℚ x8.K x8.K _ _ _
     (@DivisionRing.toRatAlgebra x8.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x8⟩)) (@DivisionRing.toRatAlgebra x8.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x8⟩))) → Matrix capture capture x8.K) (fun (i : FinEmb x8.K x9) => @Pi.instMul
     (@AlgEquiv ℚ x8.K x8.K _ _ _ (@DivisionRing.toRatAlgebra x8.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x8⟩)) (@DivisionRing.toRatAlgebra x8.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x8⟩))) (fun a => Matrix capture capture x8.K) (fun
     (x14 : @AlgEquiv ℚ x8.K x8.K _ _ _ (@DivisionRing.toRatAlgebra x8.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x8⟩)) (@DivisionRing.toRatAlgebra x8.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x8⟩))) => @Matrix.instMulOfFintypeOfAddCommMonoid capture x8.K
     (@Fintype.ofFinite capture (@NF.instMulElArrMatOfHFinite_1._proof_1 (@Sigma.mk
     ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ =>
     ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (@Sigma.mk ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ =>
     ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (@Subtype.mk ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) (@Sigma.mk ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type)
     (fun ρ => StationField) (@Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Type) (⟨PUnit.unit, FinEmb x8.K x9⟩) (@AlgEquiv ℚ x8.K x8.K _ _ _ (@DivisionRing.toRatAlgebra x8.K _
     (NF.Gal._proof_1 ⟨PUnit.unit, x8⟩)) (@DivisionRing.toRatAlgebra x8.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x8⟩)))) capture) x8) x10) (fun x x_1 => x11 • 1)) x12))) _ _)))) (fun x x_1 => x11 • 1) x12) (@HMul.hMul
     ((FinEmb x8.K x9) → (@AlgEquiv ℚ x8.K x8.K _ _ _ (@DivisionRing.toRatAlgebra x8.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x8⟩)) (@DivisionRing.toRatAlgebra x8.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x8⟩))) → Matrix capture capture x8.K)
     ((FinEmb x8.K x9) → (@AlgEquiv ℚ x8.K x8.K _ _ _ (@DivisionRing.toRatAlgebra x8.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x8⟩)) (@DivisionRing.toRatAlgebra x8.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x8⟩))) → Matrix capture capture x8.K)
     ((FinEmb x8.K x9) → (@AlgEquiv ℚ x8.K x8.K _ _ _ (@DivisionRing.toRatAlgebra x8.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x8⟩)) (@DivisionRing.toRatAlgebra x8.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x8⟩))) → Matrix capture capture x8.K) (@instHMul
     ((FinEmb x8.K x9) → (@AlgEquiv ℚ x8.K x8.K _ _ _ (@DivisionRing.toRatAlgebra x8.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x8⟩)) (@DivisionRing.toRatAlgebra x8.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x8⟩))) → Matrix capture capture x8.K) (@Pi.instMul
     (FinEmb x8.K x9) (fun (x13 : FinEmb x8.K x9) => (@AlgEquiv ℚ x8.K x8.K _ _ _ (@DivisionRing.toRatAlgebra x8.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x8⟩)) (@DivisionRing.toRatAlgebra x8.K _ (NF.Gal._proof_1
     ⟨PUnit.unit, x8⟩))) → Matrix capture capture x8.K) (fun (i : FinEmb x8.K x9) => @Pi.instMul (@AlgEquiv ℚ x8.K x8.K _ _ _ (@DivisionRing.toRatAlgebra x8.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x8⟩)) (@DivisionRing.toRatAlgebra x8.K _
     (NF.Gal._proof_1 ⟨PUnit.unit, x8⟩))) (fun a => Matrix capture capture x8.K) (fun (x14 : @AlgEquiv ℚ x8.K x8.K _ _ _ (@DivisionRing.toRatAlgebra x8.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x8⟩)) (@DivisionRing.toRatAlgebra x8.K _
     (NF.Gal._proof_1 ⟨PUnit.unit, x8⟩))) => @Matrix.instMulOfFintypeOfAddCommMonoid capture x8.K (@Fintype.ofFinite capture (@NF.instMulElArrMatOfHFinite_1._proof_1 (@Sigma.mk
     ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ =>
     ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (@Sigma.mk ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ =>
     ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (@Subtype.mk ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) (@Sigma.mk ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type)
     (fun ρ => StationField) (@Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Type) (⟨PUnit.unit, FinEmb x8.K x9⟩) (@AlgEquiv ℚ x8.K x8.K _ _ _ (@DivisionRing.toRatAlgebra x8.K _
     (NF.Gal._proof_1 ⟨PUnit.unit, x8⟩)) (@DivisionRing.toRatAlgebra x8.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x8⟩)))) capture) x8) x10) x12) (fun x x_1 => x11 • 1)))) _ _)))) x12 (fun x x_1 => x11 • 1)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q5 := z.L
      let q11 := fixed StationField
      let q12 := z.k
      let q24 := NF.fin q12 p
      let q30 := NF.Gal q12
      let q39 := scalar z x
      let q40 := vertical z p q39
      have q41 := @NF.instMulElArrMatOfHFinite_1._proof_2 q12 q24 q30 _ (Settings.finite z.toSettings) q40 A
      let q54 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => StationField) q11 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q24) q30) q5) q12
      let q60 := NF.mat q12 q5 q5
      let q65 := Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q11 Transfer.Prog.empty q12
      let q72 := Arr q24 (Arr q30 q60)
      have q73 := Settings.finite z.toSettings
      have q76 := @NF.instMulElArrMatOfHFinite_1._proof_2 q12 q24 q30 _ q73 A q40
      have q97 := fun (q1 : ShelfModel.Stage) => have q95 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q6 := (Transfer.tr_fact (IsHFinite q5) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q94 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), Finite (q2 (q7.run i))) => have q15 := (Transfer.tr_fact (IsHFinite q5) _
        (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ _ q2 q3 q7))) :); have q92 := (fun (q9 : ShelfModel.Sample → StationField)
        (q10 : Rep q7.stage q12 q9) => have q90 := (fun (q13 : ShelfModel.Sample → Nat.Primes) (q14 : Rep q7.stage p q13) => have q88 := (fun (q16 : Reidx q7.stage) (q17 : ∀ (i : ShelfModel.Sample), Finite (q2 (q7.run (q16.run i)))) =>
        have q86 := (fun (q18 : Reidx q16.stage) (q19 : (i : ShelfModel.Sample) → (q9 (q16.run (q18.run i))).K) (q20 : Rep q18.stage x q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q9
        (q16.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q10 q16) q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ (fun i => q13 (q16.run (q18.run i))) q21
        (Rep.reidx (Rep.reidx q14 q16) q18) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q24 _ (fun i => FinEmb (q9 (q16.run
        (q18.run i))).K (q13 (q16.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q16.run (q18.run i))))
        (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q16) q18) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q16.run (q18.run i)))) q26 (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q7) q16) q18) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q9 (q16.run (q18.run i))) q27 (Rep.reidx (Rep.reidx q10 q16) q18) :); have q29 := (Transfer.Prog.rep_readType _
        (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q28 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q30 _ (fun i => Gal((q9 (q16.run (q18.run i))).K/ℚ)) (@Transfer.Prog.models_empty q18.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ q21) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (mat z) _ (fun i => Matrix (q2 (q7.run (q16.run (q18.run i)))) (q2 (q7.run (q16.run (q18.run i)))) (q9 (q16.run
        (q18.run i))).K) q31 q29 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (branch z) _ (fun i => Gal((q9 (q16.run
        (q18.run i))).K/ℚ) → Matrix (q2 (q7.run (q16.run (q18.run i)))) (q2 (q7.run (q16.run (q18.run i)))) (q9 (q16.run (q18.run i))).K) q25 q33 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q34 :);
        have q84 := (fun (q36 : Reidx q18.stage) (q37 : (i : ShelfModel.Sample) → FinEmb (q9 (q16.run (q18.run (q36.run i)))).K (q13 (q16.run (q18.run (q36.run i)))) → Gal((q9 (q16.run (q18.run (q36.run i)))).K/ℚ) → Matrix (q2 (q7.run
        (q16.run (q18.run (q36.run i))))) (q2 (q7.run (q16.run (q18.run (q36.run i))))) (q9 (q16.run (q18.run (q36.run i)))).K) (q38 : Rep q36.stage A q37) => have q43 := (fun (q42 : ShelfModel.Sample) => q17 (q18.run (q36.run q42)) :);
        have q44 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q16) q18) q36 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q9 (q16.run (q18.run (q36.run i))))
        (@Transfer.Prog.models_empty q36.stage) q44 :); have q46 := (Rep.reidx (Rep.reidx (Rep.reidx q14 q16) q18) q36 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ (fun i => q13 (q16.run
        (q18.run (q36.run i)))) q45 q46 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q24 _ (fun i => FinEmb (q9 (q16.run (q18.run
        (q36.run i)))).K (q13 (q16.run (q18.run (q36.run i))))) (@Transfer.Prog.models_empty q36.stage) q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q30 _ (fun i => Gal((q9 (q16.run (q18.run (q36.run i)))).K/ℚ)) q49
        (@Transfer.Prog.rep_readType _ _ _ _ _ q45) :); have q51 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q16) q18) q36 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q16.run
        (q18.run (q36.run i))))) q50 q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q9 (q16.run (q18.run (q36.run i)))) q52 q44 :); have q55 := (@Transfer.Prog.models_assumeProof q36.stage
        ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) _ q54 (Settings.finite z.toSettings) (fun i => ⟨⟨⟨⟨PUnit.unit, FinEmb (q9 (q16.run (q18.run (q36.run i)))).K (q13 (q16.run (q18.run
        (q36.run i))))⟩, Gal((q9 (q16.run (q18.run (q36.run i)))).K/ℚ)⟩, q2 (q7.run (q16.run (q18.run (q36.run i))))⟩, q9 (q16.run (q18.run (q36.run i)))⟩) q43 q53 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _
        (NF.instOneElMat._proof_1 q12 q5) _ (@Transfer.Prog.models_push _ _ _ q11 _ q12 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q36.stage) q51) q44) :);
        have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q16.run (q18.run (q36.run i))))) q45 q51 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q16.run
        (q18.run (q36.run i))))) q57 q51 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K) (NF.K q12) _ x _ (fun i => q19 (q36.run i)) q58 (Rep.reidx q20 q36) :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) q60 _ 1 _ (fun i => 1) q59 q56 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instSMulElKMat._proof_1 q12 q5 q5 x 1) _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q11 _ z.k _ (fun i => q9 (q16.run (q18.run (q36.run i)))) (@Transfer.Prog.models_empty q36.stage) q44 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ z.L _ (fun i => q2 (q7.run (q16.run (q18.run
        (q36.run i))))) q63 q51 :); have q66 := (@Transfer.Prog.models_push q36.stage ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Matrix ρ.2 ρ.2 ρ.1.2.K) (mat z) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ =>
        Type) q4 q65 q5) q39 (fun i => ⟨⟨PUnit.unit, q9 (q16.run (q18.run (q36.run i)))⟩, q2 (q7.run (q16.run (q18.run (q36.run i))))⟩) (fun i => q19 (q36.run i) • 1) q64 q62 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _
        (vert._proof_1 z q39) _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q13 (q16.run (q18.run (q36.run i)))) q63 q46 :); have q69 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ z.L _ (fun i => q2 (q7.run (q16.run (q18.run (q36.run i))))) q68 q51 :); have q70 := (@Transfer.Prog.models_push q36.stage ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) (fun ρ =>
        Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K) (branch z) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ =>
        Nat.Primes) hPrimes q65 p) q5) (vert z q39) (fun i => ⟨⟨⟨PUnit.unit, q9 (q16.run (q18.run (q36.run i)))⟩, q13 (q16.run (q18.run (q36.run i)))⟩, q2 (q7.run (q16.run (q18.run (q36.run i))))⟩) (fun i x => q19
        (q36.run i) • 1) q69 q67 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (atPrime._proof_1 z p (vert z q39)) _ q70 :); have q74 := (@Transfer.Prog.models_push q36.stage
        ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q72 (Transfer.Prog.assumeProof
        ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) (HFinite q5) q54 q73) q40 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, FinEmb (q9 (q16.run (q18.run (q36.run i)))).K (q13 (q16.run (q18.run
        (q36.run i))))⟩, Gal((q9 (q16.run (q18.run (q36.run i)))).K/ℚ)⟩, q2 (q7.run (q16.run (q18.run (q36.run i))))⟩, q9 (q16.run (q18.run (q36.run i)))⟩, q17 (q18.run (q36.run i))⟩) (fun i x x_1 => q19 (q36.run i) • 1) q55 q71 :);
        have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q72 _ A _ q37 q74 q38 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ q76 _
        (@Transfer.Prog.models_push _ _ _ q72 _ q40 _ _ (@Transfer.Prog.models_push _ _ _ q72 _ A _ q37 q55 q38) q71) :); have q78 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q41 _ q75) q77 :);
        have q82 : (∀ (q79 : ShelfModel.Sample), @Eq (FinEmb (q9 (q16.run (q18.run (q36.run q79)))).K (q13 (q16.run (q18.run (q36.run q79)))) → Gal((q9 (q16.run (q18.run (q36.run q79)))).K/ℚ) → Matrix (q2 (q7.run (q16.run (q18.run
          (q36.run q79))))) (q2 (q7.run (q16.run (q18.run (q36.run q79))))) (q9 (q16.run (q18.run (q36.run q79)))).K) (@HMul.hMul (FinEmb (q9 (q16.run (q18.run (q36.run q79)))).K (q13 (q16.run (q18.run (q36.run q79)))) → Gal((q9 (q16.run
          (q18.run (q36.run q79)))).K/ℚ) → Matrix (q2 (q7.run (q16.run (q18.run (q36.run q79))))) (q2 (q7.run (q16.run (q18.run (q36.run q79))))) (q9 (q16.run (q18.run (q36.run q79)))).K) (FinEmb (q9 (q16.run (q18.run (q36.run q79)))).K
          (q13 (q16.run (q18.run (q36.run q79)))) → Gal((q9 (q16.run (q18.run (q36.run q79)))).K/ℚ) → Matrix (q2 (q7.run (q16.run (q18.run (q36.run q79))))) (q2 (q7.run (q16.run (q18.run (q36.run q79))))) (q9 (q16.run (q18.run
          (q36.run q79)))).K) (FinEmb (q9 (q16.run (q18.run (q36.run q79)))).K (q13 (q16.run (q18.run (q36.run q79)))) → Gal((q9 (q16.run (q18.run (q36.run q79)))).K/ℚ) → Matrix (q2 (q7.run (q16.run (q18.run (q36.run q79))))) (q2 (q7.run
          (q16.run (q18.run (q36.run q79))))) (q9 (q16.run (q18.run (q36.run q79)))).K) (@instHMul (FinEmb (q9 (q16.run (q18.run (q36.run q79)))).K (q13 (q16.run (q18.run (q36.run q79)))) → Gal((q9 (q16.run (q18.run
          (q36.run q79)))).K/ℚ) → Matrix (q2 (q7.run (q16.run (q18.run (q36.run q79))))) (q2 (q7.run (q16.run (q18.run (q36.run q79))))) (q9 (q16.run (q18.run (q36.run q79)))).K) (@Pi.instMul (FinEmb (q9 (q16.run (q18.run (q36.run q79)))).K
          (q13 (q16.run (q18.run (q36.run q79))))) (fun a => Gal((q9 (q16.run (q18.run (q36.run q79)))).K/ℚ) → Matrix (q2 (q7.run (q16.run (q18.run (q36.run q79))))) (q2 (q7.run (q16.run (q18.run (q36.run q79))))) (q9 (q16.run (q18.run
          (q36.run q79)))).K) (fun (i : FinEmb (q9 (q16.run (q18.run (q36.run q79)))).K (q13 (q16.run (q18.run (q36.run q79))))) => @Pi.instMul (Gal((q9 (q16.run (q18.run (q36.run q79)))).K/ℚ)) (fun a => Matrix (q2 (q7.run (q16.run (q18.run
          (q36.run q79))))) (q2 (q7.run (q16.run (q18.run (q36.run q79))))) (q9 (q16.run (q18.run (q36.run q79)))).K) (fun (x86 : Gal((q9 (q16.run (q18.run (q36.run q79)))).K/ℚ)) => @Matrix.instMulOfFintypeOfAddCommMonoid (q2 (q7.run
          (q16.run (q18.run (q36.run q79))))) ((q9 (q16.run (q18.run (q36.run q79)))).K) (Fintype.ofFinite (q2 (q7.run (q16.run (q18.run (q36.run q79)))))) _ _)))) (fun x x_1 => q19 (q36.run q79) • 1) (q37 q79)) (@HMul.hMul (FinEmb (q9
          (q16.run (q18.run (q36.run q79)))).K (q13 (q16.run (q18.run (q36.run q79)))) → Gal((q9 (q16.run (q18.run (q36.run q79)))).K/ℚ) → Matrix (q2 (q7.run (q16.run (q18.run (q36.run q79))))) (q2 (q7.run (q16.run (q18.run
          (q36.run q79))))) (q9 (q16.run (q18.run (q36.run q79)))).K) (FinEmb (q9 (q16.run (q18.run (q36.run q79)))).K (q13 (q16.run (q18.run (q36.run q79)))) → Gal((q9 (q16.run (q18.run (q36.run q79)))).K/ℚ) → Matrix (q2 (q7.run (q16.run
          (q18.run (q36.run q79))))) (q2 (q7.run (q16.run (q18.run (q36.run q79))))) (q9 (q16.run (q18.run (q36.run q79)))).K) (FinEmb (q9 (q16.run (q18.run (q36.run q79)))).K (q13 (q16.run (q18.run (q36.run q79)))) → Gal((q9 (q16.run
          (q18.run (q36.run q79)))).K/ℚ) → Matrix (q2 (q7.run (q16.run (q18.run (q36.run q79))))) (q2 (q7.run (q16.run (q18.run (q36.run q79))))) (q9 (q16.run (q18.run (q36.run q79)))).K) (@instHMul (FinEmb (q9 (q16.run (q18.run
          (q36.run q79)))).K (q13 (q16.run (q18.run (q36.run q79)))) → Gal((q9 (q16.run (q18.run (q36.run q79)))).K/ℚ) → Matrix (q2 (q7.run (q16.run (q18.run (q36.run q79))))) (q2 (q7.run (q16.run (q18.run (q36.run q79))))) (q9 (q16.run
          (q18.run (q36.run q79)))).K) (@Pi.instMul (FinEmb (q9 (q16.run (q18.run (q36.run q79)))).K (q13 (q16.run (q18.run (q36.run q79))))) (fun a => Gal((q9 (q16.run (q18.run (q36.run q79)))).K/ℚ) → Matrix (q2 (q7.run (q16.run (q18.run
          (q36.run q79))))) (q2 (q7.run (q16.run (q18.run (q36.run q79))))) (q9 (q16.run (q18.run (q36.run q79)))).K) (fun (i : FinEmb (q9 (q16.run (q18.run (q36.run q79)))).K (q13 (q16.run (q18.run (q36.run q79))))) => @Pi.instMul (Gal((q9
          (q16.run (q18.run (q36.run q79)))).K/ℚ)) (fun a => Matrix (q2 (q7.run (q16.run (q18.run (q36.run q79))))) (q2 (q7.run (q16.run (q18.run (q36.run q79))))) (q9 (q16.run (q18.run (q36.run q79)))).K) (fun (x86 : Gal((q9 (q16.run
          (q18.run (q36.run q79)))).K/ℚ)) => @Matrix.instMulOfFintypeOfAddCommMonoid (q2 (q7.run (q16.run (q18.run (q36.run q79))))) ((q9 (q16.run (q18.run (q36.run q79)))).K) (Fintype.ofFinite (q2 (q7.run (q16.run (q18.run
          (q36.run q79)))))) _ _)))) (q37 q79) (fun x x_1 => q19 (q36.run q79) • 1))) := (fun (q79 : ShelfModel.Sample) => let q80 := (q16.run (q18.run (q36.run q79)) :); (@q0 _ (q8 q80) (q9 q80) (q13 q80) (q17 (q18.run (q36.run q79))) (q19
        (q36.run q79)) (q37 q79) :) :); (Transfer.doneBase q36.stage _ (Transfer.finish _ _ q78 q82) :) :); (Transfer.discharge _ _ (localMat z p) _ _ q35 q84 :) :); (Transfer.discharge _ _ (NF.K q12) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q11 _ q12 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q11 _ _ q9 q10 q16))) q86 :) :); (Transfer.dischargeProof _ _ _ (id
        (Settings.finite z.toSettings)) _ q15 q88 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type Nat.Primes) q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage
        (Type 1) StationField) q92 :) :); (Transfer.dischargeProof _ _ _ f _ q6 q94 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q95 :)
      exact Transfer.doneClose _ _ q97); clear p x A f; intro capture f capture p capture x A)
  let := @Fintype.ofFinite _ f
  funext v σ
  simp

theorem powComm {p} (e) (A : z.localMat p) :
    z.vertical p (z.powMat p e) * A = A * z.vertical p (z.powMat p e) :=
  z.scalar_commL _ _

end Params

namespace Plates
open Params Classical
variable {plain : Bool} (z : Plates plain) [FlightPage z]

theorem fliesV {p A} (h : z.k.IntegralAt p A) (s m) : z.FliesV s p m m A :=
  z.flies_coherent ((z.okLocal_vertical).mpr h) (z.coherent_vertical ..) le_rfl le_rfl s

theorem _root_.OAI.NumberTheory.RankCircuits.Square.Params.OK.flies
    {z : Plates plain} [FlightPage z] {A} (h : z.OK A) (s p m) : z.FliesV s p m m A :=
  z.fliesV (h.integralAt p) s m

theorem flies_pow (s p m) (e : ℕˢ) : z.FliesV s p m m (z.powMat p e) :=
  (z.ok_powMat p e).flies s p m

theorem fliesV_iff {s p m A} :
    z.FliesV s p m m A ↔ z.k.IntegralAt p A := by
  refine ⟨fun h => ?_, fun h => z.fliesV h _ _⟩
  have e := z.flies_ok h
  rwa [sub_self, powMat_zero, vertical_one, one_mulL, okLocal_vertical] at e

theorem sub_refl (s p m) : z.Sub s p m m :=
  z.sub_shape le_rfl le_rfl s p

theorem flies_to_sub {s p m n o A} (h : z.Sub s p n o) (j : z.Flies s p m n A) :
    z.Flies s p m o A := by
  rw [← z.one_mulL A]; exact z.flies_mul h j

theorem flies_from_sub {s p m n o A} (h : z.Flies s p n o A) (j : z.Sub s p m n) :
    z.Flies s p m o A := by
  rw [← z.mul_oneL A]; exact z.flies_mul h j

theorem Sub.trans {z : Plates plain} [FlightPage z] {s p m n o} (h : Sub z s p m n) (j : z.Sub s p n o) :
    z.Sub s p m o :=
  z.flies_to_sub j h

theorem flies_twist_neg (s p m e) :
    z.FliesV s p (m.twist e) m (z.powMat p (-e)) := by
  have h := z.flies_twist s p (m.twist e) (-e)
  rwa [← Mode.twist_add, add_neg_cancel, Mode.twist_zero] at h

set_option maxHeartbeats 4000000 in
theorem twist_flies {s p m n A} (h : z.Flies s p m n A) (e) :
    z.Flies s p (m.twist e) (n.twist e) A := by
  have g := z.flies_mul (z.flies_twist s p n e) (z.flies_mul h (z.flies_twist_neg s p m e))
  have assoc (A B C : z.localMat p) : A*(B*C) = A*B*C := by
    have f := z.finite; (suffices q0 : ∀ (capture : Type), (Finite capture) → ∀ (x18 : StationField), ∀ {x19 : Nat.Primes}, ∀ (x20 : Finite capture), ∀ (x21 : (FinEmb x18.K x19) → (@AlgEquiv ℚ x18.K x18.K _ _ _
                           (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1
                           ⟨PUnit.unit, x18⟩))) → Matrix capture capture x18.K), ∀ (x22 : (FinEmb x18.K x19) → (@AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))
                           (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))) → Matrix capture capture x18.K), ∀ (x23 : (FinEmb x18.K x19) → (@AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _
                           (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))) → Matrix capture capture x18.K), @Eq ((FinEmb x18.K x19) → (@AlgEquiv ℚ x18.K x18.K _ _ _
                           (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))) → Matrix capture capture x18.K) (@HMul.hMul
                           ((FinEmb x18.K x19) → (@AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1
                           ⟨PUnit.unit, x18⟩))) → Matrix capture capture x18.K) ((FinEmb x18.K x19) → (@AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))
                           (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))) → Matrix capture capture x18.K) ((FinEmb x18.K x19) → (@AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1
                           ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))) → Matrix capture capture x18.K) (@instHMul ((FinEmb x18.K x19) → (@AlgEquiv ℚ x18.K x18.K _ _ _
                           (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))) → Matrix capture capture x18.K) (@Pi.instMul (FinEmb x18.K x19)
                           (fun (x24 : FinEmb x18.K x19) => (@AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1
                           ⟨PUnit.unit, x18⟩))) → Matrix capture capture x18.K) (fun (i : FinEmb x18.K x19) => @Pi.instMul (@AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))
                           (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))) (fun a => Matrix capture capture x18.K) (fun (x25 : @AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1
                           ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))) => @Matrix.instMulOfFintypeOfAddCommMonoid capture x18.K (@Fintype.ofFinite capture
                           (@NF.instMulElArrMatOfHFinite_1._proof_1 (@Sigma.mk
                           ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ =>
                           ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (@Sigma.mk ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ =>
                           ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (@Subtype.mk ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) (@Sigma.mk
                           ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => StationField) (@Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                           (⟨PUnit.unit, FinEmb x18.K x19⟩) (@AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1
                           ⟨PUnit.unit, x18⟩)))) capture) x18) x20) x21) (@HMul.hMul ((FinEmb x18.K x19) → (@AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))
                           (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))) → Matrix capture capture x18.K) ((FinEmb x18.K x19) → (@AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1
                           ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))) → Matrix capture capture x18.K) ((FinEmb x18.K x19) → (@AlgEquiv ℚ x18.K x18.K _ _ _
                           (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))) → Matrix capture capture x18.K) (@instHMul
                           ((FinEmb x18.K x19) → (@AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1
                           ⟨PUnit.unit, x18⟩))) → Matrix capture capture x18.K) (@Pi.instMul (FinEmb x18.K x19) (fun (x26 : FinEmb x18.K x19) => (@AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1
                           ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))) → Matrix capture capture x18.K) (fun (x26 : FinEmb x18.K x19) => @Pi.instMul (@AlgEquiv ℚ x18.K x18.K _ _ _
                           (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))) (fun a => Matrix capture capture x18.K) (fun
                           (x27 : @AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))) =>
                           @Matrix.instMulOfFintypeOfAddCommMonoid capture x18.K (@Fintype.ofFinite capture (@NF.instMulElArrMatOfHFinite_1._proof_1 (@Sigma.mk
                           ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ =>
                           ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (@Sigma.mk ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ =>
                           ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (@Subtype.mk ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) (@Sigma.mk
                           ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => StationField) (@Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                           (⟨PUnit.unit, FinEmb x18.K x19⟩) (@AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1
                           ⟨PUnit.unit, x18⟩)))) capture) x18) x20) x22) x23))) _ _)))) x22 x23)))) _ _)))) x21 (@HMul.hMul ((FinEmb x18.K x19) → (@AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1
                           ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))) → Matrix capture capture x18.K) ((FinEmb x18.K x19) → (@AlgEquiv ℚ x18.K x18.K _ _ _
                           (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))) → Matrix capture capture x18.K)
                           ((FinEmb x18.K x19) → (@AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1
                           ⟨PUnit.unit, x18⟩))) → Matrix capture capture x18.K) (@instHMul ((FinEmb x18.K x19) → (@AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))
                           (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))) → Matrix capture capture x18.K) (@Pi.instMul (FinEmb x18.K x19) (fun (x24 : FinEmb x18.K x19) => (@AlgEquiv ℚ x18.K x18.K _ _ _
                           (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))) → Matrix capture capture x18.K) (fun (i : FinEmb x18.K x19) =>
                           @Pi.instMul (@AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))) (fun a =>
                           Matrix capture capture x18.K) (fun (x25 : @AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1
                           ⟨PUnit.unit, x18⟩))) => @Matrix.instMulOfFintypeOfAddCommMonoid capture x18.K (@Fintype.ofFinite capture (@NF.instMulElArrMatOfHFinite_1._proof_1 (@Sigma.mk
                           ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ =>
                           ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (@Sigma.mk ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ =>
                           ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (@Subtype.mk ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) (@Sigma.mk
                           ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => StationField) (@Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                           (⟨PUnit.unit, FinEmb x18.K x19⟩) (@AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1
                           ⟨PUnit.unit, x18⟩)))) capture) x18) x20) x22) x23))) _ _)))) x22 x23)) (@HMul.hMul ((FinEmb x18.K x19) → (@AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))
                           (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))) → Matrix capture capture x18.K) ((FinEmb x18.K x19) → (@AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1
                           ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))) → Matrix capture capture x18.K) ((FinEmb x18.K x19) → (@AlgEquiv ℚ x18.K x18.K _ _ _
                           (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))) → Matrix capture capture x18.K) (@instHMul
                           ((FinEmb x18.K x19) → (@AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1
                           ⟨PUnit.unit, x18⟩))) → Matrix capture capture x18.K) (@Pi.instMul (FinEmb x18.K x19) (fun (x24 : FinEmb x18.K x19) => (@AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1
                           ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))) → Matrix capture capture x18.K) (fun (i : FinEmb x18.K x19) => @Pi.instMul (@AlgEquiv ℚ x18.K x18.K _ _ _
                           (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))) (fun a => Matrix capture capture x18.K) (fun
                           (x25 : @AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))) =>
                           @Matrix.instMulOfFintypeOfAddCommMonoid capture x18.K (@Fintype.ofFinite capture (@NF.instMulElArrMatOfHFinite_1._proof_1 (@Sigma.mk
                           ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ =>
                           ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (@Sigma.mk ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ =>
                           ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (@Subtype.mk ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) (@Sigma.mk
                           ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => StationField) (@Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                           (⟨PUnit.unit, FinEmb x18.K x19⟩) (@AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1
                           ⟨PUnit.unit, x18⟩)))) capture) x18) x20) (@HMul.hMul ((FinEmb x18.K x19) → (@AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))
                           (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))) → Matrix capture capture x18.K) ((FinEmb x18.K x19) → (@AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1
                           ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))) → Matrix capture capture x18.K) ((FinEmb x18.K x19) → (@AlgEquiv ℚ x18.K x18.K _ _ _
                           (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))) → Matrix capture capture x18.K) (@instHMul
                           ((FinEmb x18.K x19) → (@AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1
                           ⟨PUnit.unit, x18⟩))) → Matrix capture capture x18.K) (@Pi.instMul (FinEmb x18.K x19) (fun (x26 : FinEmb x18.K x19) => (@AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1
                           ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))) → Matrix capture capture x18.K) (fun (x26 : FinEmb x18.K x19) => @Pi.instMul (@AlgEquiv ℚ x18.K x18.K _ _ _
                           (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))) (fun a => Matrix capture capture x18.K) (fun
                           (x27 : @AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))) =>
                           @Matrix.instMulOfFintypeOfAddCommMonoid capture x18.K (@Fintype.ofFinite capture (@NF.instMulElArrMatOfHFinite_1._proof_1 (@Sigma.mk
                           ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ =>
                           ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (@Sigma.mk ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ =>
                           ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (@Subtype.mk ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) (@Sigma.mk
                           ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => StationField) (@Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                           (⟨PUnit.unit, FinEmb x18.K x19⟩) (@AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1
                           ⟨PUnit.unit, x18⟩)))) capture) x18) x20) x21) x22))) _ _)))) x21 x22)) x23))) _ _)))) (@HMul.hMul ((FinEmb x18.K x19) → (@AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1
                           ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))) → Matrix capture capture x18.K) ((FinEmb x18.K x19) → (@AlgEquiv ℚ x18.K x18.K _ _ _
                           (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))) → Matrix capture capture x18.K)
                           ((FinEmb x18.K x19) → (@AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1
                           ⟨PUnit.unit, x18⟩))) → Matrix capture capture x18.K) (@instHMul ((FinEmb x18.K x19) → (@AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))
                           (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))) → Matrix capture capture x18.K) (@Pi.instMul (FinEmb x18.K x19) (fun (x24 : FinEmb x18.K x19) => (@AlgEquiv ℚ x18.K x18.K _ _ _
                           (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))) → Matrix capture capture x18.K) (fun (i : FinEmb x18.K x19) =>
                           @Pi.instMul (@AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩))) (fun a =>
                           Matrix capture capture x18.K) (fun (x25 : @AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1
                           ⟨PUnit.unit, x18⟩))) => @Matrix.instMulOfFintypeOfAddCommMonoid capture x18.K (@Fintype.ofFinite capture (@NF.instMulElArrMatOfHFinite_1._proof_1 (@Sigma.mk
                           ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ =>
                           ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (@Sigma.mk ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ =>
                           ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (@Subtype.mk ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) (@Sigma.mk
                           ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => StationField) (@Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                           (⟨PUnit.unit, FinEmb x18.K x19⟩) (@AlgEquiv ℚ x18.K x18.K _ _ _ (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x18⟩)) (@DivisionRing.toRatAlgebra x18.K _ (NF.Gal._proof_1
                           ⟨PUnit.unit, x18⟩)))) capture) x18) x20) x21) x22))) _ _)))) x21 x22) x23) from (by
                            set_option backward.isDefEq.respectTransparency false in
                            let q4 := GermKit.U.standard Type
                            let q5 := z.toParams
                            let q6 := q5.toSettings
                            let q7 := q6.L
                            let q13 := fixed StationField
                            let q14 := q5.k
                            let q23 := NF.fin q14 p
                            let q29 := mat q5
                            let q30 := NF.Gal q14
                            let q34 := branch q5
                            let q40 := localMat q5 p
                            have q75 := Settings.finite q6
                            have q76 := @NF.instMulElArrMatOfHFinite_1._proof_2 q14 q23 q30 _ (Settings.finite q6) A (B * C)
                            let q88 := Arr q23 (Arr q30 (NF.mat q14 q7 q7))
                            have q90 := @NF.instMulElArrMatOfHFinite_1._proof_2 q14 q23 q30 _ q75 B C
                            have q93 := @NF.instMulElArrMatOfHFinite_1._proof_2 q14 q23 q30 _ q75 (A * B) C
                            have q94 := @NF.instMulElArrMatOfHFinite_1._proof_2 q14 q23 q30 _ q75 A B
                            have q116 := fun (q1 : ShelfModel.Stage) => have q114 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q7 q2) => have q8 := (Transfer.tr_fact (IsHFinite q7) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _
                              (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ q7 _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q113 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), Finite (q2 (q9.run i))) =>
                              have q17 := (Transfer.tr_fact (IsHFinite q7) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q7 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ _ q2 q3 q9))) :);
                              have q111 := (fun (q11 : ShelfModel.Sample → StationField) (q12 : Rep q9.stage q14 q11) => have q109 := (fun (q15 : ShelfModel.Sample → Nat.Primes) (q16 : Rep q9.stage p q15) => have q107 := (fun
                              (q18 : Reidx q9.stage) (q19 : ∀ (i : ShelfModel.Sample), Finite (q2 (q9.run (q18.run i)))) => have q20 := (Transfer.Prog.models_push _ (fun ρ => StationField) q13 _ q14 _ (fun i => q11 (q18.run i))
                              (@Transfer.Prog.models_empty q18.stage) (@Rep.reidx _ q13 _ _ q11 q12 q18) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ (fun i => q15 (q18.run i)) q20
                              (Rep.reidx q16 q18) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q21 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q23 _ (fun i => FinEmb (q11
                              (q18.run i)).K (q15 (q18.run i))) (@Transfer.Prog.models_empty q18.stage) q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q2 (q9.run (q18.run i)))
                              (@Transfer.Prog.models_empty q18.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx q1 q4 _ _ q2 q3 q9) q18) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q2 (q9.run (q18.run i))) q25
                              (@Rep.reidx _ q4 _ _ _ (@Rep.reidx q1 q4 _ _ q2 q3 q9) q18) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => StationField) q13 _ q14 _ (fun i => q11 (q18.run i)) q26 (@Rep.reidx _ q13 _ _ q11 q12 q18) :);
                              have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q27 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q30 _ (fun i => Gal((q11 (q18.run i)).K/ℚ))
                              (@Transfer.Prog.models_empty q18.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q20) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _ (fun i => Matrix (q2 (q9.run (q18.run i))) (q2 (q9.run
                              (q18.run i))) (q11 (q18.run i)).K) q31 q28 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q34 _ (fun i => Gal((q11
                              (q18.run i)).K/ℚ) → Matrix (q2 (q9.run (q18.run i))) (q2 (q9.run (q18.run i))) (q11 (q18.run i)).K) q24 q33 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q106 := (fun
                              (q37 : Reidx q18.stage) (q38 : (i : ShelfModel.Sample) → FinEmb (q11 (q18.run (q37.run i))).K (q15 (q18.run (q37.run i))) → Gal((q11 (q18.run (q37.run i))).K/ℚ) → Matrix (q2 (q9.run (q18.run (q37.run i)))) (q2
                              (q9.run (q18.run (q37.run i)))) (q11 (q18.run (q37.run i))).K) (q39 : Rep q37.stage A q38) => have q41 := (Transfer.Prog.models_push _ (fun ρ => StationField) q13 _ q14 _ (fun i => q11 (q18.run (q37.run i)))
                              (@Transfer.Prog.models_empty q37.stage) (@Rep.reidx _ q13 _ _ _ (@Rep.reidx _ q13 _ _ q11 q12 q18) q37) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ (fun i => q15
                              (q18.run (q37.run i))) q41 (Rep.reidx (Rep.reidx q16 q18) q37) :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ =>
                              Type) q4 _ q23 _ (fun i => FinEmb (q11 (q18.run (q37.run i))).K (q15 (q18.run (q37.run i)))) (@Transfer.Prog.models_empty q37.stage) q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _
                              (fun i => q2 (q9.run (q18.run (q37.run i)))) (@Transfer.Prog.models_empty q37.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx q1 q4 _ _ q2 q3 q9) q18) q37) :);
                              have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q2 (q9.run (q18.run (q37.run i)))) q45 (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx q1 q4 _ _ q2 q3 q9) q18) q37) :);
                              have q47 := (Transfer.Prog.models_push _ (fun ρ => StationField) q13 _ q14 _ (fun i => q11 (q18.run (q37.run i))) q46 (@Rep.reidx _ q13 _ _ _ (@Rep.reidx _ q13 _ _ q11 q12 q18) q37) :);
                              have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q30 _ (fun i => Gal((q11 (q18.run (q37.run i))).K/ℚ))
                              (@Transfer.Prog.models_empty q37.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q41) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _ (fun i => Matrix (q2 (q9.run (q18.run (q37.run i))))
                              (q2 (q9.run (q18.run (q37.run i)))) (q11 (q18.run (q37.run i))).K) q49 q48 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ =>
                              Type) q4 _ q34 _ (fun i => Gal((q11 (q18.run (q37.run i))).K/ℚ) → Matrix (q2 (q9.run (q18.run (q37.run i)))) (q2 (q9.run (q18.run (q37.run i)))) (q11 (q18.run (q37.run i))).K) q44 q51 :);
                              have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q52 :); have q105 := (fun (q54 : Reidx q37.stage) (q55 : (i : ShelfModel.Sample) → FinEmb (q11 (q18.run (q37.run (q54.run i)))).K (q15
                              (q18.run (q37.run (q54.run i)))) → Gal((q11 (q18.run (q37.run (q54.run i)))).K/ℚ) → Matrix (q2 (q9.run (q18.run (q37.run (q54.run i))))) (q2 (q9.run (q18.run (q37.run (q54.run i))))) (q11 (q18.run (q37.run
                              (q54.run i)))).K) (q56 : Rep q54.stage B q55) => have q57 := (Transfer.Prog.models_push _ (fun ρ => StationField) q13 _ q14 _ (fun i => q11 (q18.run (q37.run (q54.run i))))
                              (@Transfer.Prog.models_empty q54.stage) (@Rep.reidx _ q13 _ _ _ (@Rep.reidx _ q13 _ _ _ (@Rep.reidx _ q13 _ _ q11 q12 q18) q37) q54) :); have q58 := (Rep.reidx (Rep.reidx (Rep.reidx q16 q18) q37) q54 :);
                              have q59 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ (fun i => q15 (q18.run (q37.run (q54.run i)))) q57 q58 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ =>
                              FinEmb ρ.1.2.K ρ.2) _ _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q23 _ (fun i => FinEmb (q11 (q18.run (q37.run (q54.run i)))).K (q15 (q18.run (q37.run (q54.run i)))))
                              (@Transfer.Prog.models_empty q54.stage) q60 :); have q62 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx q1 q4 _ _ q2 q3 q9) q18) q37) q54 :); have q63 := (Transfer.Prog.models_push _
                              (fun ρ => Type) q4 _ q7 _ (fun i => q2 (q9.run (q18.run (q37.run (q54.run i))))) (@Transfer.Prog.models_empty q54.stage) q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q2
                              (q9.run (q18.run (q37.run (q54.run i))))) q63 q62 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => StationField) q13 _ q14 _ (fun i => q11 (q18.run (q37.run (q54.run i)))) q64 (@Rep.reidx _ q13 _ _ _
                              (@Rep.reidx _ q13 _ _ _ (@Rep.reidx _ q13 _ _ q11 q12 q18) q37) q54) :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q65 :); have q67 := (Transfer.Prog.models_push _
                              (fun ρ => Type) q4 _ q30 _ (fun i => Gal((q11 (q18.run (q37.run (q54.run i)))).K/ℚ)) (@Transfer.Prog.models_empty q54.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q57) :);
                              have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _ (fun i => Matrix (q2 (q9.run (q18.run (q37.run (q54.run i))))) (q2 (q9.run (q18.run (q37.run (q54.run i))))) (q11 (q18.run (q37.run
                              (q54.run i)))).K) q67 q66 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q34 _ (fun i => Gal((q11 (q18.run
                              (q37.run (q54.run i)))).K/ℚ) → Matrix (q2 (q9.run (q18.run (q37.run (q54.run i))))) (q2 (q9.run (q18.run (q37.run (q54.run i))))) (q11 (q18.run (q37.run (q54.run i)))).K) q61 q69 :);
                              have q71 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q70 :); have q104 := (fun (q72 : Reidx q54.stage) (q73 : (i : ShelfModel.Sample) → FinEmb (q11 (q18.run (q37.run (q54.run (q72.run i))))).K
                              (q15 (q18.run (q37.run (q54.run (q72.run i))))) → Gal((q11 (q18.run (q37.run (q54.run (q72.run i))))).K/ℚ) → Matrix (q2 (q9.run (q18.run (q37.run (q54.run (q72.run i)))))) (q2 (q9.run (q18.run (q37.run (q54.run
                              (q72.run i)))))) (q11 (q18.run (q37.run (q54.run (q72.run i))))).K) (q74 : Rep q72.stage C q73) => have q78 := (fun (q77 : ShelfModel.Sample) => q19 (q37.run (q54.run (q72.run q77))) :); have q79 := (Rep.reidx
                              (@Rep.reidx _ q13 _ _ _ (@Rep.reidx _ q13 _ _ _ (@Rep.reidx _ q13 _ _ q11 q12 q18) q37) q54) q72 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => StationField) q13 _ q14 _ (fun i => q11 (q18.run (q37.run
                              (q54.run (q72.run i))))) (@Transfer.Prog.models_empty q72.stage) q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ (fun i => q15 (q18.run (q37.run (q54.run
                              (q72.run i))))) q80 (Rep.reidx q58 q72) :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q23 _ (fun i =>
                              FinEmb (q11 (q18.run (q37.run (q54.run (q72.run i))))).K (q15 (q18.run (q37.run (q54.run (q72.run i)))))) (@Transfer.Prog.models_empty q72.stage) q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ =>
                              Type) q4 _ q30 _ (fun i => Gal((q11 (q18.run (q37.run (q54.run (q72.run i))))).K/ℚ)) q83 (@Transfer.Prog.rep_readType _ _ _ _ _ q80) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _
                              (fun i => q2 (q9.run (q18.run (q37.run (q54.run (q72.run i)))))) q84 (@Rep.reidx _ q4 _ _ _ q62 q72) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => StationField) q13 _ q14 _ (fun i => q11 (q18.run
                              (q37.run (q54.run (q72.run i))))) q85 q79 :); have q87 := (@Transfer.Prog.models_assumeProof q72.stage ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) _
                              (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => StationField) q13 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push
                              ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q23) q30) q7) q14) q75 (fun i => ⟨⟨⟨⟨PUnit.unit, FinEmb (q11 (q18.run (q37.run (q54.run
                              (q72.run i))))).K (q15 (q18.run (q37.run (q54.run (q72.run i)))))⟩, Gal((q11 (q18.run (q37.run (q54.run (q72.run i))))).K/ℚ)⟩, q2 (q9.run (q18.run (q37.run (q54.run (q72.run i)))))⟩, q11 (q18.run (q37.run
                              (q54.run (q72.run i))))⟩) q78 q86 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q88 _ A _ (fun i => q38 (q54.run (q72.run i))) q87
                              (@Rep.reidx _ q40 _ A _ (@Rep.reidx _ q40 _ A q38 q39 q54) q72) :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ q90 _ (@Transfer.Prog.models_push _ _ _ q88 _ C _ q73
                              (@Transfer.Prog.models_push _ _ _ q88 _ B _ _ q87 (@Rep.reidx _ q40 _ B q55 q56 q72)) q74) :); have q92 := (Transfer.Prog.models_push _ (fun ρ =>
                              ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q88 _ (B * C) _ (fun (i : ShelfModel.Sample) => @HMul.hMul (FinEmb (q11 (q18.run (q37.run (q54.run (q72.run i))))).K (q15 (q18.run (q37.run
                              (q54.run (q72.run i))))) → Gal((q11 (q18.run (q37.run (q54.run (q72.run i))))).K/ℚ) → Matrix (q2 (q9.run (q18.run (q37.run (q54.run (q72.run i)))))) (q2 (q9.run (q18.run (q37.run (q54.run (q72.run i)))))) (q11
                              (q18.run (q37.run (q54.run (q72.run i))))).K) (FinEmb (q11 (q18.run (q37.run (q54.run (q72.run i))))).K (q15 (q18.run (q37.run (q54.run (q72.run i))))) → Gal((q11 (q18.run (q37.run (q54.run
                              (q72.run i))))).K/ℚ) → Matrix (q2 (q9.run (q18.run (q37.run (q54.run (q72.run i)))))) (q2 (q9.run (q18.run (q37.run (q54.run (q72.run i)))))) (q11 (q18.run (q37.run (q54.run (q72.run i))))).K) (FinEmb (q11
                              (q18.run (q37.run (q54.run (q72.run i))))).K (q15 (q18.run (q37.run (q54.run (q72.run i))))) → Gal((q11 (q18.run (q37.run (q54.run (q72.run i))))).K/ℚ) → Matrix (q2 (q9.run (q18.run (q37.run (q54.run
                              (q72.run i)))))) (q2 (q9.run (q18.run (q37.run (q54.run (q72.run i)))))) (q11 (q18.run (q37.run (q54.run (q72.run i))))).K) (@instHMul (FinEmb (q11 (q18.run (q37.run (q54.run (q72.run i))))).K (q15 (q18.run
                              (q37.run (q54.run (q72.run i))))) → Gal((q11 (q18.run (q37.run (q54.run (q72.run i))))).K/ℚ) → Matrix (q2 (q9.run (q18.run (q37.run (q54.run (q72.run i)))))) (q2 (q9.run (q18.run (q37.run (q54.run
                              (q72.run i)))))) (q11 (q18.run (q37.run (q54.run (q72.run i))))).K) (@Pi.instMul (FinEmb (q11 (q18.run (q37.run (q54.run (q72.run i))))).K (q15 (q18.run (q37.run (q54.run (q72.run i)))))) (fun a => Gal((q11
                              (q18.run (q37.run (q54.run (q72.run i))))).K/ℚ) → Matrix (q2 (q9.run (q18.run (q37.run (q54.run (q72.run i)))))) (q2 (q9.run (q18.run (q37.run (q54.run (q72.run i)))))) (q11 (q18.run (q37.run (q54.run
                              (q72.run i))))).K) (fun (x108 : FinEmb (q11 (q18.run (q37.run (q54.run (q72.run i))))).K (q15 (q18.run (q37.run (q54.run (q72.run i)))))) => @Pi.instMul (Gal((q11 (q18.run (q37.run (q54.run
                              (q72.run i))))).K/ℚ)) (fun a => Matrix (q2 (q9.run (q18.run (q37.run (q54.run (q72.run i)))))) (q2 (q9.run (q18.run (q37.run (q54.run (q72.run i)))))) (q11 (q18.run (q37.run (q54.run (q72.run i))))).K) (fun
                              (x109 : Gal((q11 (q18.run (q37.run (q54.run (q72.run i))))).K/ℚ)) => @Matrix.instMulOfFintypeOfAddCommMonoid (q2 (q9.run (q18.run (q37.run (q54.run (q72.run i)))))) ((q11 (q18.run (q37.run (q54.run
                              (q72.run i))))).K) (Fintype.ofFinite (q2 (q9.run (q18.run (q37.run (q54.run (q72.run i))))))) _ _)))) (q55 (q72.run i)) (q73 i)) q89 q91 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ q94 _
                              (@Transfer.Prog.models_push _ _ _ q88 _ B _ _ q89 (@Rep.reidx _ q40 _ B q55 q56 q72)) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q88 _
                              (A * B) _ (fun (i : ShelfModel.Sample) => @HMul.hMul (FinEmb (q11 (q18.run (q37.run (q54.run (q72.run i))))).K (q15 (q18.run (q37.run (q54.run (q72.run i))))) → Gal((q11 (q18.run (q37.run (q54.run
                              (q72.run i))))).K/ℚ) → Matrix (q2 (q9.run (q18.run (q37.run (q54.run (q72.run i)))))) (q2 (q9.run (q18.run (q37.run (q54.run (q72.run i)))))) (q11 (q18.run (q37.run (q54.run (q72.run i))))).K) (FinEmb (q11
                              (q18.run (q37.run (q54.run (q72.run i))))).K (q15 (q18.run (q37.run (q54.run (q72.run i))))) → Gal((q11 (q18.run (q37.run (q54.run (q72.run i))))).K/ℚ) → Matrix (q2 (q9.run (q18.run (q37.run (q54.run
                              (q72.run i)))))) (q2 (q9.run (q18.run (q37.run (q54.run (q72.run i)))))) (q11 (q18.run (q37.run (q54.run (q72.run i))))).K) (FinEmb (q11 (q18.run (q37.run (q54.run (q72.run i))))).K (q15 (q18.run (q37.run
                              (q54.run (q72.run i))))) → Gal((q11 (q18.run (q37.run (q54.run (q72.run i))))).K/ℚ) → Matrix (q2 (q9.run (q18.run (q37.run (q54.run (q72.run i)))))) (q2 (q9.run (q18.run (q37.run (q54.run (q72.run i)))))) (q11
                              (q18.run (q37.run (q54.run (q72.run i))))).K) (@instHMul (FinEmb (q11 (q18.run (q37.run (q54.run (q72.run i))))).K (q15 (q18.run (q37.run (q54.run (q72.run i))))) → Gal((q11 (q18.run (q37.run (q54.run
                              (q72.run i))))).K/ℚ) → Matrix (q2 (q9.run (q18.run (q37.run (q54.run (q72.run i)))))) (q2 (q9.run (q18.run (q37.run (q54.run (q72.run i)))))) (q11 (q18.run (q37.run (q54.run (q72.run i))))).K) (@Pi.instMul
                              (FinEmb (q11 (q18.run (q37.run (q54.run (q72.run i))))).K (q15 (q18.run (q37.run (q54.run (q72.run i)))))) (fun a => Gal((q11 (q18.run (q37.run (q54.run (q72.run i))))).K/ℚ) → Matrix (q2 (q9.run (q18.run
                              (q37.run (q54.run (q72.run i)))))) (q2 (q9.run (q18.run (q37.run (q54.run (q72.run i)))))) (q11 (q18.run (q37.run (q54.run (q72.run i))))).K) (fun (x112 : FinEmb (q11 (q18.run (q37.run (q54.run
                              (q72.run i))))).K (q15 (q18.run (q37.run (q54.run (q72.run i)))))) => @Pi.instMul (Gal((q11 (q18.run (q37.run (q54.run (q72.run i))))).K/ℚ)) (fun a => Matrix (q2 (q9.run (q18.run (q37.run (q54.run
                              (q72.run i)))))) (q2 (q9.run (q18.run (q37.run (q54.run (q72.run i)))))) (q11 (q18.run (q37.run (q54.run (q72.run i))))).K) (fun (x113 : Gal((q11 (q18.run (q37.run (q54.run (q72.run i))))).K/ℚ)) =>
                              @Matrix.instMulOfFintypeOfAddCommMonoid (q2 (q9.run (q18.run (q37.run (q54.run (q72.run i)))))) ((q11 (q18.run (q37.run (q54.run (q72.run i))))).K) (Fintype.ofFinite (q2 (q9.run (q18.run (q37.run (q54.run
                              (q72.run i))))))) _ _)))) (q38 (q54.run (q72.run i))) (q55 (q72.run i))) q87 q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ =>
                              ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q88 _ C _ q73 q96 q74 :); have q98 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q76 _ q92)
                              (Transfer.Prog.rep_read _ _ _ _ _ q93 _ q97) :); have q102 : (∀ (q99 : ShelfModel.Sample), @Eq (FinEmb (q11 (q18.run (q37.run (q54.run (q72.run q99))))).K (q15 (q18.run (q37.run (q54.run
                                                                                 (q72.run q99))))) → Gal((q11 (q18.run (q37.run (q54.run (q72.run q99))))).K/ℚ) → Matrix (q2 (q9.run (q18.run (q37.run (q54.run (q72.run q99)))))) (q2 (q9.run
                                                                                 (q18.run (q37.run (q54.run (q72.run q99)))))) (q11 (q18.run (q37.run (q54.run (q72.run q99))))).K) (@HMul.hMul (FinEmb (q11 (q18.run (q37.run (q54.run
                                                                                 (q72.run q99))))).K (q15 (q18.run (q37.run (q54.run (q72.run q99))))) → Gal((q11 (q18.run (q37.run (q54.run (q72.run q99))))).K/ℚ) → Matrix (q2 (q9.run
                                                                                 (q18.run (q37.run (q54.run (q72.run q99)))))) (q2 (q9.run (q18.run (q37.run (q54.run (q72.run q99)))))) (q11 (q18.run (q37.run (q54.run (q72.run q99))))).K)
                                                                                 (FinEmb (q11 (q18.run (q37.run (q54.run (q72.run q99))))).K (q15 (q18.run (q37.run (q54.run (q72.run q99))))) → Gal((q11 (q18.run (q37.run (q54.run
                                                                                 (q72.run q99))))).K/ℚ) → Matrix (q2 (q9.run (q18.run (q37.run (q54.run (q72.run q99)))))) (q2 (q9.run (q18.run (q37.run (q54.run (q72.run q99)))))) (q11
                                                                                 (q18.run (q37.run (q54.run (q72.run q99))))).K) (FinEmb (q11 (q18.run (q37.run (q54.run (q72.run q99))))).K (q15 (q18.run (q37.run (q54.run
                                                                                 (q72.run q99))))) → Gal((q11 (q18.run (q37.run (q54.run (q72.run q99))))).K/ℚ) → Matrix (q2 (q9.run (q18.run (q37.run (q54.run (q72.run q99)))))) (q2 (q9.run
                                                                                 (q18.run (q37.run (q54.run (q72.run q99)))))) (q11 (q18.run (q37.run (q54.run (q72.run q99))))).K) (@instHMul (FinEmb (q11 (q18.run (q37.run (q54.run
                                                                                 (q72.run q99))))).K (q15 (q18.run (q37.run (q54.run (q72.run q99))))) → Gal((q11 (q18.run (q37.run (q54.run (q72.run q99))))).K/ℚ) → Matrix (q2 (q9.run
                                                                                 (q18.run (q37.run (q54.run (q72.run q99)))))) (q2 (q9.run (q18.run (q37.run (q54.run (q72.run q99)))))) (q11 (q18.run (q37.run (q54.run (q72.run q99))))).K)
                                                                                 (@Pi.instMul (FinEmb (q11 (q18.run (q37.run (q54.run (q72.run q99))))).K (q15 (q18.run (q37.run (q54.run (q72.run q99)))))) (fun a => Gal((q11 (q18.run
                                                                                 (q37.run (q54.run (q72.run q99))))).K/ℚ) → Matrix (q2 (q9.run (q18.run (q37.run (q54.run (q72.run q99)))))) (q2 (q9.run (q18.run (q37.run (q54.run
                                                                                 (q72.run q99)))))) (q11 (q18.run (q37.run (q54.run (q72.run q99))))).K) (fun (i : FinEmb (q11 (q18.run (q37.run (q54.run (q72.run q99))))).K (q15 (q18.run
                                                                                 (q37.run (q54.run (q72.run q99)))))) => @Pi.instMul (Gal((q11 (q18.run (q37.run (q54.run (q72.run q99))))).K/ℚ)) (fun a => Matrix (q2 (q9.run (q18.run (q37.run
                                                                                 (q54.run (q72.run q99)))))) (q2 (q9.run (q18.run (q37.run (q54.run (q72.run q99)))))) (q11 (q18.run (q37.run (q54.run (q72.run q99))))).K) (fun
                                                                                 (x116 : Gal((q11 (q18.run (q37.run (q54.run (q72.run q99))))).K/ℚ)) => @Matrix.instMulOfFintypeOfAddCommMonoid (q2 (q9.run (q18.run (q37.run (q54.run
                                                                                 (q72.run q99)))))) ((q11 (q18.run (q37.run (q54.run (q72.run q99))))).K) (Fintype.ofFinite (q2 (q9.run (q18.run (q37.run (q54.run (q72.run q99))))))) _ _))))
                                                                                 (q38 (q54.run (q72.run q99))) (@HMul.hMul (FinEmb (q11 (q18.run (q37.run (q54.run (q72.run q99))))).K (q15 (q18.run (q37.run (q54.run
                                                                                 (q72.run q99))))) → Gal((q11 (q18.run (q37.run (q54.run (q72.run q99))))).K/ℚ) → Matrix (q2 (q9.run (q18.run (q37.run (q54.run (q72.run q99)))))) (q2 (q9.run
                                                                                 (q18.run (q37.run (q54.run (q72.run q99)))))) (q11 (q18.run (q37.run (q54.run (q72.run q99))))).K) (FinEmb (q11 (q18.run (q37.run (q54.run (q72.run q99))))).K
                                                                                 (q15 (q18.run (q37.run (q54.run (q72.run q99))))) → Gal((q11 (q18.run (q37.run (q54.run (q72.run q99))))).K/ℚ) → Matrix (q2 (q9.run (q18.run (q37.run (q54.run
                                                                                 (q72.run q99)))))) (q2 (q9.run (q18.run (q37.run (q54.run (q72.run q99)))))) (q11 (q18.run (q37.run (q54.run (q72.run q99))))).K) (FinEmb (q11 (q18.run
                                                                                 (q37.run (q54.run (q72.run q99))))).K (q15 (q18.run (q37.run (q54.run (q72.run q99))))) → Gal((q11 (q18.run (q37.run (q54.run (q72.run q99))))).K/ℚ) → Matrix
                                                                                 (q2 (q9.run (q18.run (q37.run (q54.run (q72.run q99)))))) (q2 (q9.run (q18.run (q37.run (q54.run (q72.run q99)))))) (q11 (q18.run (q37.run (q54.run
                                                                                 (q72.run q99))))).K) (@instHMul (FinEmb (q11 (q18.run (q37.run (q54.run (q72.run q99))))).K (q15 (q18.run (q37.run (q54.run (q72.run q99))))) → Gal((q11
                                                                                 (q18.run (q37.run (q54.run (q72.run q99))))).K/ℚ) → Matrix (q2 (q9.run (q18.run (q37.run (q54.run (q72.run q99)))))) (q2 (q9.run (q18.run (q37.run (q54.run
                                                                                 (q72.run q99)))))) (q11 (q18.run (q37.run (q54.run (q72.run q99))))).K) (@Pi.instMul (FinEmb (q11 (q18.run (q37.run (q54.run (q72.run q99))))).K (q15 (q18.run
                                                                                 (q37.run (q54.run (q72.run q99)))))) (fun a => Gal((q11 (q18.run (q37.run (q54.run (q72.run q99))))).K/ℚ) → Matrix (q2 (q9.run (q18.run (q37.run (q54.run
                                                                                 (q72.run q99)))))) (q2 (q9.run (q18.run (q37.run (q54.run (q72.run q99)))))) (q11 (q18.run (q37.run (q54.run (q72.run q99))))).K) (fun (i : FinEmb (q11
                                                                                 (q18.run (q37.run (q54.run (q72.run q99))))).K (q15 (q18.run (q37.run (q54.run (q72.run q99)))))) => @Pi.instMul (Gal((q11 (q18.run (q37.run (q54.run
                                                                                 (q72.run q99))))).K/ℚ)) (fun a => Matrix (q2 (q9.run (q18.run (q37.run (q54.run (q72.run q99)))))) (q2 (q9.run (q18.run (q37.run (q54.run (q72.run q99))))))
                                                                                 (q11 (q18.run (q37.run (q54.run (q72.run q99))))).K) (fun (x116 : Gal((q11 (q18.run (q37.run (q54.run (q72.run q99))))).K/ℚ)) =>
                                                                                 @Matrix.instMulOfFintypeOfAddCommMonoid (q2 (q9.run (q18.run (q37.run (q54.run (q72.run q99)))))) ((q11 (q18.run (q37.run (q54.run (q72.run q99))))).K)
                                                                                 (Fintype.ofFinite (q2 (q9.run (q18.run (q37.run (q54.run (q72.run q99))))))) _ _)))) (q55 (q72.run q99)) (q73 q99))) (@HMul.hMul (FinEmb (q11 (q18.run (q37.run
                                                                                 (q54.run (q72.run q99))))).K (q15 (q18.run (q37.run (q54.run (q72.run q99))))) → Gal((q11 (q18.run (q37.run (q54.run (q72.run q99))))).K/ℚ) → Matrix (q2
                                                                                 (q9.run (q18.run (q37.run (q54.run (q72.run q99)))))) (q2 (q9.run (q18.run (q37.run (q54.run (q72.run q99)))))) (q11 (q18.run (q37.run (q54.run
                                                                                 (q72.run q99))))).K) (FinEmb (q11 (q18.run (q37.run (q54.run (q72.run q99))))).K (q15 (q18.run (q37.run (q54.run (q72.run q99))))) → Gal((q11 (q18.run (q37.run
                                                                                 (q54.run (q72.run q99))))).K/ℚ) → Matrix (q2 (q9.run (q18.run (q37.run (q54.run (q72.run q99)))))) (q2 (q9.run (q18.run (q37.run (q54.run (q72.run q99))))))
                                                                                 (q11 (q18.run (q37.run (q54.run (q72.run q99))))).K) (FinEmb (q11 (q18.run (q37.run (q54.run (q72.run q99))))).K (q15 (q18.run (q37.run (q54.run
                                                                                 (q72.run q99))))) → Gal((q11 (q18.run (q37.run (q54.run (q72.run q99))))).K/ℚ) → Matrix (q2 (q9.run (q18.run (q37.run (q54.run (q72.run q99)))))) (q2 (q9.run
                                                                                 (q18.run (q37.run (q54.run (q72.run q99)))))) (q11 (q18.run (q37.run (q54.run (q72.run q99))))).K) (@instHMul (FinEmb (q11 (q18.run (q37.run (q54.run
                                                                                 (q72.run q99))))).K (q15 (q18.run (q37.run (q54.run (q72.run q99))))) → Gal((q11 (q18.run (q37.run (q54.run (q72.run q99))))).K/ℚ) → Matrix (q2 (q9.run
                                                                                 (q18.run (q37.run (q54.run (q72.run q99)))))) (q2 (q9.run (q18.run (q37.run (q54.run (q72.run q99)))))) (q11 (q18.run (q37.run (q54.run (q72.run q99))))).K)
                                                                                 (@Pi.instMul (FinEmb (q11 (q18.run (q37.run (q54.run (q72.run q99))))).K (q15 (q18.run (q37.run (q54.run (q72.run q99)))))) (fun a => Gal((q11 (q18.run
                                                                                 (q37.run (q54.run (q72.run q99))))).K/ℚ) → Matrix (q2 (q9.run (q18.run (q37.run (q54.run (q72.run q99)))))) (q2 (q9.run (q18.run (q37.run (q54.run
                                                                                 (q72.run q99)))))) (q11 (q18.run (q37.run (q54.run (q72.run q99))))).K) (fun (i : FinEmb (q11 (q18.run (q37.run (q54.run (q72.run q99))))).K (q15 (q18.run
                                                                                 (q37.run (q54.run (q72.run q99)))))) => @Pi.instMul (Gal((q11 (q18.run (q37.run (q54.run (q72.run q99))))).K/ℚ)) (fun a => Matrix (q2 (q9.run (q18.run (q37.run
                                                                                 (q54.run (q72.run q99)))))) (q2 (q9.run (q18.run (q37.run (q54.run (q72.run q99)))))) (q11 (q18.run (q37.run (q54.run (q72.run q99))))).K) (fun
                                                                                 (x116 : Gal((q11 (q18.run (q37.run (q54.run (q72.run q99))))).K/ℚ)) => @Matrix.instMulOfFintypeOfAddCommMonoid (q2 (q9.run (q18.run (q37.run (q54.run
                                                                                 (q72.run q99)))))) ((q11 (q18.run (q37.run (q54.run (q72.run q99))))).K) (Fintype.ofFinite (q2 (q9.run (q18.run (q37.run (q54.run (q72.run q99))))))) _ _))))
                                                                                 (@HMul.hMul (FinEmb (q11 (q18.run (q37.run (q54.run (q72.run q99))))).K (q15 (q18.run (q37.run (q54.run (q72.run q99))))) → Gal((q11 (q18.run (q37.run (q54.run
                                                                                 (q72.run q99))))).K/ℚ) → Matrix (q2 (q9.run (q18.run (q37.run (q54.run (q72.run q99)))))) (q2 (q9.run (q18.run (q37.run (q54.run (q72.run q99)))))) (q11
                                                                                 (q18.run (q37.run (q54.run (q72.run q99))))).K) (FinEmb (q11 (q18.run (q37.run (q54.run (q72.run q99))))).K (q15 (q18.run (q37.run (q54.run
                                                                                 (q72.run q99))))) → Gal((q11 (q18.run (q37.run (q54.run (q72.run q99))))).K/ℚ) → Matrix (q2 (q9.run (q18.run (q37.run (q54.run (q72.run q99)))))) (q2 (q9.run
                                                                                 (q18.run (q37.run (q54.run (q72.run q99)))))) (q11 (q18.run (q37.run (q54.run (q72.run q99))))).K) (FinEmb (q11 (q18.run (q37.run (q54.run (q72.run q99))))).K
                                                                                 (q15 (q18.run (q37.run (q54.run (q72.run q99))))) → Gal((q11 (q18.run (q37.run (q54.run (q72.run q99))))).K/ℚ) → Matrix (q2 (q9.run (q18.run (q37.run (q54.run
                                                                                 (q72.run q99)))))) (q2 (q9.run (q18.run (q37.run (q54.run (q72.run q99)))))) (q11 (q18.run (q37.run (q54.run (q72.run q99))))).K) (@instHMul (FinEmb (q11
                                                                                 (q18.run (q37.run (q54.run (q72.run q99))))).K (q15 (q18.run (q37.run (q54.run (q72.run q99))))) → Gal((q11 (q18.run (q37.run (q54.run
                                                                                 (q72.run q99))))).K/ℚ) → Matrix (q2 (q9.run (q18.run (q37.run (q54.run (q72.run q99)))))) (q2 (q9.run (q18.run (q37.run (q54.run (q72.run q99)))))) (q11
                                                                                 (q18.run (q37.run (q54.run (q72.run q99))))).K) (@Pi.instMul (FinEmb (q11 (q18.run (q37.run (q54.run (q72.run q99))))).K (q15 (q18.run (q37.run (q54.run
                                                                                 (q72.run q99)))))) (fun a => Gal((q11 (q18.run (q37.run (q54.run (q72.run q99))))).K/ℚ) → Matrix (q2 (q9.run (q18.run (q37.run (q54.run (q72.run q99)))))) (q2
                                                                                 (q9.run (q18.run (q37.run (q54.run (q72.run q99)))))) (q11 (q18.run (q37.run (q54.run (q72.run q99))))).K) (fun (i : FinEmb (q11 (q18.run (q37.run (q54.run
                                                                                 (q72.run q99))))).K (q15 (q18.run (q37.run (q54.run (q72.run q99)))))) => @Pi.instMul (Gal((q11 (q18.run (q37.run (q54.run (q72.run q99))))).K/ℚ)) (fun a =>
                                                                                 Matrix (q2 (q9.run (q18.run (q37.run (q54.run (q72.run q99)))))) (q2 (q9.run (q18.run (q37.run (q54.run (q72.run q99)))))) (q11 (q18.run (q37.run (q54.run
                                                                                 (q72.run q99))))).K) (fun (x116 : Gal((q11 (q18.run (q37.run (q54.run (q72.run q99))))).K/ℚ)) => @Matrix.instMulOfFintypeOfAddCommMonoid (q2 (q9.run (q18.run
                                                                                 (q37.run (q54.run (q72.run q99)))))) ((q11 (q18.run (q37.run (q54.run (q72.run q99))))).K) (Fintype.ofFinite (q2 (q9.run (q18.run (q37.run (q54.run
                                                                                 (q72.run q99))))))) _ _)))) (q38 (q54.run (q72.run q99))) (q55 (q72.run q99))) (q73 q99))) := (fun (q99 : ShelfModel.Sample) => let q100 := (q18.run (q37.run
                              (q54.run (q72.run q99))) :); (@q0 _ (q10 q100) (q11 q100) (q15 q100) (q19 (q37.run (q54.run (q72.run q99)))) (q38 (q54.run (q72.run q99))) (q55 (q72.run q99)) (q73 q99) :) :); (Transfer.doneBase q72.stage _
                              (Transfer.finish _ _ q98 q102) :) :); (Transfer.discharge _ _ q40 _ _ q71 q104 :) :); (Transfer.discharge _ _ q40 _ _ q53 q105 :) :); (Transfer.discharge _ _ q40 _ _ q36 q106 :) :);
                              (Transfer.dischargeProof _ _ _ (id (Settings.finite q6)) _ q17 q107 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type Nat.Primes) q109 :) :); (Transfer.dischargeFixed _ _ _ _ _
                              (@Transfer.tr_std q9.stage (Type 1) StationField) q111 :) :); (Transfer.dischargeProof _ _ _ f _ q8 q113 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q114 :)
                            exact Transfer.doneClose _ _ q116); rename_i qc0; clear p qc0 h g A B C f; intro capture f capture p capture A B C)
    let := @Fintype.ofFinite _ f
    rw [mul_assoc]
  rwa [← z.powComm (-e), assoc, ← vertical_mul, ← powMat_add, add_neg_cancel,
    powMat_zero, vertical_one, one_mulL] at g

theorem Sub.twist {z : Plates plain} [FlightPage z] {s p m n} (h : Sub z s p m n) (e) :
    z.Sub s p (m.twist e) (n.twist e) :=
  z.twist_flies h e

theorem fliesB_add {s p m n A B}
    (h : z.FliesB s p m n A) (j : z.FliesB s p m n B) :
    z.FliesB s p m n (A+B) := by
  rw [FliesB, atPrime_add]
  exact z.flies_add h j

theorem fliesB_mul {s p m n o A B}
    (h : z.FliesB s p n o A) (j : z.FliesB s p m n B) :
    z.FliesB s p m o (A*B) := by
  rw [FliesB, atPrime_mul]
  exact z.flies_mul h j

theorem fliesB_neg {s p m n A} (h : z.FliesB s p m n A) :
    z.FliesB s p m n (-A) := by
  rw [FliesB, atPrime_neg]
  exact z.flies_neg h

theorem fliesV_add {s p m n A B}
    (h : z.FliesV s p m n A) (j : z.FliesV s p m n B) :
    z.FliesV s p m n (A+B) := by
  rw [FliesV, vertical_add]
  exact z.flies_add h j

theorem fliesV_mul {s p m n o A B}
    (h : z.FliesV s p n o A) (j : z.FliesV s p m n B) :
    z.FliesV s p m o (A*B) := by
  rw [FliesV, vertical_mul]
  exact z.flies_mul h j

theorem fliesV_neg {s p m n A} (h : z.FliesV s p m n A) :
    z.FliesV s p m n (-A) := by
  rw [FliesV, vertical_neg]
  exact z.flies_neg h

end Plates
end OAI.NumberTheory.RankCircuits.Square
