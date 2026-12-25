-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.Mass

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096
section

variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}

namespace Atlas
variable (A : Atlas k₀ p n b)

variable {A}
def Link {I} (X Y : A.Land I) := ∀ c, Linked (X c) (Y c)

end Atlas
end

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}
variable {I : NSA.Obj.{0}}
variable {X Y Z : z.Land p I}

def Link (X Y : z.Land p I) := Transfer.Prog.readProp ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p
  (delta% (delta% ρ.1).2) (delta% ρ.2))) × Type) × Atlas.Land ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (delta% ρ.2)) × Atlas.Land ((delta% (delta% (delta% ρ.1).1).2)
  (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) (delta% (delta% ρ.1).2)) (fun ρ => Atlas.Link (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) × Type) × Atlas.Land
  ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (delta% ρ.2)) (fun ρ => Atlas.Land ((delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2))
  (delta% (delta% ρ.1).2)) (parcel z p I) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p
  (delta% (delta% ρ.1).2) (delta% ρ.2))) × Type) (fun ρ => Atlas.Land ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (delta% ρ.2)) (parcel z p I) (Transfer.Prog.push
  ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ => Type) (GermKit.U.standard Type)
  (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2)) (atlases z)
  (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
  ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) (delta% z.toSettings.9)) (delta% z.toSettings.6))
  (maps z)) I) X) Y)

lemma vol_nonneg (X Y : z.Land p I) : 0 ≤ z.vol X Y := by
  unfold vol
  rw [← heval_zero (z.cloud p)]
  exact eval_monoNative (f := fun _ => 0) (g := z.density X Y) _
    (by (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2), ∃ (f' : Atlas.Chip (capture_3 p) → ℝ), ∀ (i : Atlas.Chip
           (capture_3 p)), OfNat.ofNat (nat_lit 0) = f' i from (by
                                                                         set_option backward.isDefEq.respectTransparency false in
                                                                         rename_i qi1
                                                                         let q10 := fixed ℝ
                                                                         let q24 := chip z p
                                                                         let q29 := Arr q24 q10
                                                                         have q72 := fun (q1 : ShelfModel.Stage) => have q70 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q11 := (Transfer.Prog.models_push _
                                                                           (fun ρ => StationField) (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q68 := (fun (q4 : ShelfModel.Sample → Nat.Primes)
                                                                           (q5 : Rep q1 p q4) => have q66 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                           (fixed ℕ) _ z.n _ q6 q11 q7 :); have q64 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                           ℝ) q10 _ z.bar _ q8 q12 q9 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q63 := (fun
                                                                           (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q6 (q15.run i)) (q8 (q15.run i))) (q17 : Rep q15.stage
                                                                           (maps z) q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run i))
                                                                           (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4
                                                                           (q15.run i)) q18 (Rep.reidx q5 q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run i)) q19 (Rep.reidx q7 q15) :);
                                                                           have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run i)) q20 (Rep.reidx q9 q15) :); have q22 := (Transfer.Prog.models_push _
                                                                           (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q16 q21 q17 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip
                                                                           (ρ.2 ρ.1.1.1.2)) _ _ q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q24 _ (fun i => Atlas.Chip (q16 i (q4
                                                                           (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i =>
                                                                           ℝ) q25 (@Transfer.tr_std q15.stage Type ℝ) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q57 := (fun (q28 : Obj.El q29)
                                                                           (q30 : Reidx q15.stage) (q31 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q30.run i) (q4 (q15.run (q30.run i)))) → ℝ) (q32 : Rep q30.stage q28 q31) =>
                                                                           have q33 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q30.run i)))
                                                                           (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx q3 q15) q30) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i =>
                                                                           q4 (q15.run (q30.run i))) q33 (Rep.reidx (Rep.reidx q5 q15) q30) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run
                                                                           (q30.run i))) q34 (Rep.reidx (Rep.reidx q7 q15) q30) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q30.run i))) q35
                                                                           (Rep.reidx (Rep.reidx q9 q15) q30) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _
                                                                           (fun i => q16 (q30.run i)) q36 (@Rep.reidx _ _ _ _ q16 q17 q30) :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q37 :);
                                                                           have q55 := (fun (q39 : Obj.El q24) (q40 : Reidx q30.stage) (q41 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q30.run (q40.run i)) (q4 (q15.run (q30.run
                                                                           (q40.run i)))))) (q42 : Rep q40.stage q39 q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run
                                                                           (q30.run (q40.run i)))) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q30) q40) :); have q44 := (Transfer.Prog.models_push _
                                                                           (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q30.run (q40.run i)))) q43 (Rep.reidx (Rep.reidx (Rep.reidx q5 q15) q30) q40) :);
                                                                           have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q30.run (q40.run i)))) q44 (Rep.reidx (Rep.reidx
                                                                           (Rep.reidx q7 q15) q30) q40) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q30.run (q40.run i)))) q45 (Rep.reidx
                                                                           (Rep.reidx (Rep.reidx q9 q15) q30) q40) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _
                                                                           (maps z) _ (fun i => q16 (q30.run (q40.run i))) q46 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q16 q17 q30) q40) :); have q48 := (Transfer.Prog.rep_readType _
                                                                           (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q24 _ (fun i => Atlas.Chip
                                                                           (q16 (q30.run (q40.run i)) (q4 (q15.run (q30.run (q40.run i)))))) (@Transfer.Prog.models_empty q40.stage) q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                           Type) (GermKit.U.standard Type) _ q10 _ (fun i => ℝ) q49 (@Transfer.tr_std q40.stage Type ℝ) :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                           ρ.1.2 → ρ.2) q29 _ q28 _ (fun i => q31 (q40.run i)) q50 (@Rep.reidx _ q29 _ q28 q31 q32 q40) :); have q52 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                           ρ.1.1.2) q24 _ q39 _ q41 q51 q42 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q24 q10 q28 q39) _ q52 :); (Transfer.tr_eq _ _ _
                                                                           (ieval q28 q39) _ _ (@Transfer.tr_std q40.stage ℝ 0) q53 :) :); (@Transfer.tr_all q30.stage q24 (fun i => Atlas.Chip (q16 (q30.run i) (q4 (q15.run (q30.run i)))))
                                                                           (fun i => 0 = ieval q28 i) (fun i i_1 => 0 = q31 i i_1) q38 q55 :) :); have q58 := (@Transfer.tr_ex q15.stage q29 (fun i => Atlas.Chip (q16 i (q4 (q15.run i))) → ℝ)
                                                                           (fun f' => ∀ (i : Obj.El q24), 0 = ieval f' i) (fun i f' => ∀ (i : Atlas.Chip (q16 i (q4 (q15.run i)))), 0 = f' i) q27 q57 :); have q61 := (fun
                                                                           (q59 : ShelfModel.Sample) => @q0 (q2 (q15.run q59)) (q4 (q15.run q59)) (q6 (q15.run q59)) (q8 (q15.run q59)) (q16 q59) :); have q62 := (Transfer.finish (Native fun
                                                                           (x : Obj.El q24) => OfNat.ofNat (nat_lit 0)) _ q58 q61 :); (Transfer.doneBase q15.stage _ q62 :) :); (Transfer.discharge _ _ (atlases z) _ _ q14 q63 :) :);
                                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q66 :) :);
                                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q68 :) :);
                                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q70 :)
                                                                         exact Transfer.doneClose _ _ q72); clear p vol_nonneg X Y; intro capture p capture capture capture); exact ⟨_,fun _ => rfl⟩) (by 
                                                                                                              (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ)
                                                                                                                 (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) {I : Type} (X Y : Atlas.Land (capture_3 p) I)
                                                                                                                 (capture_4 : Type), ∃ (f' : Atlas.Chip (capture_3 p) → ℝ), ∀ (i : Atlas.Chip
                                                                                                                 (capture_3 p)), Atlas.len X Y i / (Atlas.Chip.cell i).b / (Nat.cast (Module.finrank ℚ capture.K) * Nat.cast
                                                                                                                 (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1) = f' i from (by
                                                                                                                  set_option backward.isDefEq.respectTransparency false in
                                                                                                                  rename_i qi1
                                                                                                                  let q4 := fixed StationField
                                                                                                                  let q5 := z.k
                                                                                                                  let q12 := fixed ℝ
                                                                                                                  let q20 := atlases z
                                                                                                                  let q33 := parcel z p I
                                                                                                                  let q53 := chip z p
                                                                                                                  let q58 := Arr q53 q12
                                                                                                                  let q97 : (Hy ℝ) := hnatCast z.n
                                                                                                                  let q98 := hcard z.L
                                                                                                                  let q99 : (Hy ℝ) := hnatCast q98
                                                                                                                  let q100 := NF.dg q5 * q99
                                                                                                                  have q101 := @instMulHy._proof_1 ℝ Real.instMul (NF.dg q5) q99
                                                                                                                  have q147 := fun (q1 : ShelfModel.Stage) => have q145 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) =>
                                                                                                                    have q13 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                                                    have q143 := (fun (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q1 p q6) => have q141 := (fun (q8 : ShelfModel.Sample → ℕ)
                                                                                                                    (q9 : Rep q1 z.n q8) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q8 q13 q9 :);
                                                                                                                    have q139 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q1 z.bar q10) => have q15 := (Transfer.Prog.models_push _
                                                                                                                    (fun ρ => ℝ) q12 _ z.bar _ q10 q14 q11 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                                                    (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q15 :); have q138 := (fun (q17 : Reidx q1)
                                                                                                                    (q18 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q17.run i)) p (q8 (q17.run i)) (q10 (q17.run i)))
                                                                                                                    (q19 : Rep q17.stage (maps z) q18) => have q23 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i =>
                                                                                                                    q2 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q3 q17) :); have q24 := (Transfer.Prog.models_push _
                                                                                                                    (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run i)) q23 (Rep.reidx q7 q17) :);
                                                                                                                    have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run i)) q24 (Rep.reidx q9 q17) :);
                                                                                                                    have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run i)) q25 (Rep.reidx q11 q17) :);
                                                                                                                    have q27 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _
                                                                                                                    (maps z) _ q18 q26 q19 :); have q136 := (fun (q21 : ShelfModel.Sample → Type) (q22 : Rep q17.stage I q21) =>
                                                                                                                    have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q21 q27 q22 :);
                                                                                                                    have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q28 :); have q135 := (fun
                                                                                                                    (q30 : Reidx q17.stage) (q31 : (i : ShelfModel.Sample) → Atlas.Land (q18 (q30.run i) (q6 (q17.run (q30.run i)))) (q21
                                                                                                                    (q30.run i))) (q32 : Rep q30.stage X q31) => have q34 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _
                                                                                                                    (fun i => q2 (q17.run (q30.run i))) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx q3 q17) q30) :);
                                                                                                                    have q35 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q30.run i))) q34
                                                                                                                    (Rep.reidx (Rep.reidx q7 q17) q30) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8
                                                                                                                    (q17.run (q30.run i))) q35 (Rep.reidx (Rep.reidx q9 q17) q30) :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                                    ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q30.run i))) q36 (Rep.reidx (Rep.reidx q11 q17) q30) :);
                                                                                                                    have q38 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _
                                                                                                                    (fun i => q18 (q30.run i)) q37 (@Rep.reidx _ q20 _ _ q18 q19 q30) :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                                    Type) (GermKit.U.standard Type) _ I _ (fun i => q21 (q30.run i)) q38 (Rep.reidx q22 q30) :);
                                                                                                                    have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q39 :); have q134 := (fun
                                                                                                                    (q41 : Reidx q30.stage) (q42 : (i : ShelfModel.Sample) → Atlas.Land (q18 (q30.run (q41.run i)) (q6 (q17.run (q30.run
                                                                                                                    (q41.run i))))) (q21 (q30.run (q41.run i)))) (q43 : Rep q41.stage Y q42) => have q46 := (Transfer.Prog.models_push _
                                                                                                                    (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q30.run (q41.run i)))) (@Transfer.Prog.models_empty q41.stage)
                                                                                                                    (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q30) q41) :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                                    Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q30.run (q41.run i)))) q46 (Rep.reidx (Rep.reidx
                                                                                                                    (Rep.reidx q7 q17) q30) q41) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8
                                                                                                                    (q17.run (q30.run (q41.run i)))) q47 (Rep.reidx (Rep.reidx (Rep.reidx q9 q17) q30) q41) :); have q49 := (Rep.reidx
                                                                                                                    (Rep.reidx (Rep.reidx q11 q17) q30) q41 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i =>
                                                                                                                    q10 (q17.run (q30.run (q41.run i)))) q48 q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                                    (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q30.run (q41.run i))) q50
                                                                                                                    (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ q18 q19 q30) q41) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                                                    Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q51 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                                                    (GermKit.U.standard Type) _ q53 _ (fun i => Atlas.Chip (q18 (q30.run (q41.run i)) (q6 (q17.run (q30.run (q41.run i))))))
                                                                                                                    (@Transfer.Prog.models_empty q41.stage) q52 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                                                    (GermKit.U.standard Type) _ q12 _ (fun i => ℝ) q54 (@Transfer.tr_std q41.stage Type ℝ) :);
                                                                                                                    have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q55 :); have q132 := (fun
                                                                                                                    (q44 : ShelfModel.Sample → Type) (q45 : Rep q41.stage z.L q44) => have q125 := (fun (q57 : Obj.El q58)
                                                                                                                    (q59 : Reidx q41.stage) (q60 : (i : ShelfModel.Sample) → Atlas.Chip (q18 (q30.run (q41.run (q59.run i))) (q6 (q17.run
                                                                                                                    (q30.run (q41.run (q59.run i)))))) → ℝ) (q61 : Rep q59.stage q57 q60) => have q62 := (Rep.reidx (Rep.reidx (Rep.reidx
                                                                                                                    (Rep.reidx q9 q17) q30) q41) q59 :); have q63 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q17) q30) q41) q59 :);
                                                                                                                    have q64 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q30) q41) q59 :); have q65 := (Transfer.Prog.models_push _
                                                                                                                    (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q30.run (q41.run (q59.run i)))))
                                                                                                                    (@Transfer.Prog.models_empty q59.stage) q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _
                                                                                                                    (fun i => q6 (q17.run (q30.run (q41.run (q59.run i))))) q65 q63 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                                                                    (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q30.run (q41.run (q59.run i))))) q66 q62 :);
                                                                                                                    have q68 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q30.run (q41.run
                                                                                                                    (q59.run i))))) q67 (Rep.reidx q49 q59) :); have q69 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                                    (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q30.run (q41.run (q59.run i)))) q68
                                                                                                                    (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ q18 q19 q30) q41) q59) :);
                                                                                                                    have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q69 :); have q86 := (Rep.reidx
                                                                                                                    (Rep.reidx (Rep.reidx q22 q30) q41) q59 :);
                                                                                                                    have q123 : (∀ (q71 : Obj.El q53) (q72 : Reidx q59.stage) (q73 : (i : ShelfModel.Sample) → Atlas.Chip (k₀ := q2 (q17.run
                                                                                                                      (q30.run (q41.run (q59.run (q72.run i)))))) (p := q6 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) (q18 (q30.run
                                                                                                                      (q41.run (q59.run (q72.run i)))) (q6 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))))), Rep q72.stage (α := fun
                                                                                                                      (i : ShelfModel.Sample) => Atlas.Chip (k₀ := q2 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) (p := q6 (q17.run
                                                                                                                      (q30.run (q41.run (q59.run (q72.run i)))))) (q18 (q30.run (q41.run (q59.run (q72.run i)))) (q6 (q17.run (q30.run (q41.run
                                                                                                                      (q59.run (q72.run i)))))))) q71 q73 → Transfer.Tr q72.stage (density z X Y q71 = ieval q57 q71) fun
                                                                                                                      (i : ShelfModel.Sample) => HDiv.hDiv (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun
                                                                                                                      (ρ : Unit) => ℝ) () (Atlas.len (q31 (q41.run (q59.run (q72.run i)))) (q42 (q59.run (q72.run i)))
                                                                                                                      (q73 i) / (Atlas.Chip.cell (q73 i)).b)) (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2 (q17.run (q30.run (q41.run
                                                                                                                      (q59.run (q72.run i)))))).K)) (Nat.cast (Nat.card (q44 (q59.run (q72.run i))))) * Nat.cast (q8 (q17.run (q30.run (q41.run
                                                                                                                      (q59.run (q72.run i)))))) * Nat.cast (q8 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))))).1.2 (Sigma.mk (β := fun
                                                                                                                      (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (Atlas.len (q31 (q41.run (q59.run (q72.run i)))) (q42
                                                                                                                      (q59.run (q72.run i))) (q73 i) / (Atlas.Chip.cell (q73 i)).b)) (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2
                                                                                                                      (q17.run (q30.run (q41.run (q59.run (q72.run i)))))).K)) (Nat.cast (Nat.card (q44 (q59.run (q72.run i))))) * Nat.cast (q8
                                                                                                                      (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) * Nat.cast (q8 (q17.run (q30.run (q41.run (q59.run
                                                                                                                      (q72.run i)))))))).2 = (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun
                                                                                                                      (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type))) =>
                                                                                                                      ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun
                                                                                                                      (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type)).fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd
                                                                                                                      (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun
                                                                                                                      (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type))
                                                                                                                      (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Type) (Sigma.mk (β := fun (ρ : Unit) => Type) () (Atlas.Chip (k₀ := q2
                                                                                                                      (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) (p := q6 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) (q18
                                                                                                                      (q30.run (q41.run (q59.run (q72.run i)))) (q6 (q17.run (q30.run (q41.run (q59.run (q72.run i))))))))) ℝ) (q60
                                                                                                                      (q72.run i))) (q73 i) : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd
                                                                                                                      (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type))) × ρ.fst (β := fun
                                                                                                                      (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) =>
                                                                                                                      Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type)).fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun
                                                                                                                      (ρ : Unit) => Type)).1.2 (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun
                                                                                                                      (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type))) =>
                                                                                                                      ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun
                                                                                                                      (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type)).fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd
                                                                                                                      (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun
                                                                                                                      (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type))
                                                                                                                      (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Type) (Sigma.mk (β := fun (ρ : Unit) => Type) () (Atlas.Chip (k₀ := q2
                                                                                                                      (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) (p := q6 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) (q18
                                                                                                                      (q30.run (q41.run (q59.run (q72.run i)))) (q6 (q17.run (q30.run (q41.run (q59.run (q72.run i))))))))) ℝ) (q60
                                                                                                                      (q72.run i))) (q73 i)).2) := (fun (q71 : Obj.El q53) (q72 : Reidx q59.stage) (q73 : (i : ShelfModel.Sample) → Atlas.Chip
                                                                                                                    (q18 (q30.run (q41.run (q59.run (q72.run i)))) (q6 (q17.run (q30.run (q41.run (q59.run (q72.run i))))))))
                                                                                                                    (q74 : Rep q72.stage q71 q73) => have q75 := (@density._proof_1 qi1 z p I X Y q71 :); let q76 := (Transfer.Prog.read
                                                                                                                    ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                                                                                    (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ)
                                                                                                                    (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
                                                                                                                    ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                                                                                    (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q53
                                                                                                                    (Transfer.Prog.push ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                                                                                    (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q33 (Transfer.Prog.push
                                                                                                                    ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type)
                                                                                                                    (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q33 (Transfer.Prog.push
                                                                                                                    ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2))
                                                                                                                    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
                                                                                                                    ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ =>
                                                                                                                    (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 (Transfer.Prog.push
                                                                                                                    ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q12 (Transfer.Prog.push
                                                                                                                    ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                                                                                                    ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                                                                    StationField) q4 Transfer.Prog.empty q5) p) z.n) z.bar) (maps z)) I) X) Y) q71) q12 q75 :);
                                                                                                                    let q77 := (q76 / Cell.freq q71 :); have q78 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q77 (area z) :);
                                                                                                                    have q79 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q76 (Cell.freq q71) :);
                                                                                                                    have q80 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q30.run (q41.run (q59.run
                                                                                                                    (q72.run i)))))) (@Transfer.Prog.models_empty q72.stage) (@Rep.reidx _ q4 _ _ _ q64 q72) :);
                                                                                                                    have q81 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q30.run (q41.run
                                                                                                                    (q59.run (q72.run i)))))) q80 (Rep.reidx q63 q72) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                                                                    (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) q81 (Rep.reidx q62 q72) :);
                                                                                                                    have q83 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q30.run (q41.run (q59.run
                                                                                                                    (q72.run i)))))) q82 (@Rep.reidx _ q12 _ _ _ (Rep.reidx q49 q59) q72) :); have q84 := (Rep.reidx (@Rep.reidx _ q20 _ _ _
                                                                                                                    (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ q18 q19 q30) q41) q59) q72 :); have q85 := (Transfer.Prog.models_push _
                                                                                                                    (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q30.run (q41.run (q59.run
                                                                                                                    (q72.run i))))) q83 q84 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _
                                                                                                                    (fun i => q21 (q30.run (q41.run (q59.run (q72.run i))))) q85 (Rep.reidx q86 q72) :);
                                                                                                                    have q88 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q33 _ X _ (fun i => q31 (q41.run
                                                                                                                    (q59.run (q72.run i)))) q87 (@Rep.reidx _ q33 _ X _ (@Rep.reidx _ q33 _ X _ (@Rep.reidx _ q33 _ X q31 q32 q41) q59) q72) :);
                                                                                                                    have q89 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q33 _ Y _ (fun i => q42
                                                                                                                    (q59.run (q72.run i))) q88 (@Rep.reidx _ q33 _ Y _ (@Rep.reidx _ q33 _ Y q42 q43 q59) q72) :);
                                                                                                                    have q90 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q53 _ q71 _ q73 q89 q74 :);
                                                                                                                    have q91 := (@Transfer.Prog.models_empty q72.stage :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _ q75 _ q90 :);
                                                                                                                    have q93 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q76 _ (fun i => Atlas.len (q31 (q41.run (q59.run (q72.run i))))
                                                                                                                    (q42 (q59.run (q72.run i))) (q73 i)) q91 q92 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                                                    (@Cell.freq._proof_1 qi1 z p q71) _ (@Transfer.Prog.models_push _ _ _ q53 _ q71 _ q73 q85 q74) :);
                                                                                                                    have q95 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (Cell.freq q71) _ (fun i => (Atlas.Chip.cell
                                                                                                                    (q73 i)).b) q93 q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q77 _ (fun i => Atlas.len (q31 (q41.run
                                                                                                                    (q59.run (q72.run i)))) (q42 (q59.run (q72.run i))) (q73 i) / (Atlas.Chip.cell (q73 i)).b)
                                                                                                                    (@Transfer.Prog.models_empty q72.stage) (Transfer.Prog.rep_read _ _ _ _ _ q79 _ q95) :);
                                                                                                                    have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.dg._proof_1 q5) _ (@Transfer.Prog.models_push _
                                                                                                                    (PUnit.{1}) _ q4 _ q5 _ _ q91 (@Rep.reidx _ q4 _ _ _ q64 q72)) :); have q103 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                                    ℝ) q12 _ (NF.dg q5) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q30.run (q41.run (q59.run
                                                                                                                    (q72.run i)))))).K)) q91 q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                                                    (GermKit.U.standard Type) _ z.L _ (fun i => q44 (q59.run (q72.run i))) q91 (Rep.reidx (Rep.reidx q45 q59) q72) :);
                                                                                                                    have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 z.L) _ q104 :); have q106 := (Transfer.Prog.models_push _
                                                                                                                    (fun ρ => ℕ) (fixed ℕ) _ q98 _ (fun i => Nat.card (q44 (q59.run (q72.run i)))) q91 q105 :);
                                                                                                                    have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q98) _ q106 :);
                                                                                                                    have q108 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q99 _ (fun i => Nat.cast (Nat.card (q44 (q59.run
                                                                                                                    (q72.run i))))) q103 q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q100 _ (fun i => Nat.cast
                                                                                                                    (Module.finrank ℚ (q2 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))).K) * Nat.cast (Nat.card (q44 (q59.run
                                                                                                                    (q72.run i))))) q91 (Transfer.Prog.rep_read _ _ _ _ _ q101 _ q108) :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                                                    (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q91
                                                                                                                    (Rep.reidx q62 q72)) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q97 _ (fun i => Nat.cast (q8 (q17.run
                                                                                                                    (q30.run (q41.run (q59.run (q72.run i))))))) q109 q110 :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                                                    (@instMulHy._proof_1 ℝ Real.instMul q100 q97) _ q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _
                                                                                                                    (ent z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))).K) * Nat.cast
                                                                                                                    (Nat.card (q44 (q59.run (q72.run i)))) * Nat.cast (q8 (q17.run (q30.run (q41.run (q59.run (q72.run i))))))) q91 q112 :);
                                                                                                                    have q114 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q97 _ (fun i => Nat.cast (q8 (q17.run (q30.run (q41.run
                                                                                                                    (q59.run (q72.run i))))))) q113 q110 :); have q115 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul
                                                                                                                    (ent z) q97) _ q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (area z) _ (fun i => Nat.cast
                                                                                                                    (Module.finrank ℚ (q2 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))).K) * Nat.cast (Nat.card (q44 (q59.run
                                                                                                                    (q72.run i)))) * Nat.cast (q8 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) * Nat.cast (q8 (q17.run (q30.run (q41.run
                                                                                                                    (q59.run (q72.run i))))))) q96 q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                                                    (GermKit.U.standard Type) _ q53 _ (fun i => Atlas.Chip (q18 (q30.run (q41.run (q59.run (q72.run i)))) (q6 (q17.run (q30.run
                                                                                                                    (q41.run (q59.run (q72.run i)))))))) q91 (@Transfer.Prog.rep_readType _ _ _ _ _ q85) :);
                                                                                                                    have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q12 _ (fun i => ℝ) q117
                                                                                                                    (@Transfer.tr_std q72.stage Type ℝ) :); have q119 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q58 _ q57 _
                                                                                                                    (fun i => q60 (q72.run i)) q118 (Rep.reidx q61 q72) :); have q120 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                                    ρ.1.1.2) q53 _ q71 _ q73 q119 q74 :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                                                    (@ieval._proof_1 q53 q12 q57 q71) _ q120 :); (Transfer.tr_eq _ _ (density z X Y q71) (ieval q57 q71) _ _
                                                                                                                    (Transfer.Prog.rep_read _ _ _ _ _ q78 _ q116) q121 :) :); (@Transfer.tr_all q59.stage q53 (fun i => Atlas.Chip (q18 (q30.run
                                                                                                                    (q41.run (q59.run i))) (q6 (q17.run (q30.run (q41.run (q59.run i))))))) (fun i => density z X Y i = ieval q57 i)
                                                                                                                    (fun i i_1 => Atlas.len (q31 (q41.run (q59.run i))) (q42 (q59.run i)) i_1 / (Atlas.Chip.cell i_1).b / (Nat.cast
                                                                                                                    (Module.finrank ℚ (q2 (q17.run (q30.run (q41.run (q59.run i))))).K) * Nat.cast (Nat.card (q44 (q59.run i))) * Nat.cast (q8
                                                                                                                    (q17.run (q30.run (q41.run (q59.run i))))) * Nat.cast (q8 (q17.run (q30.run (q41.run
                                                                                                                    (q59.run i)))))) = q60 i i_1) q70 q123 :) :); have q126 := (@Transfer.tr_ex q41.stage q58 (fun i => Atlas.Chip (q18 (q30.run
                                                                                                                    (q41.run i)) (q6 (q17.run (q30.run (q41.run i))))) → ℝ) (fun f' => ∀ (i : Obj.El q53), density z X Y i = ieval f' i)
                                                                                                                    (fun i f' => ∀ (i_1 : Atlas.Chip (q18 (q30.run (q41.run i)) (q6 (q17.run (q30.run (q41.run i)))))), Atlas.len (q31
                                                                                                                    (q41.run i)) (q42 i) i_1 / (Atlas.Chip.cell i_1).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q30.run
                                                                                                                    (q41.run i)))).K) * Nat.cast (Nat.card (q44 i)) * Nat.cast (q8 (q17.run (q30.run (q41.run i)))) * Nat.cast (q8 (q17.run
                                                                                                                    (q30.run (q41.run i))))) = f' i_1) q56 q125 :);
                                                                                                                    have q130 : (∀ (q127 : ShelfModel.Sample), ∃ (f' : Atlas.Chip (q18 (q30.run (q41.run q127)) (q6 (q17.run (q30.run
                                                                                                                      (q41.run q127))))) → ℝ), ∀ (i : Atlas.Chip (q18 (q30.run (q41.run q127)) (q6 (q17.run (q30.run
                                                                                                                      (q41.run q127)))))), Atlas.len (q31 (q41.run q127)) (q42 q127) i / (Atlas.Chip.cell i).b / (Nat.cast (Module.finrank ℚ (q2
                                                                                                                      (q17.run (q30.run (q41.run q127)))).K) * Nat.cast (Nat.card (q44 q127)) * Nat.cast (q8 (q17.run (q30.run
                                                                                                                      (q41.run q127)))) * Nat.cast (q8 (q17.run (q30.run (q41.run q127))))) = f' i) := (fun (q127 : ShelfModel.Sample) =>
                                                                                                                    let q128 := (q17.run (q30.run (q41.run q127)) :); (@q0 (q2 q128) (q6 q128) (q8 q128) (q10 q128) (q18 (q30.run
                                                                                                                    (q41.run q127))) (q21 (q30.run (q41.run q127))) (q31 (q41.run q127)) (q42 q127) (q44 q127) :) :);
                                                                                                                    have q131 := (Transfer.finish (Native (density z X Y)) _ q126 q130 :); (Transfer.doneBase q41.stage _ q131 :) :);
                                                                                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41.stage (Type 1) Type) q132 :) :);
                                                                                                                    (Transfer.discharge _ _ q33 _ _ q40 q134 :) :); (Transfer.discharge _ _ q33 _ _ q29 q135 :) :);
                                                                                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17.stage (Type 1) Type) q136 :) :);
                                                                                                                    (Transfer.discharge _ _ q20 _ _ q16 q138 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q139 :) :);
                                                                                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q141 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                                                    (@Transfer.tr_std q1 Type Nat.Primes) q143 :) :);
                                                                                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q145 :)
                                                                                                                  exact Transfer.doneClose _ _ q147); clear p I vol_nonneg X Y; intro capture p capture capture capture I X Y capture); exact ⟨_,fun _ => rfl⟩)
    (z.density_nonneg X Y)

lemma vol_add (link : z.Link X Z) (h : X ≤ Y) (k : Y ≤ Z) :
    z.vol X Y + z.vol Y Z = z.vol X Z := by
  unfold vol
  rw [← eval_addNative _ (f := z.density X Y) (g := z.density Y Z)
    (by (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ)
           (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) {I : Type} {X Y : Atlas.Land (capture_3 p) I} (capture_4 : Type), ∃ (f' : Atlas.Chip (capture_3 p) → ℝ), ∀ (i : Atlas.Chip
           (capture_3 p)), Atlas.len X Y i / (Atlas.Chip.cell i).b / (Nat.cast (Module.finrank ℚ capture.K) * Nat.cast (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1) = f' i from (by
                                                                           set_option backward.isDefEq.respectTransparency false in
                                                                           rename_i qi1
                                                                           let q4 := fixed StationField
                                                                           let q5 := z.k
                                                                           let q12 := fixed ℝ
                                                                           let q20 := atlases z
                                                                           let q33 := parcel z p I
                                                                           let q53 := chip z p
                                                                           let q58 := Arr q53 q12
                                                                           let q97 : (Hy ℝ) := hnatCast z.n
                                                                           let q98 := hcard z.L
                                                                           let q99 : (Hy ℝ) := hnatCast q98
                                                                           let q100 := NF.dg q5 * q99
                                                                           have q101 := @instMulHy._proof_1 ℝ Real.instMul (NF.dg q5) q99
                                                                           have q147 := fun (q1 : ShelfModel.Stage) => have q145 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q13 := (Transfer.Prog.models_push _
                                                                             (fun ρ => StationField) q4 _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q143 := (fun (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q1 p q6) =>
                                                                             have q141 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 z.n q8) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q8 q13 q9 :);
                                                                             have q139 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q1 z.bar q10) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ q10 q14 q11 :);
                                                                             have q16 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q15 :); have q138 := (fun (q17 : Reidx q1)
                                                                             (q18 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q17.run i)) p (q8 (q17.run i)) (q10 (q17.run i))) (q19 : Rep q17.stage (maps z) q18) =>
                                                                             have q23 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run i)) (@Transfer.Prog.models_empty q17.stage)
                                                                             (Rep.reidx q3 q17) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run i)) q23 (Rep.reidx q7 q17) :);
                                                                             have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run i)) q24 (Rep.reidx q9 q17) :);
                                                                             have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run i)) q25 (Rep.reidx q11 q17) :); have q27 := (Transfer.Prog.models_push _
                                                                             (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ q18 q26 q19 :); have q136 := (fun (q21 : ShelfModel.Sample → Type)
                                                                             (q22 : Rep q17.stage I q21) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q21 q27 q22 :);
                                                                             have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q28 :); have q135 := (fun (q30 : Reidx q17.stage)
                                                                             (q31 : (i : ShelfModel.Sample) → Atlas.Land (q18 (q30.run i) (q6 (q17.run (q30.run i)))) (q21 (q30.run i))) (q32 : Rep q30.stage X q31) =>
                                                                             have q34 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q30.run i))) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx
                                                                             (Rep.reidx q3 q17) q30) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q30.run i))) q34 (Rep.reidx
                                                                             (Rep.reidx q7 q17) q30) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q30.run i))) q35 (Rep.reidx
                                                                             (Rep.reidx q9 q17) q30) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q30.run i))) q36 (Rep.reidx
                                                                             (Rep.reidx q11 q17) q30) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18
                                                                             (q30.run i)) q37 (@Rep.reidx _ q20 _ _ q18 q19 q30) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q21
                                                                             (q30.run i)) q38 (Rep.reidx q22 q30) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q39 :); have q134 := (fun
                                                                             (q41 : Reidx q30.stage) (q42 : (i : ShelfModel.Sample) → Atlas.Land (q18 (q30.run (q41.run i)) (q6 (q17.run (q30.run (q41.run i))))) (q21 (q30.run (q41.run i))))
                                                                             (q43 : Rep q41.stage Y q42) => have q46 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q30.run (q41.run i))))
                                                                             (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q30) q41) :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                             Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q30.run (q41.run i)))) q46 (Rep.reidx (Rep.reidx (Rep.reidx q7 q17) q30) q41) :);
                                                                             have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q30.run (q41.run i)))) q47 (Rep.reidx (Rep.reidx
                                                                             (Rep.reidx q9 q17) q30) q41) :); have q49 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q17) q30) q41 :); have q50 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                             ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q30.run (q41.run i)))) q48 q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                             (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q30.run (q41.run i))) q50 (@Rep.reidx _ q20 _ _ _
                                                                             (@Rep.reidx _ q20 _ _ q18 q19 q30) q41) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q51 :);
                                                                             have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q53 _ (fun i => Atlas.Chip (q18 (q30.run (q41.run i)) (q6 (q17.run (q30.run
                                                                             (q41.run i)))))) (@Transfer.Prog.models_empty q41.stage) q52 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q12 _
                                                                             (fun i => ℝ) q54 (@Transfer.tr_std q41.stage Type ℝ) :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q55 :); have q132 := (fun
                                                                             (q44 : ShelfModel.Sample → Type) (q45 : Rep q41.stage z.L q44) => have q125 := (fun (q57 : Obj.El q58) (q59 : Reidx q41.stage)
                                                                             (q60 : (i : ShelfModel.Sample) → Atlas.Chip (q18 (q30.run (q41.run (q59.run i))) (q6 (q17.run (q30.run (q41.run (q59.run i)))))) → ℝ)
                                                                             (q61 : Rep q59.stage q57 q60) => have q62 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q17) q30) q41) q59 :); have q63 := (Rep.reidx (Rep.reidx (Rep.reidx
                                                                             (Rep.reidx q7 q17) q30) q41) q59 :); have q64 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q30) q41) q59 :); have q65 := (Transfer.Prog.models_push _
                                                                             (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q30.run (q41.run (q59.run i))))) (@Transfer.Prog.models_empty q59.stage) q64 :);
                                                                             have q66 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q30.run (q41.run (q59.run i))))) q65 q63 :);
                                                                             have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q30.run (q41.run (q59.run i))))) q66 q62 :);
                                                                             have q68 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q30.run (q41.run (q59.run i))))) q67 (Rep.reidx q49 q59) :);
                                                                             have q69 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q30.run (q41.run
                                                                             (q59.run i)))) q68 (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ q18 q19 q30) q41) q59) :); have q70 := (Transfer.Prog.rep_readType _
                                                                             (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q69 :); have q86 := (Rep.reidx (Rep.reidx (Rep.reidx q22 q30) q41) q59 :);
                                                                             have q123 : (∀ (q71 : Obj.El q53) (q72 : Reidx q59.stage) (q73 : (i : ShelfModel.Sample) → Atlas.Chip (k₀ := q2 (q17.run (q30.run (q41.run (q59.run
                                                                               (q72.run i)))))) (p := q6 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) (q18 (q30.run (q41.run (q59.run (q72.run i)))) (q6 (q17.run (q30.run (q41.run
                                                                               (q59.run (q72.run i)))))))), Rep q72.stage (α := fun (i : ShelfModel.Sample) => Atlas.Chip (k₀ := q2 (q17.run (q30.run (q41.run (q59.run (q72.run i))))))
                                                                               (p := q6 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) (q18 (q30.run (q41.run (q59.run (q72.run i)))) (q6 (q17.run (q30.run (q41.run (q59.run
                                                                               (q72.run i)))))))) q71 q73 → Transfer.Tr q72.stage (density z X Y q71 = ieval q57 q71) fun (i : ShelfModel.Sample) => HDiv.hDiv (α := ℝ) (Sigma.mk (β := fun
                                                                               (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (Atlas.len (q31 (q41.run (q59.run (q72.run i)))) (q42 (q59.run (q72.run i)))
                                                                               (q73 i) / (Atlas.Chip.cell (q73 i)).b)) (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))).K)) (Nat.cast
                                                                               (Nat.card (q44 (q59.run (q72.run i))))) * Nat.cast (q8 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) * Nat.cast (q8 (q17.run (q30.run (q41.run (q59.run
                                                                               (q72.run i)))))))).1.2 (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (Atlas.len (q31 (q41.run (q59.run (q72.run i))))
                                                                               (q42 (q59.run (q72.run i))) (q73 i) / (Atlas.Chip.cell (q73 i)).b)) (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2 (q17.run (q30.run (q41.run (q59.run
                                                                               (q72.run i)))))).K)) (Nat.cast (Nat.card (q44 (q59.run (q72.run i))))) * Nat.cast (q8 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) * Nat.cast (q8
                                                                               (q17.run (q30.run (q41.run (q59.run (q72.run i)))))))).2 = (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun
                                                                               (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type))) => ρ.fst (β := fun
                                                                               (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun
                                                                               (ρ : (_ : Unit) × Type) => Type)).fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun
                                                                               (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun
                                                                               (ρ : (_ : Unit) × Type) => Type)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Type) (Sigma.mk (β := fun (ρ : Unit) => Type) () (Atlas.Chip (k₀ := q2 (q17.run
                                                                               (q30.run (q41.run (q59.run (q72.run i)))))) (p := q6 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) (q18 (q30.run (q41.run (q59.run (q72.run i)))) (q6
                                                                               (q17.run (q30.run (q41.run (q59.run (q72.run i))))))))) ℝ) (q60 (q72.run i))) (q73 i) : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun
                                                                               (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type))) × ρ.fst (β := fun
                                                                               (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun
                                                                               (ρ : (_ : Unit) × Type) => Type)).fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type)).1.2 (Sigma.mk (β := fun
                                                                               (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun
                                                                               (ρ : (_ : Unit) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun
                                                                               (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type)).fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type))
                                                                               (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun
                                                                               (ρ : (_ : Unit) × Type) => Type)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Type) (Sigma.mk (β := fun (ρ : Unit) => Type) () (Atlas.Chip (k₀ := q2 (q17.run
                                                                               (q30.run (q41.run (q59.run (q72.run i)))))) (p := q6 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) (q18 (q30.run (q41.run (q59.run (q72.run i)))) (q6
                                                                               (q17.run (q30.run (q41.run (q59.run (q72.run i))))))))) ℝ) (q60 (q72.run i))) (q73 i)).2) := (fun (q71 : Obj.El q53) (q72 : Reidx q59.stage)
                                                                             (q73 : (i : ShelfModel.Sample) → Atlas.Chip (q18 (q30.run (q41.run (q59.run (q72.run i)))) (q6 (q17.run (q30.run (q41.run (q59.run (q72.run i))))))))
                                                                             (q74 : Rep q72.stage q71 q73) => have q75 := (@density._proof_1 qi1 z p I X Y q71 :); let q76 := (Transfer.Prog.read
                                                                             ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                                             (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2)
                                                                             (Transfer.Prog.push ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                                             (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q53 (Transfer.Prog.push
                                                                             ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                                             (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q33 (Transfer.Prog.push
                                                                             ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
                                                                             (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q33 (Transfer.Prog.push
                                                                             ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type)
                                                                             (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ =>
                                                                             (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q12
                                                                             (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ =>
                                                                             Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) p) z.n) z.bar) (maps z)) I) X) Y) q71) q12 q75 :);
                                                                             let q77 := (q76 / Cell.freq q71 :); have q78 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q77 (area z) :);
                                                                             have q79 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q76 (Cell.freq q71) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _
                                                                             (fun i => q2 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) (@Transfer.Prog.models_empty q72.stage) (@Rep.reidx _ q4 _ _ _ q64 q72) :);
                                                                             have q81 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) q80
                                                                             (Rep.reidx q63 q72) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q30.run (q41.run (q59.run
                                                                             (q72.run i)))))) q81 (Rep.reidx q62 q72) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q30.run (q41.run (q59.run
                                                                             (q72.run i)))))) q82 (@Rep.reidx _ q12 _ _ _ (Rep.reidx q49 q59) q72) :); have q84 := (Rep.reidx (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ _
                                                                             (@Rep.reidx _ q20 _ _ q18 q19 q30) q41) q59) q72 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _
                                                                             (maps z) _ (fun i => q18 (q30.run (q41.run (q59.run (q72.run i))))) q83 q84 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                             (GermKit.U.standard Type) _ I _ (fun i => q21 (q30.run (q41.run (q59.run (q72.run i))))) q85 (Rep.reidx q86 q72) :); have q88 := (Transfer.Prog.models_push _
                                                                             (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q33 _ X _ (fun i => q31 (q41.run (q59.run (q72.run i)))) q87 (@Rep.reidx _ q33 _ X _ (@Rep.reidx _ q33 _ X _
                                                                             (@Rep.reidx _ q33 _ X q31 q32 q41) q59) q72) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q33 _ Y _ (fun i =>
                                                                             q42 (q59.run (q72.run i))) q88 (@Rep.reidx _ q33 _ Y _ (@Rep.reidx _ q33 _ Y q42 q43 q59) q72) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip
                                                                             (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q53 _ q71 _ q73 q89 q74 :); have q91 := (@Transfer.Prog.models_empty q72.stage :);
                                                                             have q92 := (Transfer.Prog.rep_read _ _ _ _ _ q75 _ q90 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q76 _ (fun i => Atlas.len (q31 (q41.run
                                                                             (q59.run (q72.run i)))) (q42 (q59.run (q72.run i))) (q73 i)) q91 q92 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (@Cell.freq._proof_1 qi1 z p q71) _
                                                                             (@Transfer.Prog.models_push _ _ _ q53 _ q71 _ q73 q85 q74) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (Cell.freq q71) _ (fun i =>
                                                                             (Atlas.Chip.cell (q73 i)).b) q93 q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q77 _ (fun i => Atlas.len (q31 (q41.run (q59.run
                                                                             (q72.run i)))) (q42 (q59.run (q72.run i))) (q73 i) / (Atlas.Chip.cell (q73 i)).b) (@Transfer.Prog.models_empty q72.stage)
                                                                             (Transfer.Prog.rep_read _ _ _ _ _ q79 _ q95) :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.dg._proof_1 q5) _ (@Transfer.Prog.models_push _
                                                                             (PUnit.{1}) _ q4 _ q5 _ _ q91 (@Rep.reidx _ q4 _ _ _ q64 q72)) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (NF.dg q5) _ (fun i => Nat.cast
                                                                             (Module.finrank ℚ (q2 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))).K)) q91 q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                             (GermKit.U.standard Type) _ z.L _ (fun i => q44 (q59.run (q72.run i))) q91 (Rep.reidx (Rep.reidx q45 q59) q72) :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                             (hcard._proof_1 z.L) _ q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q98 _ (fun i => Nat.card (q44 (q59.run
                                                                             (q72.run i)))) q91 q105 :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q98) _ q106 :);
                                                                             have q108 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q99 _ (fun i => Nat.cast (Nat.card (q44 (q59.run (q72.run i))))) q103 q107 :);
                                                                             have q109 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q100 _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q30.run (q41.run (q59.run
                                                                             (q72.run i)))))).K) * Nat.cast (Nat.card (q44 (q59.run (q72.run i))))) q91 (Transfer.Prog.rep_read _ _ _ _ _ q101 _ q108) :);
                                                                             have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q91
                                                                             (Rep.reidx q62 q72)) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q97 _ (fun i => Nat.cast (q8 (q17.run (q30.run (q41.run (q59.run
                                                                             (q72.run i))))))) q109 q110 :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q100 q97) _ q111 :);
                                                                             have q113 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (ent z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q30.run (q41.run (q59.run
                                                                             (q72.run i)))))).K) * Nat.cast (Nat.card (q44 (q59.run (q72.run i)))) * Nat.cast (q8 (q17.run (q30.run (q41.run (q59.run (q72.run i))))))) q91 q112 :);
                                                                             have q114 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q97 _ (fun i => Nat.cast (q8 (q17.run (q30.run (q41.run (q59.run (q72.run i))))))) q113 q110 :);
                                                                             have q115 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul (ent z) q97) _ q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                             ℝ) q12 _ (area z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))).K) * Nat.cast (Nat.card (q44 (q59.run
                                                                             (q72.run i)))) * Nat.cast (q8 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) * Nat.cast (q8 (q17.run (q30.run (q41.run (q59.run
                                                                             (q72.run i))))))) q96 q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q53 _ (fun i => Atlas.Chip (q18 (q30.run
                                                                             (q41.run (q59.run (q72.run i)))) (q6 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))))) q91 (@Transfer.Prog.rep_readType _ _ _ _ _ q85) :);
                                                                             have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q12 _ (fun i => ℝ) q117 (@Transfer.tr_std q72.stage Type ℝ) :);
                                                                             have q119 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q58 _ q57 _ (fun i => q60 (q72.run i)) q118 (Rep.reidx q61 q72) :);
                                                                             have q120 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q53 _ q71 _ q73 q119 q74 :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                             (@ieval._proof_1 q53 q12 q57 q71) _ q120 :); (Transfer.tr_eq _ _ (density z X Y q71) (ieval q57 q71) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q78 _ q116) q121 :) :);
                                                                             (@Transfer.tr_all q59.stage q53 (fun i => Atlas.Chip (q18 (q30.run (q41.run (q59.run i))) (q6 (q17.run (q30.run (q41.run (q59.run i))))))) (fun i =>
                                                                             density z X Y i = ieval q57 i) (fun i i_1 => Atlas.len (q31 (q41.run (q59.run i))) (q42 (q59.run i)) i_1 / (Atlas.Chip.cell i_1).b / (Nat.cast (Module.finrank ℚ
                                                                             (q2 (q17.run (q30.run (q41.run (q59.run i))))).K) * Nat.cast (Nat.card (q44 (q59.run i))) * Nat.cast (q8 (q17.run (q30.run (q41.run (q59.run i))))) * Nat.cast (q8
                                                                             (q17.run (q30.run (q41.run (q59.run i)))))) = q60 i i_1) q70 q123 :) :); have q126 := (@Transfer.tr_ex q41.stage q58 (fun i => Atlas.Chip (q18 (q30.run
                                                                             (q41.run i)) (q6 (q17.run (q30.run (q41.run i))))) → ℝ) (fun f' => ∀ (i : Obj.El q53), density z X Y i = ieval f' i) (fun i f' => ∀ (i_1 : Atlas.Chip (q18 (q30.run
                                                                             (q41.run i)) (q6 (q17.run (q30.run (q41.run i)))))), Atlas.len (q31 (q41.run i)) (q42 i) i_1 / (Atlas.Chip.cell i_1).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run
                                                                             (q30.run (q41.run i)))).K) * Nat.cast (Nat.card (q44 i)) * Nat.cast (q8 (q17.run (q30.run (q41.run i)))) * Nat.cast (q8 (q17.run (q30.run
                                                                             (q41.run i))))) = f' i_1) q56 q125 :); have q130 : (∀ (q127 : ShelfModel.Sample), ∃ (f' : Atlas.Chip (q18 (q30.run (q41.run q127)) (q6 (q17.run (q30.run
                                                                                                                      (q41.run q127))))) → ℝ), ∀ (i : Atlas.Chip (q18 (q30.run (q41.run q127)) (q6 (q17.run (q30.run
                                                                                                                      (q41.run q127)))))), Atlas.len (q31 (q41.run q127)) (q42 q127) i / (Atlas.Chip.cell i).b / (Nat.cast (Module.finrank ℚ (q2
                                                                                                                      (q17.run (q30.run (q41.run q127)))).K) * Nat.cast (Nat.card (q44 q127)) * Nat.cast (q8 (q17.run (q30.run
                                                                                                                      (q41.run q127)))) * Nat.cast (q8 (q17.run (q30.run (q41.run q127))))) = f' i) := (fun (q127 : ShelfModel.Sample) =>
                                                                             let q128 := (q17.run (q30.run (q41.run q127)) :); (@q0 (q2 q128) (q6 q128) (q8 q128) (q10 q128) (q18 (q30.run (q41.run q127))) (q21 (q30.run (q41.run q127))) (q31
                                                                             (q41.run q127)) (q42 q127) (q44 q127) :) :); have q131 := (Transfer.finish (Native (density z X Y)) _ q126 q130 :); (Transfer.doneBase q41.stage _ q131 :) :);
                                                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41.stage (Type 1) Type) q132 :) :); (Transfer.discharge _ _ q33 _ _ q40 q134 :) :);
                                                                             (Transfer.discharge _ _ q33 _ _ q29 q135 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17.stage (Type 1) Type) q136 :) :);
                                                                             (Transfer.discharge _ _ q20 _ _ q16 q138 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q139 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                             (@Transfer.tr_std q1 Type ℕ) q141 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q143 :) :);
                                                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q145 :)
                                                                           exact Transfer.doneClose _ _ q147); clear p I X Y Z vol_add link h k; intro capture p capture capture capture I X Y capture); exact ⟨_,fun _ => rfl⟩) (by 
                                                                                                                (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ)
                                                                                                                   (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) {I : Type} {Y Z : Atlas.Land (capture_3 p) I} (capture_4 : Type), ∃ (f' : Atlas.Chip
                                                                                                                   (capture_3 p) → ℝ), ∀ (i : Atlas.Chip (capture_3 p)), Atlas.len Y Z i / (Atlas.Chip.cell i).b / (Nat.cast
                                                                                                                   (Module.finrank ℚ capture.K) * Nat.cast (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1) = f' i from (by
                                                                                                                    set_option backward.isDefEq.respectTransparency false in
                                                                                                                    rename_i qi1
                                                                                                                    let q4 := fixed StationField
                                                                                                                    let q5 := z.k
                                                                                                                    let q12 := fixed ℝ
                                                                                                                    let q20 := atlases z
                                                                                                                    let q33 := parcel z p I
                                                                                                                    let q53 := chip z p
                                                                                                                    let q58 := Arr q53 q12
                                                                                                                    let q97 : (Hy ℝ) := hnatCast z.n
                                                                                                                    let q98 := hcard z.L
                                                                                                                    let q99 : (Hy ℝ) := hnatCast q98
                                                                                                                    let q100 := NF.dg q5 * q99
                                                                                                                    have q101 := @instMulHy._proof_1 ℝ Real.instMul (NF.dg q5) q99
                                                                                                                    have q147 := fun (q1 : ShelfModel.Stage) => have q145 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) =>
                                                                                                                      have q13 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                                                      have q143 := (fun (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q1 p q6) => have q141 := (fun
                                                                                                                      (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 z.n q8) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                                                                      (fixed ℕ) _ z.n _ q8 q13 q9 :); have q139 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q1 z.bar q10) =>
                                                                                                                      have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ q10 q14 q11 :);
                                                                                                                      have q16 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q15 :);
                                                                                                                      have q138 := (fun (q17 : Reidx q1) (q18 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q17.run i)) p (q8
                                                                                                                      (q17.run i)) (q10 (q17.run i))) (q19 : Rep q17.stage (maps z) q18) => have q23 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                                      StationField) q4 _ z.k _ (fun i => q2 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q3 q17) :);
                                                                                                                      have q24 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run i)) q23
                                                                                                                      (Rep.reidx q7 q17) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8
                                                                                                                      (q17.run i)) q24 (Rep.reidx q9 q17) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10
                                                                                                                      (q17.run i)) q25 (Rep.reidx q11 q17) :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                                      (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ q18 q26 q19 :); have q136 := (fun
                                                                                                                      (q21 : ShelfModel.Sample → Type) (q22 : Rep q17.stage I q21) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                                                      (GermKit.U.standard Type) _ I _ q21 q27 q22 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land
                                                                                                                      (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q28 :); have q135 := (fun (q30 : Reidx q17.stage) (q31 : (i : ShelfModel.Sample) → Atlas.Land
                                                                                                                      (q18 (q30.run i) (q6 (q17.run (q30.run i)))) (q21 (q30.run i))) (q32 : Rep q30.stage Y q31) =>
                                                                                                                      have q34 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q30.run i)))
                                                                                                                      (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx q3 q17) q30) :); have q35 := (Transfer.Prog.models_push _
                                                                                                                      (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q30.run i))) q34 (Rep.reidx (Rep.reidx q7 q17) q30) :);
                                                                                                                      have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q30.run i))) q35 (Rep.reidx
                                                                                                                      (Rep.reidx q9 q17) q30) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run
                                                                                                                      (q30.run i))) q36 (Rep.reidx (Rep.reidx q11 q17) q30) :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                                      (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q30.run i)) q37
                                                                                                                      (@Rep.reidx _ q20 _ _ q18 q19 q30) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                                                      (GermKit.U.standard Type) _ I _ (fun i => q21 (q30.run i)) q38 (Rep.reidx q22 q30) :);
                                                                                                                      have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q39 :); have q134 := (fun
                                                                                                                      (q41 : Reidx q30.stage) (q42 : (i : ShelfModel.Sample) → Atlas.Land (q18 (q30.run (q41.run i)) (q6 (q17.run (q30.run
                                                                                                                      (q41.run i))))) (q21 (q30.run (q41.run i)))) (q43 : Rep q41.stage Z q42) => have q46 := (Transfer.Prog.models_push _
                                                                                                                      (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q30.run (q41.run i)))) (@Transfer.Prog.models_empty q41.stage)
                                                                                                                      (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q30) q41) :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                                      Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q30.run (q41.run i)))) q46 (Rep.reidx (Rep.reidx
                                                                                                                      (Rep.reidx q7 q17) q30) q41) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8
                                                                                                                      (q17.run (q30.run (q41.run i)))) q47 (Rep.reidx (Rep.reidx (Rep.reidx q9 q17) q30) q41) :); have q49 := (Rep.reidx
                                                                                                                      (Rep.reidx (Rep.reidx q11 q17) q30) q41 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i =>
                                                                                                                      q10 (q17.run (q30.run (q41.run i)))) q48 q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                                      (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q30.run (q41.run i))) q50
                                                                                                                      (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ q18 q19 q30) q41) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                                                      Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q51 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                                                      (GermKit.U.standard Type) _ q53 _ (fun i => Atlas.Chip (q18 (q30.run (q41.run i)) (q6 (q17.run (q30.run (q41.run i))))))
                                                                                                                      (@Transfer.Prog.models_empty q41.stage) q52 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                                                      (GermKit.U.standard Type) _ q12 _ (fun i => ℝ) q54 (@Transfer.tr_std q41.stage Type ℝ) :);
                                                                                                                      have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q55 :); have q132 := (fun
                                                                                                                      (q44 : ShelfModel.Sample → Type) (q45 : Rep q41.stage z.L q44) => have q125 := (fun (q57 : Obj.El q58)
                                                                                                                      (q59 : Reidx q41.stage) (q60 : (i : ShelfModel.Sample) → Atlas.Chip (q18 (q30.run (q41.run (q59.run i))) (q6 (q17.run
                                                                                                                      (q30.run (q41.run (q59.run i)))))) → ℝ) (q61 : Rep q59.stage q57 q60) => have q62 := (Rep.reidx (Rep.reidx (Rep.reidx
                                                                                                                      (Rep.reidx q9 q17) q30) q41) q59 :); have q63 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q17) q30) q41) q59 :);
                                                                                                                      have q64 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q30) q41) q59 :); have q65 := (Transfer.Prog.models_push _
                                                                                                                      (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q30.run (q41.run (q59.run i)))))
                                                                                                                      (@Transfer.Prog.models_empty q59.stage) q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                                      Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q30.run (q41.run (q59.run i))))) q65 q63 :);
                                                                                                                      have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q30.run (q41.run
                                                                                                                      (q59.run i))))) q66 q62 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run
                                                                                                                      (q30.run (q41.run (q59.run i))))) q67 (Rep.reidx q49 q59) :); have q69 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                                      (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q30.run (q41.run (q59.run i)))) q68
                                                                                                                      (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ q18 q19 q30) q41) q59) :);
                                                                                                                      have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q69 :); have q86 := (Rep.reidx
                                                                                                                      (Rep.reidx (Rep.reidx q22 q30) q41) q59 :);
                                                                                                                      have q123 : (∀ (q71 : Obj.El q53) (q72 : Reidx q59.stage) (q73 : (i : ShelfModel.Sample) → Atlas.Chip (k₀ := q2 (q17.run
                                                                                                                        (q30.run (q41.run (q59.run (q72.run i)))))) (p := q6 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) (q18 (q30.run
                                                                                                                        (q41.run (q59.run (q72.run i)))) (q6 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))))), Rep q72.stage (α := fun
                                                                                                                        (i : ShelfModel.Sample) => Atlas.Chip (k₀ := q2 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) (p := q6 (q17.run
                                                                                                                        (q30.run (q41.run (q59.run (q72.run i)))))) (q18 (q30.run (q41.run (q59.run (q72.run i)))) (q6 (q17.run (q30.run
                                                                                                                        (q41.run (q59.run (q72.run i)))))))) q71 q73 → Transfer.Tr q72.stage (density z Y Z q71 = ieval q57 q71) fun
                                                                                                                        (i : ShelfModel.Sample) => HDiv.hDiv (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun
                                                                                                                        (ρ : Unit) => ℝ) () (Atlas.len (q31 (q41.run (q59.run (q72.run i)))) (q42 (q59.run (q72.run i)))
                                                                                                                        (q73 i) / (Atlas.Chip.cell (q73 i)).b)) (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2 (q17.run (q30.run (q41.run
                                                                                                                        (q59.run (q72.run i)))))).K)) (Nat.cast (Nat.card (q44 (q59.run (q72.run i))))) * Nat.cast (q8 (q17.run (q30.run
                                                                                                                        (q41.run (q59.run (q72.run i)))))) * Nat.cast (q8 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))))).1.2 (Sigma.mk
                                                                                                                        (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (Atlas.len (q31 (q41.run (q59.run
                                                                                                                        (q72.run i)))) (q42 (q59.run (q72.run i))) (q73 i) / (Atlas.Chip.cell (q73 i)).b)) (HMul.hMul (α := ℝ) (Nat.cast
                                                                                                                        (Module.finrank ℚ (q2 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))).K)) (Nat.cast (Nat.card (q44 (q59.run
                                                                                                                        (q72.run i))))) * Nat.cast (q8 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) * Nat.cast (q8 (q17.run (q30.run
                                                                                                                        (q41.run (q59.run (q72.run i)))))))).2 = (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst
                                                                                                                        (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun
                                                                                                                        (ρ : (_ : Unit) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun
                                                                                                                        (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) =>
                                                                                                                        Type)).fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun
                                                                                                                        (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) =>
                                                                                                                        Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Type) (Sigma.mk
                                                                                                                        (β := fun (ρ : Unit) => Type) () (Atlas.Chip (k₀ := q2 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) (p := q6
                                                                                                                        (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) (q18 (q30.run (q41.run (q59.run (q72.run i)))) (q6 (q17.run
                                                                                                                        (q30.run (q41.run (q59.run (q72.run i))))))))) ℝ) (q60 (q72.run i)))
                                                                                                                        (q73 i) : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun
                                                                                                                        (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type))) × ρ.fst (β := fun
                                                                                                                        (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) =>
                                                                                                                        Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type)).fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun
                                                                                                                        (ρ : Unit) => Type)).1.2 (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun
                                                                                                                        (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) =>
                                                                                                                        Type))) => ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd
                                                                                                                        (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type)).fst (β := fun
                                                                                                                        (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun
                                                                                                                        (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) =>
                                                                                                                        Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Type) (Sigma.mk
                                                                                                                        (β := fun (ρ : Unit) => Type) () (Atlas.Chip (k₀ := q2 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) (p := q6
                                                                                                                        (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) (q18 (q30.run (q41.run (q59.run (q72.run i)))) (q6 (q17.run
                                                                                                                        (q30.run (q41.run (q59.run (q72.run i))))))))) ℝ) (q60 (q72.run i))) (q73 i)).2) := (fun (q71 : Obj.El q53)
                                                                                                                      (q72 : Reidx q59.stage) (q73 : (i : ShelfModel.Sample) → Atlas.Chip (q18 (q30.run (q41.run (q59.run (q72.run i)))) (q6
                                                                                                                      (q17.run (q30.run (q41.run (q59.run (q72.run i)))))))) (q74 : Rep q72.stage q71 q73) =>
                                                                                                                      have q75 := (@density._proof_1 qi1 z p I Y Z q71 :); let q76 := (Transfer.Prog.read
                                                                                                                      ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                                                                                      (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ =>
                                                                                                                      ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
                                                                                                                      ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                                                                                      (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q53
                                                                                                                      (Transfer.Prog.push ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                                                                                      (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q33 (Transfer.Prog.push
                                                                                                                      ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type)
                                                                                                                      (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q33 (Transfer.Prog.push
                                                                                                                      ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2))
                                                                                                                      (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
                                                                                                                      ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ =>
                                                                                                                      (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 (Transfer.Prog.push
                                                                                                                      ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q12 (Transfer.Prog.push
                                                                                                                      ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                                                                                                      ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                                                                      StationField) q4 Transfer.Prog.empty q5) p) z.n) z.bar) (maps z)) I) Y) Z) q71) q12 q75 :);
                                                                                                                      let q77 := (q76 / Cell.freq q71 :); have q78 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q77 (area z) :);
                                                                                                                      have q79 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q76 (Cell.freq q71) :);
                                                                                                                      have q80 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q30.run (q41.run
                                                                                                                      (q59.run (q72.run i)))))) (@Transfer.Prog.models_empty q72.stage) (@Rep.reidx _ q4 _ _ _ q64 q72) :);
                                                                                                                      have q81 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q30.run (q41.run
                                                                                                                      (q59.run (q72.run i)))))) q80 (Rep.reidx q63 q72) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                                                                      (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) q81 (Rep.reidx q62 q72) :);
                                                                                                                      have q83 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q30.run (q41.run (q59.run
                                                                                                                      (q72.run i)))))) q82 (@Rep.reidx _ q12 _ _ _ (Rep.reidx q49 q59) q72) :); have q84 := (Rep.reidx (@Rep.reidx _ q20 _ _ _
                                                                                                                      (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ q18 q19 q30) q41) q59) q72 :); have q85 := (Transfer.Prog.models_push _
                                                                                                                      (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q30.run (q41.run (q59.run
                                                                                                                      (q72.run i))))) q83 q84 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _
                                                                                                                      (fun i => q21 (q30.run (q41.run (q59.run (q72.run i))))) q85 (Rep.reidx q86 q72) :);
                                                                                                                      have q88 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q33 _ Y _ (fun i => q31 (q41.run
                                                                                                                      (q59.run (q72.run i)))) q87 (@Rep.reidx _ q33 _ Y _ (@Rep.reidx _ q33 _ Y _
                                                                                                                      (@Rep.reidx _ q33 _ Y q31 q32 q41) q59) q72) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land
                                                                                                                      (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q33 _ Z _ (fun i => q42 (q59.run (q72.run i))) q88 (@Rep.reidx _ q33 _ Z _
                                                                                                                      (@Rep.reidx _ q33 _ Z q42 q43 q59) q72) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip
                                                                                                                      (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q53 _ q71 _ q73 q89 q74 :); have q91 := (@Transfer.Prog.models_empty q72.stage :);
                                                                                                                      have q92 := (Transfer.Prog.rep_read _ _ _ _ _ q75 _ q90 :); have q93 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                                      ℝ) q12 _ q76 _ (fun i => Atlas.len (q31 (q41.run (q59.run (q72.run i)))) (q42 (q59.run (q72.run i))) (q73 i)) q91 q92 :);
                                                                                                                      have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (@Cell.freq._proof_1 qi1 z p q71) _
                                                                                                                      (@Transfer.Prog.models_push _ _ _ q53 _ q71 _ q73 q85 q74) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _
                                                                                                                      (Cell.freq q71) _ (fun i => (Atlas.Chip.cell (q73 i)).b) q93 q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                                      ℝ) q12 _ q77 _ (fun i => Atlas.len (q31 (q41.run (q59.run (q72.run i)))) (q42 (q59.run (q72.run i)))
                                                                                                                      (q73 i) / (Atlas.Chip.cell (q73 i)).b) (@Transfer.Prog.models_empty q72.stage)
                                                                                                                      (Transfer.Prog.rep_read _ _ _ _ _ q79 _ q95) :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.dg._proof_1 q5) _
                                                                                                                      (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ q91 (@Rep.reidx _ q4 _ _ _ q64 q72)) :);
                                                                                                                      have q103 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (NF.dg q5) _ (fun i => Nat.cast (Module.finrank ℚ (q2
                                                                                                                      (q17.run (q30.run (q41.run (q59.run (q72.run i)))))).K)) q91 q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                                      Type) (GermKit.U.standard Type) _ z.L _ (fun i => q44 (q59.run (q72.run i))) q91 (Rep.reidx (Rep.reidx q45 q59) q72) :);
                                                                                                                      have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 z.L) _ q104 :); have q106 := (Transfer.Prog.models_push _
                                                                                                                      (fun ρ => ℕ) (fixed ℕ) _ q98 _ (fun i => Nat.card (q44 (q59.run (q72.run i)))) q91 q105 :);
                                                                                                                      have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q98) _ q106 :);
                                                                                                                      have q108 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q99 _ (fun i => Nat.cast (Nat.card (q44 (q59.run
                                                                                                                      (q72.run i))))) q103 q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q100 _ (fun i => Nat.cast
                                                                                                                      (Module.finrank ℚ (q2 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))).K) * Nat.cast (Nat.card (q44 (q59.run
                                                                                                                      (q72.run i))))) q91 (Transfer.Prog.rep_read _ _ _ _ _ q101 _ q108) :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                                                      (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q91
                                                                                                                      (Rep.reidx q62 q72)) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q97 _ (fun i => Nat.cast (q8
                                                                                                                      (q17.run (q30.run (q41.run (q59.run (q72.run i))))))) q109 q110 :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                                                      (@instMulHy._proof_1 ℝ Real.instMul q100 q97) _ q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _
                                                                                                                      (ent z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))).K) * Nat.cast
                                                                                                                      (Nat.card (q44 (q59.run (q72.run i)))) * Nat.cast (q8 (q17.run (q30.run (q41.run (q59.run (q72.run i))))))) q91 q112 :);
                                                                                                                      have q114 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q97 _ (fun i => Nat.cast (q8 (q17.run (q30.run (q41.run
                                                                                                                      (q59.run (q72.run i))))))) q113 q110 :); have q115 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                                                      (@instMulHy._proof_1 ℝ Real.instMul (ent z) q97) _ q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _
                                                                                                                      (area z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))).K) * Nat.cast
                                                                                                                      (Nat.card (q44 (q59.run (q72.run i)))) * Nat.cast (q8 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) * Nat.cast (q8
                                                                                                                      (q17.run (q30.run (q41.run (q59.run (q72.run i))))))) q96 q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                                      Type) (GermKit.U.standard Type) _ q53 _ (fun i => Atlas.Chip (q18 (q30.run (q41.run (q59.run (q72.run i)))) (q6 (q17.run
                                                                                                                      (q30.run (q41.run (q59.run (q72.run i)))))))) q91 (@Transfer.Prog.rep_readType _ _ _ _ _ q85) :);
                                                                                                                      have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q12 _ (fun i => ℝ) q117
                                                                                                                      (@Transfer.tr_std q72.stage Type ℝ) :); have q119 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q58 _ q57 _
                                                                                                                      (fun i => q60 (q72.run i)) q118 (Rep.reidx q61 q72) :); have q120 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                                      ρ.1.1.2) q53 _ q71 _ q73 q119 q74 :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                                                      (@ieval._proof_1 q53 q12 q57 q71) _ q120 :); (Transfer.tr_eq _ _ (density z Y Z q71) (ieval q57 q71) _ _
                                                                                                                      (Transfer.Prog.rep_read _ _ _ _ _ q78 _ q116) q121 :) :); (@Transfer.tr_all q59.stage q53 (fun i => Atlas.Chip (q18
                                                                                                                      (q30.run (q41.run (q59.run i))) (q6 (q17.run (q30.run (q41.run (q59.run i))))))) (fun i => density z Y Z i = ieval q57 i)
                                                                                                                      (fun i i_1 => Atlas.len (q31 (q41.run (q59.run i))) (q42 (q59.run i)) i_1 / (Atlas.Chip.cell i_1).b / (Nat.cast
                                                                                                                      (Module.finrank ℚ (q2 (q17.run (q30.run (q41.run (q59.run i))))).K) * Nat.cast (Nat.card (q44 (q59.run i))) * Nat.cast (q8
                                                                                                                      (q17.run (q30.run (q41.run (q59.run i))))) * Nat.cast (q8 (q17.run (q30.run (q41.run
                                                                                                                      (q59.run i)))))) = q60 i i_1) q70 q123 :) :); have q126 := (@Transfer.tr_ex q41.stage q58 (fun i => Atlas.Chip (q18
                                                                                                                      (q30.run (q41.run i)) (q6 (q17.run (q30.run (q41.run i))))) → ℝ) (fun f' =>
                                                                                                                      ∀ (i : Obj.El q53), density z Y Z i = ieval f' i) (fun i f' => ∀ (i_1 : Atlas.Chip (q18 (q30.run (q41.run i)) (q6 (q17.run
                                                                                                                      (q30.run (q41.run i)))))), Atlas.len (q31 (q41.run i)) (q42 i) i_1 / (Atlas.Chip.cell i_1).b / (Nat.cast (Module.finrank ℚ
                                                                                                                      (q2 (q17.run (q30.run (q41.run i)))).K) * Nat.cast (Nat.card (q44 i)) * Nat.cast (q8 (q17.run (q30.run
                                                                                                                      (q41.run i)))) * Nat.cast (q8 (q17.run (q30.run (q41.run i))))) = f' i_1) q56 q125 :);
                                                                                                                      have q130 : (∀ (q127 : ShelfModel.Sample), ∃ (f' : Atlas.Chip (q18 (q30.run (q41.run q127)) (q6 (q17.run (q30.run
                                                                                                                        (q41.run q127))))) → ℝ), ∀ (i : Atlas.Chip (q18 (q30.run (q41.run q127)) (q6 (q17.run (q30.run
                                                                                                                        (q41.run q127)))))), Atlas.len (q31 (q41.run q127)) (q42 q127) i / (Atlas.Chip.cell i).b / (Nat.cast (Module.finrank ℚ
                                                                                                                        (q2 (q17.run (q30.run (q41.run q127)))).K) * Nat.cast (Nat.card (q44 q127)) * Nat.cast (q8 (q17.run (q30.run
                                                                                                                        (q41.run q127)))) * Nat.cast (q8 (q17.run (q30.run (q41.run q127))))) = f' i) := (fun (q127 : ShelfModel.Sample) =>
                                                                                                                      let q128 := (q17.run (q30.run (q41.run q127)) :); (@q0 (q2 q128) (q6 q128) (q8 q128) (q10 q128) (q18 (q30.run
                                                                                                                      (q41.run q127))) (q21 (q30.run (q41.run q127))) (q31 (q41.run q127)) (q42 q127) (q44 q127) :) :);
                                                                                                                      have q131 := (Transfer.finish (Native (density z Y Z)) _ q126 q130 :); (Transfer.doneBase q41.stage _ q131 :) :);
                                                                                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41.stage (Type 1) Type) q132 :) :);
                                                                                                                      (Transfer.discharge _ _ q33 _ _ q40 q134 :) :); (Transfer.discharge _ _ q33 _ _ q29 q135 :) :);
                                                                                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17.stage (Type 1) Type) q136 :) :);
                                                                                                                      (Transfer.discharge _ _ q20 _ _ q16 q138 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                                                      (@Transfer.tr_std q1 Type ℝ) q139 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q141 :) :);
                                                                                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q143 :) :);
                                                                                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q145 :)
                                                                                                                    exact Transfer.doneClose _ _ q147); clear p I X Y Z vol_add link h k; intro capture p capture capture capture I Y Z capture); exact ⟨_,fun _ => rfl⟩)]
  congr 1
  funext c
  unfold density
  rw [← add_div, ← add_div]
  congr 2
  (suffices q0 : ∀ (capture : StationField), ∀ {x13 : Nat.Primes}, ∀ (x14 : ℕ), ∀ (x15 : ℝ), ∀ (x16 : (p : Nat.Primes) → Atlas capture p x14 x15), ∀ {x17 : Type}, ∀ {x18 : Atlas.Land (x16 x13) x17}, ∀ {x19 : Atlas.Land (x16 x13) x17}, (Atlas.Link x18 x19) → ∀ {x21 : Atlas.Land (x16 x13) x17}, (Atlas.landLe x18 x21) → (Atlas.landLe x21 x19) → ∀ (x24 : Atlas.Chip
     (x16 x13)), @Eq ℝ (@HAdd.hAdd ℝ ℝ ℝ (@instHAdd ℝ Real.instField.toDivisionRing.toAdd) (Atlas.len x18 x21 x24) (Atlas.len x21 x19 x24)) (Atlas.len x18 x19 x24) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fixed StationField
      let q11 := fixed ℝ
      let q19 := atlases z
      let q20 := maps z
      let q23 := GermKit.U.standard Type
      let q34 := parcel z p I
      let q103 := Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q23 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q11
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q20) I
      have q104 := @density._proof_1 qi1 z p I X Y c
      let q105 := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (chip z p) (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 q103 X) Y) c) q11 q104
      have q106 := @density._proof_1 qi1 z p I Y Z c
      let q107 := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (chip z p) (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 q103 Y) Z) c) q11 q106
      have q108 := @instAddHy._proof_1 ℝ Real.instField.toDivisionRing.toAdd q105 q107
      have q155 := fun (q1 : ShelfModel.Stage) => have q153 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q151 := (fun (q5 : ShelfModel.Sample → Nat.Primes) (q6 : Rep q1 p q5) => have q149 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 z.n q7) => have q13 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q7 q12 q8 :); have q147 := (fun (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q1 z.bar q9) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ q9 q13 q10 :);
        have q15 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q14 :); have q146 := (fun (q16 : Reidx q1) (q17 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q16.run i)) p (q7
        (q16.run i)) (q9 (q16.run i))) (q18 : Rep q16.stage q20 q17) => have q24 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16) :);
        have q25 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run i)) q24 (Rep.reidx q6 q16) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run i)) q25
        (Rep.reidx q8 q16) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run i)) q26 (Rep.reidx q10 q16) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ q17 q27 q18 :); have q144 := (fun (q21 : ShelfModel.Sample → Type) (q22 : Rep q16.stage I q21) => have q29 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q23 _ I _ q21 q28 q22 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q29 :); have q143 := (fun (q31 : Reidx q16.stage) (q32 : (i : ShelfModel.Sample) → Atlas.Land (q17
        (q31.run i) (q5 (q16.run (q31.run i)))) (q21 (q31.run i))) (q33 : Rep q31.stage X q32) => have q35 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run (q31.run i)))
        (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q3 q16) q31) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q31.run i))) q35 (Rep.reidx
        (Rep.reidx q6 q16) q31) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q31.run i))) q36 (Rep.reidx (Rep.reidx q8 q16) q31) :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q31.run i))) q37 (Rep.reidx (Rep.reidx q10 q16) q31) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q17
        (q31.run i)) q38 (@Rep.reidx _ q19 _ q20 q17 q18 q31) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q23 _ I _ (fun i => q21 (q31.run i)) q39 (Rep.reidx q22 q31) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q40 :); have q142 := (fun (q42 : Reidx q31.stage) (q43 : (i : ShelfModel.Sample) → Atlas.Land (q17 (q31.run (q42.run i)) (q5 (q16.run (q31.run (q42.run i))))) (q21 (q31.run (q42.run i))))
        (q44 : Rep q42.stage Z q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run (q31.run (q42.run i)))) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q16) q31) q42) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q31.run (q42.run i)))) q45 (Rep.reidx (Rep.reidx (Rep.reidx q6 q16) q31) q42) :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q31.run (q42.run i)))) q46 (Rep.reidx (Rep.reidx (Rep.reidx q8 q16) q31) q42) :); have q48 := (Rep.reidx (Rep.reidx
        (Rep.reidx q10 q16) q31) q42 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q31.run (q42.run i)))) q47 q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q17 (q31.run (q42.run i))) q49 (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 q17 q18 q31) q42) :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q23 _ I _ (fun i => q21 (q31.run (q42.run i))) q50 (Rep.reidx (Rep.reidx q22 q31) q42) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 _ X _ (fun i => q32 (q42.run i)) q51
        (@Rep.reidx _ q34 _ X q32 q33 q42) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 _ Z _ q43 q52 q44 :); have q54 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Atlas.Link ρ.1.2 ρ.2) _ _ q53 :); have q141 := (fun (q55 : Reidx q42.stage) (q56 : ∀ (i : ShelfModel.Sample), Atlas.Link (q32 (q42.run (q55.run i))) (q43 (q55.run i))) => have q57 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q8 q16) q31) q42) q55 :); have q58 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q16) q31) q42) q55 :); have q59 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q16) q31) q42) q55 :);
        have q60 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run (q31.run (q42.run (q55.run i))))) (@Transfer.Prog.models_empty q55.stage) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q31.run (q42.run (q55.run i))))) q60 q58 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q31.run (q42.run
        (q55.run i))))) q61 q57 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q31.run (q42.run (q55.run i))))) q62 (Rep.reidx q48 q55) :); have q64 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q17 (q31.run (q42.run (q55.run i)))) q63 (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 q17 q18 q31) q42) q55) :);
        have q65 := (Rep.reidx (Rep.reidx (Rep.reidx q22 q31) q42) q55 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q23 _ I _ (fun i => q21 (q31.run (q42.run (q55.run i)))) q64 q65 :);
        have q67 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q66 :); have q140 := (fun (q68 : Reidx q55.stage) (q69 : (i : ShelfModel.Sample) → Atlas.Land (q17 (q31.run (q42.run (q55.run (q68.run i))))
        (q5 (q16.run (q31.run (q42.run (q55.run (q68.run i))))))) (q21 (q31.run (q42.run (q55.run (q68.run i)))))) (q70 : Rep q68.stage Y q69) => have q71 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2
        (q16.run (q31.run (q42.run (q55.run (q68.run i)))))) (@Transfer.Prog.models_empty q68.stage) (@Rep.reidx _ q4 _ _ _ q59 q68) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run
        (q31.run (q42.run (q55.run (q68.run i)))))) q71 (Rep.reidx q58 q68) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q31.run (q42.run (q55.run (q68.run i)))))) q72
        (Rep.reidx q57 q68) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q31.run (q42.run (q55.run (q68.run i)))))) q73 (@Rep.reidx _ q11 _ _ _ (Rep.reidx q48 q55) q68) :);
        have q75 := (Rep.reidx (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 q17 q18 q31) q42) q55) q68 :); have q76 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q17 (q31.run (q42.run (q55.run (q68.run i))))) q74 q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q23 _ I _ (fun i => q21 (q31.run (q42.run
        (q55.run (q68.run i))))) q76 (Rep.reidx q65 q68) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 _ X _ (fun i => q32 (q42.run (q55.run (q68.run i)))) q77 (@Rep.reidx _ q34 _ X _
        (@Rep.reidx _ q34 _ X _ (@Rep.reidx _ q34 _ X q32 q33 q42) q55) q68) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 _ Y _ q69 q78 q70 :); have q80 := (Transfer.Prog.tr_readProp _
        (fun ρ => Atlas.landLe ρ.1.2 ρ.2) _ _ q79 :); have q139 := (fun (q81 : Reidx q68.stage) (q82 : ∀ (i : ShelfModel.Sample), Atlas.landLe (q32 (q42.run (q55.run (q68.run (q81.run i))))) (q69 (q81.run i))) =>
        have q83 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run (q31.run (q42.run (q55.run (q68.run (q81.run i))))))) (@Transfer.Prog.models_empty q81.stage) (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q59 q68) q81) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q31.run (q42.run (q55.run (q68.run (q81.run i))))))) q83 (Rep.reidx
        (Rep.reidx q58 q68) q81) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q31.run (q42.run (q55.run (q68.run (q81.run i))))))) q84 (@Rep.reidx _ _ _ _ _ (Rep.reidx q57 q68) q81) :);
        have q86 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q31.run (q42.run (q55.run (q68.run (q81.run i))))))) q85 (@Rep.reidx _ q11 _ _ _ (@Rep.reidx _ q11 _ _ _ (Rep.reidx q48 q55) q68) q81) :);
        have q87 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q17 (q31.run (q42.run (q55.run (q68.run (q81.run i)))))) q86 (@Rep.reidx _ q19 _ q20 _ q75 q81) :);
        have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q23 _ I _ (fun i => q21 (q31.run (q42.run (q55.run (q68.run (q81.run i)))))) q87 (@Rep.reidx _ q23 _ I _ (Rep.reidx q65 q68) q81) :); have q89 := (Transfer.Prog.models_push _
        (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 _ Y _ (fun i => q69 (q81.run i)) q88 (@Rep.reidx _ q34 _ Y q69 q70 q81) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 _ Z _
        (fun i => q43 (q55.run (q68.run (q81.run i)))) q89 (@Rep.reidx _ q34 _ Z _ (@Rep.reidx _ q34 _ Z _ (@Rep.reidx _ q34 _ Z q43 q44 q55) q68) q81) :); have q91 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Atlas.landLe ρ.1.2 ρ.2) _ _ q90 :); have q117 := (Rep.reidx (@Rep.reidx _ q34 _ X _ (@Rep.reidx _ q34 _ X _ (@Rep.reidx _ q34 _ X q32 q33 q42) q55) q68) q81 :); have q138 := (fun (q92 : Reidx q81.stage)
        (q93 : ∀ (i : ShelfModel.Sample), Atlas.landLe (q69 (q81.run (q92.run i))) (q43 (q55.run (q68.run (q81.run (q92.run i)))))) => have q94 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run
        (q31.run (q42.run (q55.run (q68.run (q81.run (q92.run i)))))))) (@Transfer.Prog.models_empty q92.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q59 q68) q81) q92) :);
        have q95 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q31.run (q42.run (q55.run (q68.run (q81.run (q92.run i)))))))) q94 (@Rep.reidx _ _ _ p _ (Rep.reidx
        (Rep.reidx q58 q68) q81) q92) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q31.run (q42.run (q55.run (q68.run (q81.run (q92.run i)))))))) q95 (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ (Rep.reidx q57 q68) q81) q92) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q31.run (q42.run (q55.run (q68.run (q81.run (q92.run i)))))))) q96
        (@Rep.reidx _ q11 _ _ _ (@Rep.reidx _ q11 _ _ _ (@Rep.reidx _ q11 _ _ _ (Rep.reidx q48 q55) q68) q81) q92) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i =>
        q17 (q31.run (q42.run (q55.run (q68.run (q81.run (q92.run i))))))) q97 (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 _ q75 q81) q92) :); have q99 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q98 :);
        have q125 := (Rep.reidx (@Rep.reidx _ q34 _ Z _ (@Rep.reidx _ q34 _ Z _ (@Rep.reidx _ q34 _ Z q43 q44 q55) q68) q81) q92 :); have q137 := (fun (q100 : Reidx q92.stage) (q101 : (i : ShelfModel.Sample) → Atlas.Chip (q17 (q31.run
        (q42.run (q55.run (q68.run (q81.run (q92.run (q100.run i))))))) (q5 (q16.run (q31.run (q42.run (q55.run (q68.run (q81.run (q92.run (q100.run i))))))))))) (q102 : Rep q100.stage c q101) => have q109 := (Rep.reidx
        (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q59 q68) q81) q92) q100 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run (q31.run (q42.run (q55.run (q68.run
        (q81.run (q92.run (q100.run i))))))))) (@Transfer.Prog.models_empty q100.stage) q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q31.run (q42.run (q55.run (q68.run
        (q81.run (q92.run (q100.run i))))))))) q110 (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx q58 q68) q81) q92) q100) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7
        (q16.run (q31.run (q42.run (q55.run (q68.run (q81.run (q92.run (q100.run i))))))))) q111 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q57 q68) q81) q92) q100) :); have q113 := (Rep.reidx
        (@Rep.reidx _ q11 _ _ _ (@Rep.reidx _ q11 _ _ _ (@Rep.reidx _ q11 _ _ _ (Rep.reidx q48 q55) q68) q81) q92) q100 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q31.run (q42.run
        (q55.run (q68.run (q81.run (q92.run (q100.run i))))))))) q112 q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q17 (q31.run (q42.run (q55.run (q68.run
        (q81.run (q92.run (q100.run i)))))))) q114 (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 _ q75 q81) q92) q100) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q23 _ I _ (fun i => q21
        (q31.run (q42.run (q55.run (q68.run (q81.run (q92.run (q100.run i)))))))) q115 (@Rep.reidx _ q23 _ I _ (@Rep.reidx _ q23 _ I _ (@Rep.reidx _ q23 _ I _ (Rep.reidx q65 q68) q81) q92) q100) :); have q118 := (Transfer.Prog.models_push _
        (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 _ X _ (fun i => q32 (q42.run (q55.run (q68.run (q81.run (q92.run (q100.run i))))))) q116 (Rep.reidx (Rep.reidx q117 q92) q100) :); have q119 := (Transfer.Prog.models_push _ (fun ρ =>
        Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 _ Y _ (fun i => q69 (q81.run (q92.run (q100.run i)))) q118 (@Rep.reidx _ q34 _ Y _ (@Rep.reidx _ q34 _ Y _ (@Rep.reidx _ q34 _ Y q69 q70 q81) q92) q100) :);
        have q120 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (chip z p) _ c _ q101 q119 q102 :); have q121 := (@Transfer.Prog.models_empty q100.stage :);
        have q122 := (Transfer.Prog.rep_read _ _ _ _ _ q104 _ q120 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q105 _ (fun i => Atlas.len (q32 (q42.run (q55.run (q68.run (q81.run (q92.run (q100.run i))))))) (q69
        (q81.run (q92.run (q100.run i)))) (q101 i)) q121 q122 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 _ Y _ (fun i => q69 (q81.run (q92.run (q100.run i)))) q116 (@Rep.reidx _ q34 _ Y _
        (@Rep.reidx _ q34 _ Y _ (@Rep.reidx _ q34 _ Y q69 q70 q81) q92) q100) :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 _ Z _ (fun i => q43 (q55.run (q68.run (q81.run (q92.run
        (q100.run i)))))) q124 (Rep.reidx q125 q100) :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (chip z p) _ c _ q101 q126 q102 :);
        have q128 := (Transfer.Prog.rep_read _ _ _ _ _ q106 _ q127 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q107 _ (fun i => Atlas.len (q69 (q81.run (q92.run (q100.run i)))) (q43 (q55.run (q68.run (q81.run (q92.run
        (q100.run i)))))) (q101 i)) q123 q128 :); have q130 := (Transfer.Prog.rep_read _ _ _ _ _ (@density._proof_1 qi1 z p I X Z c) _ (@Transfer.Prog.models_push _ _ _ _ _ c _ q101 (@Transfer.Prog.models_push _ _ _ q34 _ Z _ _ q118
        (Rep.reidx q125 q100)) q102) :); have q131 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q108 _ q129) q130 :); have q135 := (fun (q132 : ShelfModel.Sample) => have q133 := (q56 (q68.run (q81.run (q92.run
        (q100.run q132)))) :); (q0 _ _ _ _ q133 (q82 (q92.run (q100.run q132))) (q93 (q100.run q132)) (q101 q132) :) :); (Transfer.doneBase q100.stage _ (Transfer.finish _ _ q131 q135) :) :); (Transfer.discharge _ _
        (chip z p) _ _ q99 q137 :) :); (Transfer.dischargeProof _ _ _ k _ q91 q138 :) :); (Transfer.dischargeProof _ _ _ h _ q80 q139 :) :); (Transfer.discharge _ _ q34 _ _ q67 q140 :) :);
        (Transfer.dischargeProof _ _ _ link _ q54 q141 :) :); (Transfer.discharge _ _ q34 _ _ q41 q142 :) :); (Transfer.discharge _ _ q34 _ _ q30 q143 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16.stage
        (Type 1) Type) q144 :) :); (Transfer.discharge _ _ q19 _ _ q15 q146 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q147 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q149 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q151 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q153 :)
      exact Transfer.doneClose _ _ q155); clear p I X Y Z vol_add link h k c; intro capture p capture capture capture I X Z link Y h k c)
  exact c.P.len_add (link c).1 (h c) (k c)

lemma vol_inf (X Y : z.Land p I) : z.vol (X ⊓ Y) Y = z.vol X Y := by
  unfold vol
  congr 1; funext c
  unfold density
  congr 2
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) {I : Type} (X Y : Atlas.Land (capture_3 p) I) (c : Atlas.Chip
     (capture_3 p)), Atlas.len (Atlas.landInf X Y) Y c = Atlas.len X Y c from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q29 := parcel z p I
      have q88 := fun (q1 : ShelfModel.Stage) => have q86 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q84 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q82 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q11 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q10 q7 :); have q80 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q8 q11 q9 :);
        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q12 :); have q79 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q14.run i)) p (q6
        (q14.run i)) (q8 (q14.run i))) (q16 : Rep q14.stage (maps z) q15) => have q19 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage)
        (Rep.reidx q3 q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run i)) q19 (Rep.reidx q5 q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q6 (q14.run i)) q20 (Rep.reidx q7 q14) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run i)) q21 (Rep.reidx q9 q14) :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q15 q22 q16 :); have q77 := (fun (q17 : ShelfModel.Sample → Type) (q18 : Rep q14.stage I q17) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ I _ q17 q23 q18 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q24 :); have q76 := (fun (q26 : Reidx q14.stage) (q27 : (i : ShelfModel.Sample) → Atlas.Land
        (q15 (q26.run i) (q4 (q14.run (q26.run i)))) (q17 (q26.run i))) (q28 : Rep q26.stage X q27) => have q30 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q26.run i)))
        (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx q3 q14) q26) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q26.run i))) q30 (Rep.reidx
        (Rep.reidx q5 q14) q26) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q26.run i))) q31 (Rep.reidx (Rep.reidx q7 q14) q26) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q26.run i))) q32 (Rep.reidx (Rep.reidx q9 q14) q26) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i =>
        q15 (q26.run i)) q33 (@Rep.reidx _ _ _ _ q15 q16 q26) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q17 (q26.run i)) q34 (Rep.reidx q18 q26) :);
        have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q35 :); have q75 := (fun (q37 : Reidx q26.stage) (q38 : (i : ShelfModel.Sample) → Atlas.Land (q15 (q26.run (q37.run i)) (q4 (q14.run
        (q26.run (q37.run i))))) (q17 (q26.run (q37.run i)))) (q39 : Rep q37.stage Y q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q26.run (q37.run i))))
        (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q26) q37) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q26.run (q37.run i)))) q40 (Rep.reidx
        (Rep.reidx (Rep.reidx q5 q14) q26) q37) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q26.run (q37.run i)))) q41 (Rep.reidx (Rep.reidx (Rep.reidx q7 q14) q26) q37) :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q26.run (q37.run i)))) q42 (Rep.reidx (Rep.reidx (Rep.reidx q9 q14) q26) q37) :); have q44 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q15 (q26.run (q37.run i))) q43 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q15 q16 q26) q37) :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q44 :); have q74 := (fun (q46 : Reidx q37.stage) (q47 : (i : ShelfModel.Sample) → Atlas.Chip (q15 (q26.run (q37.run (q46.run i))) (q4 (q14.run (q26.run (q37.run (q46.run i)))))))
        (q48 : Rep q46.stage c q47) => have q49 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q14) q26) q37) q46 :); have q50 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q14) q26) q37) q46 :); have q51 := (Rep.reidx (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q14) q26) q37) q46 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q26.run (q37.run (q46.run i)))))
        (@Transfer.Prog.models_empty q46.stage) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q26.run (q37.run (q46.run i))))) q52 q50 :);
        have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q26.run (q37.run (q46.run i))))) q53 q49 :); have q55 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q14) q26) q37) q46 :);
        have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q26.run (q37.run (q46.run i))))) q54 q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q15 (q26.run (q37.run (q46.run i)))) q56 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q15 q16 q26) q37) q46) :);
        have q58 := (Rep.reidx (Rep.reidx (Rep.reidx q18 q26) q37) q46 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q17 (q26.run (q37.run (q46.run i)))) q57 q58 :);
        have q60 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q29 _ X _ (fun i => q27 (q37.run (q46.run i))) q59 (@Rep.reidx _ q29 _ X _ (@Rep.reidx _ q29 _ X q27 q28 q37) q46) :);
        have q61 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q29 _ Y _ (fun i => q38 (q46.run i)) q60 (Rep.reidx q39 q46) :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMinLand._proof_1 qi1 z p I X Y) _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q29 _ (X ⊓ Y) _ (fun i => Atlas.landInf (q27 (q37.run (q46.run i))) (q38
        (q46.run i))) q59 q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q29 _ Y _ (fun i => q38 (q46.run i)) q63 (Rep.reidx q39 q46) :); have q65 := (Transfer.Prog.models_push _
        (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (chip z p) _ c _ q47 q64 q48 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@density._proof_1 qi1 z p I (X ⊓ Y) Y c) _ q65 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _
        (@density._proof_1 qi1 z p I X Y c) _ (@Transfer.Prog.models_push _ _ _ _ _ c _ q47 q61 q48) :);
        have q72 : (∀ (q68 : ShelfModel.Sample), Atlas.len (Atlas.landInf (q27 (q37.run (q46.run q68))) (q38 (q46.run q68))) (q38 (q46.run q68)) (q47 q68) = Atlas.len (q27 (q37.run (q46.run q68))) (q38 (q46.run q68)) (q47 q68)) := (fun
        (q68 : ShelfModel.Sample) => let q69 := (q26.run (q37.run (q46.run q68)) :); let q70 := (q14.run q69 :); (@q0 (q2 q70) (q4 q70) (q6 q70) (q8 q70) (q15 q69) (q17 q69) (q27 (q37.run (q46.run q68))) (q38 (q46.run q68)) (q47 q68) :) :);
        have q73 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q66 q67) q72 :); (Transfer.doneBase q46.stage _ q73 :) :); (Transfer.discharge _ _ (chip z p) _ _ q45 q74 :) :); (Transfer.discharge _ _ q29 _ _ q36 q75 :) :);
        (Transfer.discharge _ _ q29 _ _ q25 q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14.stage (Type 1) Type) q77 :) :); (Transfer.discharge _ _ (atlases z) _ _ q13 q79 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℝ) q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q84 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q86 :)
      exact Transfer.doneClose _ _ q88); clear p I vol_inf X Y c; intro capture p capture capture capture I X Y c)
  exact congrArg (fun n : ℕ => Real.log n * c.P.factor) (rix_inf (X c) (Y c))

lemma vol_sup (X Y : z.Land p I) : z.vol X (X ⊔ Y) = z.vol X Y := by
  unfold vol
  congr 1; funext c
  unfold density
  congr 2
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) {I : Type} (X Y : Atlas.Land (capture_3 p) I) (c : Atlas.Chip
     (capture_3 p)), Atlas.len X (Atlas.landSup X Y) c = Atlas.len X Y c from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q87 := fun (q1 : ShelfModel.Stage) => have q85 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q83 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q81 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q11 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q10 q7 :); have q79 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q8 q11 q9 :);
        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q12 :); have q78 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q14.run i)) p (q6
        (q14.run i)) (q8 (q14.run i))) (q16 : Rep q14.stage (maps z) q15) => have q19 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage)
        (Rep.reidx q3 q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run i)) q19 (Rep.reidx q5 q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q6 (q14.run i)) q20 (Rep.reidx q7 q14) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run i)) q21 (Rep.reidx q9 q14) :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q15 q22 q16 :); have q76 := (fun (q17 : ShelfModel.Sample → Type) (q18 : Rep q14.stage I q17) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ I _ q17 q23 q18 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q24 :); have q74 := (fun (q26 : Reidx q14.stage) (q27 : (i : ShelfModel.Sample) → Atlas.Land
        (q15 (q26.run i) (q4 (q14.run (q26.run i)))) (q17 (q26.run i))) (q28 : Rep q26.stage X q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q26.run i)))
        (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx q3 q14) q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q26.run i))) q29 (Rep.reidx
        (Rep.reidx q5 q14) q26) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q26.run i))) q30 (Rep.reidx (Rep.reidx q7 q14) q26) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q26.run i))) q31 (Rep.reidx (Rep.reidx q9 q14) q26) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i =>
        q15 (q26.run i)) q32 (@Rep.reidx _ _ _ _ q15 q16 q26) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q17 (q26.run i)) q33 (Rep.reidx q18 q26) :);
        have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q34 :); have q72 := (fun (q36 : Reidx q26.stage) (q37 : (i : ShelfModel.Sample) → Atlas.Land (q15 (q26.run (q36.run i)) (q4 (q14.run
        (q26.run (q36.run i))))) (q17 (q26.run (q36.run i)))) (q38 : Rep q36.stage Y q37) => have q39 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q26.run (q36.run i))))
        (@Transfer.Prog.models_empty q36.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q26) q36) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q26.run (q36.run i)))) q39 (Rep.reidx
        (Rep.reidx (Rep.reidx q5 q14) q26) q36) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q26.run (q36.run i)))) q40 (Rep.reidx (Rep.reidx (Rep.reidx q7 q14) q26) q36) :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q26.run (q36.run i)))) q41 (Rep.reidx (Rep.reidx (Rep.reidx q9 q14) q26) q36) :); have q43 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q15 (q26.run (q36.run i))) q42 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q15 q16 q26) q36) :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q43 :); have q71 := (fun (q45 : Reidx q36.stage) (q46 : (i : ShelfModel.Sample) → Atlas.Chip (q15 (q26.run (q36.run (q45.run i))) (q4 (q14.run (q26.run (q36.run (q45.run i)))))))
        (q47 : Rep q45.stage c q46) => have q48 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q14) q26) q36) q45 :); have q49 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q14) q26) q36) q45 :); have q50 := (Rep.reidx (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q14) q26) q36) q45 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q26.run (q36.run (q45.run i)))))
        (@Transfer.Prog.models_empty q45.stage) q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q26.run (q36.run (q45.run i))))) q51 q49 :);
        have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q26.run (q36.run (q45.run i))))) q52 q48 :); have q54 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q14) q26) q36) q45 :);
        have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q26.run (q36.run (q45.run i))))) q53 q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q15 (q26.run (q36.run (q45.run i)))) q55 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q15 q16 q26) q36) q45) :);
        have q57 := (Rep.reidx (Rep.reidx (Rep.reidx q18 q26) q36) q45 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q17 (q26.run (q36.run (q45.run i)))) q56 q57 :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (parcel z p I) _ X _ (fun i => q27 (q36.run (q45.run i))) q58 (@Rep.reidx _ _ _ X _ (@Rep.reidx _ _ _ X q27 q28 q36) q45) :);
        have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxLand._proof_1 qi1 z p I X Y) _ (@Transfer.Prog.models_push _ _ _ _ _ Y _ _ q59 (@Rep.reidx _ _ _ Y q37 q38 q45)) :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
        Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (parcel z p I) _ (X ⊔ Y) _ (fun i => Atlas.landSup (q27 (q36.run (q45.run i))) (q37 (q45.run i))) q59 q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip
        (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (chip z p) _ c _ q46 q61 q47 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@density._proof_1 qi1 z p I X (X ⊔ Y) c) _ q62 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _
        (@density._proof_1 qi1 z p I X Y c) _ (@Transfer.Prog.models_push _ _ _ _ _ c _ q46 (@Transfer.Prog.models_push _ _ _ _ _ Y _ _ q59 (@Rep.reidx _ _ _ Y q37 q38 q45)) q47) :);
        have q69 : (∀ (q65 : ShelfModel.Sample), Atlas.len (q27 (q36.run (q45.run q65))) (Atlas.landSup (q27 (q36.run (q45.run q65))) (q37 (q45.run q65))) (q46 q65) = Atlas.len (q27 (q36.run (q45.run q65))) (q37 (q45.run q65))
          (q46 q65)) := (fun (q65 : ShelfModel.Sample) => let q66 := (q26.run (q36.run (q45.run q65)) :); let q67 := (q14.run q66 :); (@q0 (q2 q67) (q4 q67) (q6 q67) (q8 q67) (q15 q66) (q17 q66) (q27 (q36.run (q45.run q65))) (q37
        (q45.run q65)) (q46 q65) :) :); have q70 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q63 q64) q69 :); (Transfer.doneBase q45.stage _ q70 :) :); (Transfer.discharge _ _ (chip z p) _ _ q44 q71 :) :); (Transfer.discharge _ _
        (parcel z p I) _ _ q35 q72 :) :); (Transfer.discharge _ _ (parcel z p I) _ _ q25 q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14.stage (Type 1) Type) q76 :) :); (Transfer.discharge _ _
        (atlases z) _ _ q13 q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q79 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q81 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type Nat.Primes) q83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q85 :)
      exact Transfer.doneClose _ _ q87); clear p I vol_sup X Y c; intro capture p capture capture capture I X Y c)
  exact congrArg (fun n : ℕ => Real.log n * c.P.factor) (rix_sup (X c) (Y c))


lemma vol_zero (h : Y ≤ X) : z.vol X Y = 0 := by
  unfold vol
  rw [← heval_zero (z.cloud p)]
  congr 1; funext c
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ)
     (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) {I : Type} {Y X : Atlas.Land (capture_3 p) I}, Atlas.landLe Y X → ∀ (c : Atlas.Chip (capture_3 p))
     (capture_4 : Type), Atlas.len X Y c / (Atlas.Chip.cell c).b / (Nat.cast (Module.finrank ℚ capture.K) * Nat.cast (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1) = 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fixed StationField
      let q5 := z.k
      let q12 := fixed ℝ
      let q20 := atlases z
      let q33 := parcel z p I
      have q70 := @density._proof_1 qi1 z p I X Y c
      let q71 := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (chip z p) (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q33 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q33 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q12 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) p) z.n) z.bar) (maps z)) I) X) Y) c) q12 q70
      let q72 := q71 / Cell.freq c
      have q73 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q72 (area z)
      have q74 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q71 (Cell.freq c)
      let q92 : (Hy ℝ) := hnatCast z.n
      let q93 := hcard z.L
      let q94 : (Hy ℝ) := hnatCast q93
      let q95 := NF.dg q5 * q94
      have q96 := @instMulHy._proof_1 ℝ Real.instMul (NF.dg q5) q94
      have q134 := fun (q1 : ShelfModel.Stage) => have q132 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q130 := (fun (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q1 p q6) => have q128 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 z.n q8) => have q14 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q8 q13 q9 :); have q126 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q1 z.bar q10) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ q10 q14 q11 :);
        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q15 :); have q125 := (fun (q17 : Reidx q1) (q18 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q17.run i)) p (q8
        (q17.run i)) (q10 (q17.run i))) (q19 : Rep q17.stage (maps z) q18) => have q23 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run i)) (@Transfer.Prog.models_empty q17.stage)
        (Rep.reidx q3 q17) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run i)) q23 (Rep.reidx q7 q17) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q8 (q17.run i)) q24 (Rep.reidx q9 q17) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run i)) q25 (Rep.reidx q11 q17) :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ q18 q26 q19 :); have q123 := (fun (q21 : ShelfModel.Sample → Type) (q22 : Rep q17.stage I q21) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ I _ q21 q27 q22 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q28 :); have q122 := (fun (q30 : Reidx q17.stage)
        (q31 : (i : ShelfModel.Sample) → Atlas.Land (q18 (q30.run i) (q6 (q17.run (q30.run i)))) (q21 (q30.run i))) (q32 : Rep q30.stage Y q31) => have q34 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2
        (q17.run (q30.run i))) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx q3 q17) q30) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q30.run i))) q34 (Rep.reidx
        (Rep.reidx q7 q17) q30) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q30.run i))) q35 (Rep.reidx (Rep.reidx q9 q17) q30) :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q30.run i))) q36 (Rep.reidx (Rep.reidx q11 q17) q30) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18
        (q30.run i)) q37 (@Rep.reidx _ q20 _ _ q18 q19 q30) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q21 (q30.run i)) q38 (Rep.reidx q22 q30) :);
        have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q39 :); have q121 := (fun (q41 : Reidx q30.stage) (q42 : (i : ShelfModel.Sample) → Atlas.Land (q18 (q30.run (q41.run i)) (q6 (q17.run
        (q30.run (q41.run i))))) (q21 (q30.run (q41.run i)))) (q43 : Rep q41.stage X q42) => have q44 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q30.run (q41.run i))))
        (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q30) q41) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q30.run (q41.run i)))) q44 (Rep.reidx
        (Rep.reidx (Rep.reidx q7 q17) q30) q41) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q30.run (q41.run i)))) q45 (Rep.reidx (Rep.reidx (Rep.reidx q9 q17) q30) q41) :);
        have q47 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q17) q30) q41 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q30.run (q41.run i)))) q46 q47 :);
        have q49 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q30.run (q41.run i))) q48 (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ q18 q19 q30) q41) :);
        have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q21 (q30.run (q41.run i))) q49 (Rep.reidx (Rep.reidx q22 q30) q41) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q33 _ Y _ (fun i => q31 (q41.run i)) q50 (@Rep.reidx _ q33 _ Y q31 q32 q41) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q33 _ X _ q42 q51 q43 :);
        have q53 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.landLe ρ.1.2 ρ.2) _ _ q52 :); have q120 := (fun (q54 : Reidx q41.stage) (q55 : ∀ (i : ShelfModel.Sample), Atlas.landLe (q31 (q41.run (q54.run i))) (q42 (q54.run i))) =>
        have q56 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q17) q30) q41) q54 :); have q57 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q17) q30) q41) q54 :); have q58 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q17) q30) q41) q54 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q30.run (q41.run (q54.run i))))) (@Transfer.Prog.models_empty q54.stage) q58 :);
        have q60 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q30.run (q41.run (q54.run i))))) q59 q57 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8
        (q17.run (q30.run (q41.run (q54.run i))))) q60 q56 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q30.run (q41.run (q54.run i))))) q61 (Rep.reidx q47 q54) :);
        have q63 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q30.run (q41.run (q54.run i)))) q62 (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ _
        (@Rep.reidx _ q20 _ _ q18 q19 q30) q41) q54) :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q63 :); have q81 := (Rep.reidx (Rep.reidx (Rep.reidx q22 q30) q41) q54 :); have q119 := (fun
        (q65 : Reidx q54.stage) (q66 : (i : ShelfModel.Sample) → Atlas.Chip (q18 (q30.run (q41.run (q54.run (q65.run i)))) (q6 (q17.run (q30.run (q41.run (q54.run (q65.run i)))))))) (q67 : Rep q65.stage c q66) =>
        have q75 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q30.run (q41.run (q54.run (q65.run i)))))) (@Transfer.Prog.models_empty q65.stage) (@Rep.reidx _ q4 _ _ _ q58 q65) :);
        have q76 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q30.run (q41.run (q54.run (q65.run i)))))) q75 (Rep.reidx q57 q65) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q30.run (q41.run (q54.run (q65.run i)))))) q76 (Rep.reidx q56 q65) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q30.run (q41.run (q54.run
        (q65.run i)))))) q77 (@Rep.reidx _ q12 _ _ _ (Rep.reidx q47 q54) q65) :); have q79 := (Rep.reidx (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ q18 q19 q30) q41) q54) q65 :);
        have q80 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q30.run (q41.run (q54.run (q65.run i))))) q78 q79 :); have q82 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q21 (q30.run (q41.run (q54.run (q65.run i))))) q80 (Rep.reidx q81 q65) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q33 _ X _
        (fun i => q42 (q54.run (q65.run i))) q82 (@Rep.reidx _ q33 _ X _ (@Rep.reidx _ q33 _ X q42 q43 q54) q65) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q33 _ Y _ (fun i => q31
        (q41.run (q54.run (q65.run i)))) q83 (@Rep.reidx _ q33 _ Y _ (@Rep.reidx _ q33 _ Y _ (@Rep.reidx _ q33 _ Y q31 q32 q41) q54) q65) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2))
        (chip z p) _ c _ q66 q84 q67 :); have q86 := (@Transfer.Prog.models_empty q65.stage :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ q70 _ q85 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q71 _ (fun i =>
        Atlas.len (q42 (q54.run (q65.run i))) (q31 (q41.run (q54.run (q65.run i)))) (q66 i)) q86 q87 :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (@Cell.freq._proof_1 qi1 z p c) _
        (@Transfer.Prog.models_push _ _ _ _ _ c _ q66 q80 q67) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (Cell.freq c) _ (fun i => (Atlas.Chip.cell (q66 i)).b) q88 q89 :); have q91 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q12 _ q72 _ (fun i => Atlas.len (q42 (q54.run (q65.run i))) (q31 (q41.run (q54.run (q65.run i)))) (q66 i) / (Atlas.Chip.cell (q66 i)).b) (@Transfer.Prog.models_empty q65.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q74 _ q90) :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.dg._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ q86 (@Rep.reidx _ q4 _ _ _ q58 q65)) :);
        have q98 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (NF.dg q5) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q30.run (q41.run (q54.run (q65.run i)))))).K)) q86 q97 :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q86 (Rep.reidx q56 q65)) :); have q117 := (fun (q68 : ShelfModel.Sample → Type) (q69 : Rep q65.stage z.L q68) =>
        have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ q68 q86 q69 :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 z.L) _ q99 :); have q101 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q93 _ (fun i => Nat.card (q68 i)) q86 q100 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q93) _ q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q12 _ q94 _ (fun i => Nat.cast (Nat.card (q68 i))) q98 q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q95 _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q30.run (q41.run (q54.run
        (q65.run i)))))).K) * Nat.cast (Nat.card (q68 i))) q86 (Transfer.Prog.rep_read _ _ _ _ _ q96 _ q103) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q92 _ (fun i => Nat.cast (q8 (q17.run (q30.run (q41.run (q54.run
        (q65.run i))))))) q104 q105 :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q95 q92) _ q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (ent z) _ (fun i => Nat.cast
        (Module.finrank ℚ (q2 (q17.run (q30.run (q41.run (q54.run (q65.run i)))))).K) * Nat.cast (Nat.card (q68 i)) * Nat.cast (q8 (q17.run (q30.run (q41.run (q54.run (q65.run i))))))) q86 q107 :); have q109 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q12 _ q92 _ (fun i => Nat.cast (q8 (q17.run (q30.run (q41.run (q54.run (q65.run i))))))) q108 q105 :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul (ent z) q92) _ q109 :);
        have q111 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (area z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q30.run (q41.run (q54.run (q65.run i)))))).K) * Nat.cast (Nat.card (q68 i)) * Nat.cast (q8 (q17.run (q30.run
        (q41.run (q54.run (q65.run i)))))) * Nat.cast (q8 (q17.run (q30.run (q41.run (q54.run (q65.run i))))))) q91 q110 :); have q112 := (Transfer.tr_eq _ _ (density z X Y c) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q73 _ q111)
        (@Transfer.tr_std q65.stage ℝ 0) :); have q115 := (fun (q113 : ShelfModel.Sample) => q0 _ _ _ _ (q55 (q65.run q113)) (q66 q113) (q68 q113) :); (Transfer.doneBase q65.stage _ (Transfer.finish _ _ q112 q115) :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65.stage (Type 1) Type) q117 :) :); (Transfer.discharge _ _ (chip z p) _ _ q64 q119 :) :); (Transfer.dischargeProof _ _ _ h _ q53 q120 :) :);
        (Transfer.discharge _ _ q33 _ _ q40 q121 :) :); (Transfer.discharge _ _ q33 _ _ q29 q122 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17.stage (Type 1) Type) q123 :) :);
        (Transfer.discharge _ _ q20 _ _ q16 q125 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q126 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q128 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q130 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q132 :)
      exact Transfer.doneClose _ _ q134); clear p I X Y vol_zero h c; intro capture p capture capture capture I Y X h c capture)
  rw [Atlas.len,c.P.len_zero (h c),zero_div,zero_div]

variable {z}

lemma Link.mono {W : z.Land p I} (h : z.Link W Z) (l : W ≤ X) (u : Y ≤ Z) :
    z.vol X Y ≤ z.vol W Z := by
  unfold vol
  refine eval_monoNative (f := z.density X Y) (g := z.density W Z)
    _ (by (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) {I : Type} {X Y : Atlas.Land (capture_3 p) I} (capture_4 : Type), ∃ (f' : Atlas.Chip (capture_3 p) → ℝ), ∀ (i : Atlas.Chip (capture_3 p)), Atlas.len X Y i / (Atlas.Chip.cell i).b / (Nat.cast (Module.finrank ℚ capture.K) * Nat.cast (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1) = f' i from (by
              set_option backward.isDefEq.respectTransparency false in
              rename_i qi1
              let q4 := fixed StationField
              let q5 := z.k
              let q12 := fixed ℝ
              let q20 := atlases z
              let q33 := parcel z p I
              let q53 := chip z p
              let q58 := Arr q53 q12
              let q97 : (Hy ℝ) := hnatCast z.n
              let q98 := hcard z.L
              let q99 : (Hy ℝ) := hnatCast q98
              let q100 := NF.dg q5 * q99
              have q101 := @instMulHy._proof_1 ℝ Real.instMul (NF.dg q5) q99
              have q147 := fun (q1 : ShelfModel.Stage) => have q145 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q2
                (@Transfer.Prog.models_empty q1) q3 :); have q143 := (fun (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q1 p q6) => have q141 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 z.n q8) =>
                have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q8 q13 q9 :); have q139 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q1 z.bar q10) => have q15 := (Transfer.Prog.models_push _ (fun ρ =>
                ℝ) q12 _ z.bar _ q10 q14 q11 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q15 :); have q138 := (fun (q17 : Reidx q1)
                (q18 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q17.run i)) p (q8 (q17.run i)) (q10 (q17.run i))) (q19 : Rep q17.stage (maps z) q18) => have q23 := (Transfer.Prog.models_push _ (fun ρ =>
                StationField) q4 _ z.k _ (fun i => q2 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q3 q17) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run i)) q23
                (Rep.reidx q7 q17) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run i)) q24 (Rep.reidx q9 q17) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _
                (fun i => q10 (q17.run i)) q25 (Rep.reidx q11 q17) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ q18 q26 q19 :); have q136 := (fun
                (q21 : ShelfModel.Sample → Type) (q22 : Rep q17.stage I q21) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q21 q27 q22 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ =>
                Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q28 :); have q135 := (fun (q30 : Reidx q17.stage) (q31 : (i : ShelfModel.Sample) → Atlas.Land (q18 (q30.run i) (q6 (q17.run (q30.run i)))) (q21 (q30.run i)))
                (q32 : Rep q30.stage X q31) => have q34 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q30.run i))) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx q3 q17) q30) :);
                have q35 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q30.run i))) q34 (Rep.reidx (Rep.reidx q7 q17) q30) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q30.run i))) q35 (Rep.reidx (Rep.reidx q9 q17) q30) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q30.run i))) q36 (Rep.reidx
                (Rep.reidx q11 q17) q30) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q30.run i)) q37 (@Rep.reidx _ q20 _ _ q18 q19 q30) :);
                have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q21 (q30.run i)) q38 (Rep.reidx q22 q30) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land
                (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q39 :); have q134 := (fun (q41 : Reidx q30.stage) (q42 : (i : ShelfModel.Sample) → Atlas.Land (q18 (q30.run (q41.run i)) (q6 (q17.run (q30.run (q41.run i))))) (q21 (q30.run (q41.run i))))
                (q43 : Rep q41.stage Y q42) => have q46 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q30.run (q41.run i)))) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx
                (Rep.reidx q3 q17) q30) q41) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q30.run (q41.run i)))) q46 (Rep.reidx (Rep.reidx (Rep.reidx q7 q17) q30) q41) :);
                have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q30.run (q41.run i)))) q47 (Rep.reidx (Rep.reidx (Rep.reidx q9 q17) q30) q41) :); have q49 := (Rep.reidx (Rep.reidx
                (Rep.reidx q11 q17) q30) q41 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q30.run (q41.run i)))) q48 q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
                (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q30.run (q41.run i))) q50 (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ q18 q19 q30) q41) :); have q52 := (Transfer.Prog.rep_readType _
                (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q51 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q53 _ (fun i => Atlas.Chip (q18 (q30.run (q41.run i)) (q6 (q17.run (q30.run
                (q41.run i)))))) (@Transfer.Prog.models_empty q41.stage) q52 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q12 _ (fun i => ℝ) q54 (@Transfer.tr_std q41.stage Type ℝ) :);
                have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q55 :); have q132 := (fun (q44 : ShelfModel.Sample → Type) (q45 : Rep q41.stage z.L q44) => have q125 := (fun (q57 : Obj.El q58) (q59 : Reidx q41.stage)
                (q60 : (i : ShelfModel.Sample) → Atlas.Chip (q18 (q30.run (q41.run (q59.run i))) (q6 (q17.run (q30.run (q41.run (q59.run i)))))) → ℝ) (q61 : Rep q59.stage q57 q60) => have q62 := (Rep.reidx (Rep.reidx (Rep.reidx
                (Rep.reidx q9 q17) q30) q41) q59 :); have q63 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q17) q30) q41) q59 :); have q64 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q30) q41) q59 :);
                have q65 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q30.run (q41.run (q59.run i))))) (@Transfer.Prog.models_empty q59.stage) q64 :); have q66 := (Transfer.Prog.models_push _
                (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q30.run (q41.run (q59.run i))))) q65 q63 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q30.run (q41.run
                (q59.run i))))) q66 q62 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q30.run (q41.run (q59.run i))))) q67 (Rep.reidx q49 q59) :); have q69 := (Transfer.Prog.models_push _
                (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q30.run (q41.run (q59.run i)))) q68 (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ q18 q19 q30) q41) q59) :);
                have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q69 :); have q86 := (Rep.reidx (Rep.reidx (Rep.reidx q22 q30) q41) q59 :);
                have q123 : (∀ (q71 : Obj.El q53) (q72 : Reidx q59.stage) (q73 : (i : ShelfModel.Sample) → Atlas.Chip (k₀ := q2 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) (p := q6 (q17.run (q30.run (q41.run (q59.run
                  (q72.run i)))))) (q18 (q30.run (q41.run (q59.run (q72.run i)))) (q6 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))))), Rep q72.stage (α := fun (i : ShelfModel.Sample) => Atlas.Chip (k₀ := q2 (q17.run (q30.run (q41.run
                  (q59.run (q72.run i)))))) (p := q6 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) (q18 (q30.run (q41.run (q59.run (q72.run i)))) (q6 (q17.run (q30.run (q41.run (q59.run
                  (q72.run i)))))))) q71 q73 → Transfer.Tr q72.stage (density z X Y q71 = ieval q57 q71) fun (i : ShelfModel.Sample) => HDiv.hDiv (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ)
                  () (Atlas.len (q31 (q41.run (q59.run (q72.run i)))) (q42 (q59.run (q72.run i))) (q73 i) / (Atlas.Chip.cell (q73 i)).b)) (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2 (q17.run (q30.run (q41.run (q59.run
                  (q72.run i)))))).K)) (Nat.cast (Nat.card (q44 (q59.run (q72.run i))))) * Nat.cast (q8 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) * Nat.cast (q8 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))))).1.2 (Sigma.mk
                  (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (Atlas.len (q31 (q41.run (q59.run (q72.run i)))) (q42 (q59.run (q72.run i))) (q73 i) / (Atlas.Chip.cell (q73 i)).b)) (HMul.hMul (α := ℝ)
                  (Nat.cast (Module.finrank ℚ (q2 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))).K)) (Nat.cast (Nat.card (q44 (q59.run (q72.run i))))) * Nat.cast (q8 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) * Nat.cast (q8
                  (q17.run (q30.run (q41.run (q59.run (q72.run i)))))))).2 = (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd
                  (β := fun (ρ : (_ : Unit) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun
                  (ρ : (_ : Unit) × Type) => Type)).fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) =>
                  Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Type) (Sigma.mk (β := fun (ρ : Unit) => Type) () (Atlas.Chip (k₀ := q2 (q17.run
                  (q30.run (q41.run (q59.run (q72.run i)))))) (p := q6 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) (q18 (q30.run (q41.run (q59.run (q72.run i)))) (q6 (q17.run (q30.run (q41.run (q59.run (q72.run i))))))))) ℝ) (q60
                  (q72.run i))) (q73 i) : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type))) × ρ.fst (β := fun
                  (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type)).fst (β := fun (ρ : (_ : Unit) × Type) =>
                  Type).snd (β := fun (ρ : Unit) => Type)).1.2 (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun
                  (ρ : (_ : Unit) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) =>
                  Type)).fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun
                  (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Type) (Sigma.mk (β := fun (ρ : Unit) => Type) () (Atlas.Chip (k₀ := q2 (q17.run (q30.run (q41.run
                  (q59.run (q72.run i)))))) (p := q6 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) (q18 (q30.run (q41.run (q59.run (q72.run i)))) (q6 (q17.run (q30.run (q41.run (q59.run (q72.run i))))))))) ℝ) (q60 (q72.run i)))
                  (q73 i)).2) := (fun (q71 : Obj.El q53) (q72 : Reidx q59.stage) (q73 : (i : ShelfModel.Sample) → Atlas.Chip (q18 (q30.run (q41.run (q59.run (q72.run i)))) (q6 (q17.run (q30.run (q41.run (q59.run (q72.run i))))))))
                (q74 : Rep q72.stage q71 q73) => have q75 := (@density._proof_1 qi1 z p I X Y q71 :); let q76 := (Transfer.Prog.read
                ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
                (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
                ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
                (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q53 (Transfer.Prog.push
                ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
                (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q33 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
                (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q33 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
                (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 (Transfer.Prog.push
                ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q12 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) p) z.n) z.bar) (maps z)) I) X) Y) q71) q12 q75 :);
                let q77 := (q76 / Cell.freq q71 :); have q78 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q77 (area z) :); have q79 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q76 (Cell.freq q71) :);
                have q80 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) (@Transfer.Prog.models_empty q72.stage) (@Rep.reidx _ q4 _ _ _ q64 q72) :);
                have q81 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) q80 (Rep.reidx q63 q72) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) q81 (Rep.reidx q62 q72) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q30.run (q41.run
                (q59.run (q72.run i)))))) q82 (@Rep.reidx _ q12 _ _ _ (Rep.reidx q49 q59) q72) :); have q84 := (Rep.reidx (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ q18 q19 q30) q41) q59) q72 :);
                have q85 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q30.run (q41.run (q59.run (q72.run i))))) q83 q84 :);
                have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q21 (q30.run (q41.run (q59.run (q72.run i))))) q85 (Rep.reidx q86 q72) :); have q88 := (Transfer.Prog.models_push _ (fun ρ =>
                Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q33 _ X _ (fun i => q31 (q41.run (q59.run (q72.run i)))) q87 (@Rep.reidx _ q33 _ X _ (@Rep.reidx _ q33 _ X _ (@Rep.reidx _ q33 _ X q31 q32 q41) q59) q72) :);
                have q89 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q33 _ Y _ (fun i => q42 (q59.run (q72.run i))) q88 (@Rep.reidx _ q33 _ Y _ (@Rep.reidx _ q33 _ Y q42 q43 q59) q72) :);
                have q90 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q53 _ q71 _ q73 q89 q74 :); have q91 := (@Transfer.Prog.models_empty q72.stage :);
                have q92 := (Transfer.Prog.rep_read _ _ _ _ _ q75 _ q90 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q76 _ (fun i => Atlas.len (q31 (q41.run (q59.run (q72.run i)))) (q42 (q59.run (q72.run i)))
                (q73 i)) q91 q92 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (@Cell.freq._proof_1 qi1 z p q71) _ (@Transfer.Prog.models_push _ _ _ q53 _ q71 _ q73 q85 q74) :); have q95 := (Transfer.Prog.models_push _ (fun ρ =>
                ℝ) q12 _ (Cell.freq q71) _ (fun i => (Atlas.Chip.cell (q73 i)).b) q93 q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q77 _ (fun i => Atlas.len (q31 (q41.run (q59.run (q72.run i)))) (q42 (q59.run
                (q72.run i))) (q73 i) / (Atlas.Chip.cell (q73 i)).b) (@Transfer.Prog.models_empty q72.stage) (Transfer.Prog.rep_read _ _ _ _ _ q79 _ q95) :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.dg._proof_1 q5) _
                (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ q91 (@Rep.reidx _ q4 _ _ _ q64 q72)) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (NF.dg q5) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run
                (q30.run (q41.run (q59.run (q72.run i)))))).K)) q91 q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q44 (q59.run (q72.run i))) q91 (Rep.reidx
                (Rep.reidx q45 q59) q72) :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 z.L) _ q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q98 _ (fun i => Nat.card (q44 (q59.run
                (q72.run i)))) q91 q105 :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q98) _ q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q99 _ (fun i => Nat.cast
                (Nat.card (q44 (q59.run (q72.run i))))) q103 q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q100 _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q30.run (q41.run (q59.run
                (q72.run i)))))).K) * Nat.cast (Nat.card (q44 (q59.run (q72.run i))))) q91 (Transfer.Prog.rep_read _ _ _ _ _ q101 _ q108) :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _
                (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q91 (Rep.reidx q62 q72)) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q97 _ (fun i => Nat.cast (q8 (q17.run (q30.run (q41.run (q59.run
                (q72.run i))))))) q109 q110 :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q100 q97) _ q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (ent z) _ (fun i =>
                Nat.cast (Module.finrank ℚ (q2 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))).K) * Nat.cast (Nat.card (q44 (q59.run (q72.run i)))) * Nat.cast (q8 (q17.run (q30.run (q41.run (q59.run (q72.run i))))))) q91 q112 :);
                have q114 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q97 _ (fun i => Nat.cast (q8 (q17.run (q30.run (q41.run (q59.run (q72.run i))))))) q113 q110 :); have q115 := (Transfer.Prog.rep_read _ _ _ _ _
                (@instMulHy._proof_1 ℝ Real.instMul (ent z) q97) _ q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (area z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q30.run (q41.run (q59.run
                (q72.run i)))))).K) * Nat.cast (Nat.card (q44 (q59.run (q72.run i)))) * Nat.cast (q8 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) * Nat.cast (q8 (q17.run (q30.run (q41.run (q59.run (q72.run i))))))) q96 q115 :);
                have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q53 _ (fun i => Atlas.Chip (q18 (q30.run (q41.run (q59.run (q72.run i)))) (q6 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))))) q91
                (@Transfer.Prog.rep_readType _ _ _ _ _ q85) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q12 _ (fun i => ℝ) q117 (@Transfer.tr_std q72.stage Type ℝ) :);
                have q119 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q58 _ q57 _ (fun i => q60 (q72.run i)) q118 (Rep.reidx q61 q72) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q53 _ q71 _ q73 q119 q74 :);
                have q121 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q53 q12 q57 q71) _ q120 :); (Transfer.tr_eq _ _ (density z X Y q71) (ieval q57 q71) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q78 _ q116) q121 :) :);
                (@Transfer.tr_all q59.stage q53 (fun i => Atlas.Chip (q18 (q30.run (q41.run (q59.run i))) (q6 (q17.run (q30.run (q41.run (q59.run i))))))) (fun i => density z X Y i = ieval q57 i) (fun i i_1 => Atlas.len (q31 (q41.run
                (q59.run i))) (q42 (q59.run i)) i_1 / (Atlas.Chip.cell i_1).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q30.run (q41.run (q59.run i))))).K) * Nat.cast (Nat.card (q44 (q59.run i))) * Nat.cast (q8 (q17.run (q30.run (q41.run
                (q59.run i))))) * Nat.cast (q8 (q17.run (q30.run (q41.run (q59.run i)))))) = q60 i i_1) q70 q123 :) :); have q126 := (@Transfer.tr_ex q41.stage q58 (fun i => Atlas.Chip (q18 (q30.run (q41.run i)) (q6 (q17.run (q30.run
                (q41.run i))))) → ℝ) (fun f' => ∀ (i : Obj.El q53), density z X Y i = ieval f' i) (fun i f' => ∀ (i_1 : Atlas.Chip (q18 (q30.run (q41.run i)) (q6 (q17.run (q30.run (q41.run i)))))), Atlas.len (q31 (q41.run i))
                (q42 i) i_1 / (Atlas.Chip.cell i_1).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q30.run (q41.run i)))).K) * Nat.cast (Nat.card (q44 i)) * Nat.cast (q8 (q17.run (q30.run (q41.run i)))) * Nat.cast (q8 (q17.run (q30.run
                (q41.run i))))) = f' i_1) q56 q125 :); have q130 : (∀ (q127 : ShelfModel.Sample), ∃ (f' : Atlas.Chip (q18 (q30.run (q41.run q127)) (q6 (q17.run (q30.run (q41.run q127))))) → ℝ), ∀ (i : Atlas.Chip (q18 (q30.run
                                                         (q41.run q127)) (q6 (q17.run (q30.run (q41.run q127)))))), Atlas.len (q31 (q41.run q127)) (q42 q127) i / (Atlas.Chip.cell i).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q30.run
                                                         (q41.run q127)))).K) * Nat.cast (Nat.card (q44 q127)) * Nat.cast (q8 (q17.run (q30.run (q41.run q127)))) * Nat.cast (q8 (q17.run (q30.run (q41.run q127))))) = f' i) := (fun
                (q127 : ShelfModel.Sample) => let q128 := (q17.run (q30.run (q41.run q127)) :); (@q0 (q2 q128) (q6 q128) (q8 q128) (q10 q128) (q18 (q30.run (q41.run q127))) (q21 (q30.run (q41.run q127))) (q31 (q41.run q127)) (q42 q127)
                (q44 q127) :) :); have q131 := (Transfer.finish (Native (density z X Y)) _ q126 q130 :); (Transfer.doneBase q41.stage _ q131 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41.stage (Type 1) Type) q132 :) :);
                (Transfer.discharge _ _ q33 _ _ q40 q134 :) :); (Transfer.discharge _ _ q33 _ _ q29 q135 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17.stage (Type 1) Type) q136 :) :);
                (Transfer.discharge _ _ q20 _ _ q16 q138 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q139 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q141 :) :);
                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q143 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q145 :)
              exact Transfer.doneClose _ _ q147); clear p I X Y Z mono W h l u; intro capture p capture capture capture I X Y capture); exact ⟨_,fun _ => rfl⟩) (by 
                                                   (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ)
                                                      (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) {I : Type} {W Z : Atlas.Land (capture_3 p) I} (capture_4 : Type), ∃ (f' : Atlas.Chip
                                                      (capture_3 p) → ℝ), ∀ (i : Atlas.Chip (capture_3 p)), Atlas.len W Z i / (Atlas.Chip.cell i).b / (Nat.cast (Module.finrank ℚ capture.K) * Nat.cast
                                                      (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1) = f' i from (by
                                                       set_option backward.isDefEq.respectTransparency false in
                                                       rename_i qi1
                                                       let q4 := fixed StationField
                                                       let q5 := z.k
                                                       let q12 := fixed ℝ
                                                       let q20 := atlases z
                                                       let q33 := parcel z p I
                                                       let q53 := chip z p
                                                       let q58 := Arr q53 q12
                                                       let q97 : (Hy ℝ) := hnatCast z.n
                                                       let q98 := hcard z.L
                                                       let q99 : (Hy ℝ) := hnatCast q98
                                                       let q100 := NF.dg q5 * q99
                                                       have q101 := @instMulHy._proof_1 ℝ Real.instMul (NF.dg q5) q99
                                                       have q147 := fun (q1 : ShelfModel.Stage) => have q145 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                                         StationField) q4 _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q143 := (fun (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q1 p q6) => have q141 := (fun
                                                         (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 z.n q8) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q8 q13 q9 :); have q139 := (fun
                                                         (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q1 z.bar q10) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ q10 q14 q11 :); have q16 := (Transfer.Prog.rep_readType _
                                                         (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q15 :); have q138 := (fun (q17 : Reidx q1) (q18 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q17.run i)) p (q8
                                                         (q17.run i)) (q10 (q17.run i))) (q19 : Rep q17.stage (maps z) q18) => have q23 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run i))
                                                         (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q3 q17) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run i)) q23
                                                         (Rep.reidx q7 q17) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run i)) q24 (Rep.reidx q9 q17) :);
                                                         have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run i)) q25 (Rep.reidx q11 q17) :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
                                                         (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ q18 q26 q19 :); have q136 := (fun (q21 : ShelfModel.Sample → Type) (q22 : Rep q17.stage I q21) =>
                                                         have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q21 q27 q22 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land
                                                         (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q28 :); have q135 := (fun (q30 : Reidx q17.stage) (q31 : (i : ShelfModel.Sample) → Atlas.Land (q18 (q30.run i) (q6 (q17.run (q30.run i)))) (q21
                                                         (q30.run i))) (q32 : Rep q30.stage W q31) => have q34 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q30.run i)))
                                                         (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx q3 q17) q30) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run
                                                         (q30.run i))) q34 (Rep.reidx (Rep.reidx q7 q17) q30) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q30.run i))) q35 (Rep.reidx
                                                         (Rep.reidx q9 q17) q30) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q30.run i))) q36 (Rep.reidx (Rep.reidx q11 q17) q30) :);
                                                         have q38 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q30.run i)) q37
                                                         (@Rep.reidx _ q20 _ _ q18 q19 q30) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q21 (q30.run i)) q38 (Rep.reidx q22 q30) :);
                                                         have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q39 :); have q134 := (fun (q41 : Reidx q30.stage)
                                                         (q42 : (i : ShelfModel.Sample) → Atlas.Land (q18 (q30.run (q41.run i)) (q6 (q17.run (q30.run (q41.run i))))) (q21 (q30.run (q41.run i)))) (q43 : Rep q41.stage Z q42) =>
                                                         have q46 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q30.run (q41.run i)))) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx
                                                         (Rep.reidx q3 q17) q30) q41) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q30.run (q41.run i)))) q46 (Rep.reidx (Rep.reidx
                                                         (Rep.reidx q7 q17) q30) q41) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q30.run (q41.run i)))) q47 (Rep.reidx (Rep.reidx
                                                         (Rep.reidx q9 q17) q30) q41) :); have q49 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q17) q30) q41 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10
                                                         (q17.run (q30.run (q41.run i)))) q48 q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q30.run
                                                         (q41.run i))) q50 (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ q18 q19 q30) q41) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q51 :);
                                                         have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q53 _ (fun i => Atlas.Chip (q18 (q30.run (q41.run i)) (q6 (q17.run (q30.run (q41.run i))))))
                                                         (@Transfer.Prog.models_empty q41.stage) q52 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q12 _ (fun i => ℝ) q54
                                                         (@Transfer.tr_std q41.stage Type ℝ) :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q55 :); have q132 := (fun (q44 : ShelfModel.Sample → Type)
                                                         (q45 : Rep q41.stage z.L q44) => have q125 := (fun (q57 : Obj.El q58) (q59 : Reidx q41.stage) (q60 : (i : ShelfModel.Sample) → Atlas.Chip (q18 (q30.run (q41.run (q59.run i))) (q6
                                                         (q17.run (q30.run (q41.run (q59.run i)))))) → ℝ) (q61 : Rep q59.stage q57 q60) => have q62 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q17) q30) q41) q59 :);
                                                         have q63 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q17) q30) q41) q59 :); have q64 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q30) q41) q59 :);
                                                         have q65 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q30.run (q41.run (q59.run i))))) (@Transfer.Prog.models_empty q59.stage) q64 :);
                                                         have q66 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q30.run (q41.run (q59.run i))))) q65 q63 :);
                                                         have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q30.run (q41.run (q59.run i))))) q66 q62 :); have q68 := (Transfer.Prog.models_push _
                                                         (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q30.run (q41.run (q59.run i))))) q67 (Rep.reidx q49 q59) :); have q69 := (Transfer.Prog.models_push _ (fun ρ =>
                                                         (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q30.run (q41.run (q59.run i)))) q68 (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ _
                                                         (@Rep.reidx _ q20 _ _ q18 q19 q30) q41) q59) :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q69 :); have q86 := (Rep.reidx (Rep.reidx
                                                         (Rep.reidx q22 q30) q41) q59 :); have q123 : (∀ (q71 : Obj.El q53) (q72 : Reidx q59.stage) (q73 : (i : ShelfModel.Sample) → Atlas.Chip (k₀ := q2 (q17.run (q30.run (q41.run (q59.run
                                                                                            (q72.run i)))))) (p := q6 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) (q18 (q30.run (q41.run (q59.run (q72.run i)))) (q6 (q17.run (q30.run
                                                                                            (q41.run (q59.run (q72.run i)))))))), Rep q72.stage (α := fun (i : ShelfModel.Sample) => Atlas.Chip (k₀ := q2 (q17.run (q30.run (q41.run (q59.run
                                                                                            (q72.run i)))))) (p := q6 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) (q18 (q30.run (q41.run (q59.run (q72.run i)))) (q6 (q17.run (q30.run
                                                                                            (q41.run (q59.run (q72.run i)))))))) q71 q73 → Transfer.Tr q72.stage (density z W Z q71 = ieval q57 q71) fun (i : ShelfModel.Sample) => HDiv.hDiv
                                                                                            (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (Atlas.len (q31 (q41.run (q59.run (q72.run i))))
                                                                                            (q42 (q59.run (q72.run i))) (q73 i) / (Atlas.Chip.cell (q73 i)).b)) (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2 (q17.run (q30.run (q41.run
                                                                                            (q59.run (q72.run i)))))).K)) (Nat.cast (Nat.card (q44 (q59.run (q72.run i))))) * Nat.cast (q8 (q17.run (q30.run (q41.run (q59.run
                                                                                            (q72.run i)))))) * Nat.cast (q8 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))))).1.2 (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk
                                                                                            (β := fun (ρ : Unit) => ℝ) () (Atlas.len (q31 (q41.run (q59.run (q72.run i)))) (q42 (q59.run (q72.run i))) (q73 i) / (Atlas.Chip.cell (q73 i)).b))
                                                                                            (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))).K)) (Nat.cast (Nat.card (q44 (q59.run
                                                                                            (q72.run i))))) * Nat.cast (q8 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) * Nat.cast (q8 (q17.run (q30.run (q41.run (q59.run
                                                                                            (q72.run i)))))))).2 = (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd
                                                                                            (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst
                                                                                            (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type)).fst (β := fun
                                                                                            (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun
                                                                                            (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type)) (Sigma.mk (β := fun
                                                                                            (ρ : (_ : Unit) × Type) => Type) (Sigma.mk (β := fun (ρ : Unit) => Type) () (Atlas.Chip (k₀ := q2 (q17.run (q30.run (q41.run (q59.run
                                                                                            (q72.run i)))))) (p := q6 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) (q18 (q30.run (q41.run (q59.run (q72.run i)))) (q6 (q17.run (q30.run
                                                                                            (q41.run (q59.run (q72.run i))))))))) ℝ) (q60 (q72.run i))) (q73 i) : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun
                                                                                            (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type))) × ρ.fst (β := fun
                                                                                            (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun
                                                                                            (ρ : (_ : Unit) × Type) => Type)).fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type)).1.2 (Sigma.mk (β := fun
                                                                                            (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun
                                                                                            (ρ : (_ : Unit) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd
                                                                                            (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type)).fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun
                                                                                            (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun
                                                                                            (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Type) (Sigma.mk (β := fun
                                                                                            (ρ : Unit) => Type) () (Atlas.Chip (k₀ := q2 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) (p := q6 (q17.run (q30.run (q41.run (q59.run
                                                                                            (q72.run i)))))) (q18 (q30.run (q41.run (q59.run (q72.run i)))) (q6 (q17.run (q30.run (q41.run (q59.run (q72.run i))))))))) ℝ) (q60 (q72.run i)))
                                                                                            (q73 i)).2) := (fun (q71 : Obj.El q53) (q72 : Reidx q59.stage) (q73 : (i : ShelfModel.Sample) → Atlas.Chip (q18 (q30.run (q41.run (q59.run
                                                         (q72.run i)))) (q6 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))))) (q74 : Rep q72.stage q71 q73) => have q75 := (@density._proof_1 qi1 z p I W Z q71 :);
                                                         let q76 := (Transfer.Prog.read
                                                         ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                         (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
                                                         ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                         (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q53 (Transfer.Prog.push
                                                         ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                         (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q33 (Transfer.Prog.push
                                                         ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
                                                         (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q33 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2))
                                                         (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ =>
                                                         (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q12 (Transfer.Prog.push
                                                         ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
                                                         (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) p) z.n) z.bar) (maps z)) I) W) Z) q71) q12 q75 :); let q77 := (q76 / Cell.freq q71 :);
                                                         have q78 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q77 (area z) :); have q79 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q76 (Cell.freq q71) :);
                                                         have q80 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) (@Transfer.Prog.models_empty q72.stage)
                                                         (@Rep.reidx _ q4 _ _ _ q64 q72) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) q80
                                                         (Rep.reidx q63 q72) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) q81
                                                         (Rep.reidx q62 q72) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) q82
                                                         (@Rep.reidx _ q12 _ _ _ (Rep.reidx q49 q59) q72) :); have q84 := (Rep.reidx (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ q18 q19 q30) q41) q59) q72 :);
                                                         have q85 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q30.run (q41.run (q59.run
                                                         (q72.run i))))) q83 q84 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q21 (q30.run (q41.run (q59.run (q72.run i))))) q85
                                                         (Rep.reidx q86 q72) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q33 _ W _ (fun i => q31 (q41.run (q59.run (q72.run i)))) q87
                                                         (@Rep.reidx _ q33 _ W _ (@Rep.reidx _ q33 _ W _ (@Rep.reidx _ q33 _ W q31 q32 q41) q59) q72) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land
                                                         (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q33 _ Z _ (fun i => q42 (q59.run (q72.run i))) q88 (@Rep.reidx _ q33 _ Z _ (@Rep.reidx _ q33 _ Z q42 q43 q59) q72) :);
                                                         have q90 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q53 _ q71 _ q73 q89 q74 :); have q91 := (@Transfer.Prog.models_empty q72.stage :);
                                                         have q92 := (Transfer.Prog.rep_read _ _ _ _ _ q75 _ q90 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q76 _ (fun i => Atlas.len (q31 (q41.run (q59.run (q72.run i))))
                                                         (q42 (q59.run (q72.run i))) (q73 i)) q91 q92 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (@Cell.freq._proof_1 qi1 z p q71) _
                                                         (@Transfer.Prog.models_push _ _ _ q53 _ q71 _ q73 q85 q74) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (Cell.freq q71) _ (fun i => (Atlas.Chip.cell
                                                         (q73 i)).b) q93 q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q77 _ (fun i => Atlas.len (q31 (q41.run (q59.run (q72.run i)))) (q42 (q59.run (q72.run i)))
                                                         (q73 i) / (Atlas.Chip.cell (q73 i)).b) (@Transfer.Prog.models_empty q72.stage) (Transfer.Prog.rep_read _ _ _ _ _ q79 _ q95) :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _
                                                         (NF.dg._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ q91 (@Rep.reidx _ q4 _ _ _ q64 q72)) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _
                                                         (NF.dg q5) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))).K)) q91 q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                         (GermKit.U.standard Type) _ z.L _ (fun i => q44 (q59.run (q72.run i))) q91 (Rep.reidx (Rep.reidx q45 q59) q72) :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _
                                                         (hcard._proof_1 z.L) _ q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q98 _ (fun i => Nat.card (q44 (q59.run (q72.run i)))) q91 q105 :);
                                                         have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q98) _ q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q99 _ (fun i =>
                                                         Nat.cast (Nat.card (q44 (q59.run (q72.run i))))) q103 q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q100 _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run
                                                         (q30.run (q41.run (q59.run (q72.run i)))))).K) * Nat.cast (Nat.card (q44 (q59.run (q72.run i))))) q91 (Transfer.Prog.rep_read _ _ _ _ _ q101 _ q108) :);
                                                         have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q91 (Rep.reidx q62 q72)) :);
                                                         have q111 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q97 _ (fun i => Nat.cast (q8 (q17.run (q30.run (q41.run (q59.run (q72.run i))))))) q109 q110 :);
                                                         have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q100 q97) _ q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (ent z) _
                                                         (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))).K) * Nat.cast (Nat.card (q44 (q59.run (q72.run i)))) * Nat.cast (q8 (q17.run (q30.run
                                                         (q41.run (q59.run (q72.run i))))))) q91 q112 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q97 _ (fun i => Nat.cast (q8 (q17.run (q30.run (q41.run (q59.run
                                                         (q72.run i))))))) q113 q110 :); have q115 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul (ent z) q97) _ q114 :); have q116 := (Transfer.Prog.models_push _
                                                         (fun ρ => ℝ) q12 _ (area z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))).K) * Nat.cast (Nat.card (q44 (q59.run
                                                         (q72.run i)))) * Nat.cast (q8 (q17.run (q30.run (q41.run (q59.run (q72.run i)))))) * Nat.cast (q8 (q17.run (q30.run (q41.run (q59.run (q72.run i))))))) q96 q115 :);
                                                         have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q53 _ (fun i => Atlas.Chip (q18 (q30.run (q41.run (q59.run (q72.run i)))) (q6 (q17.run (q30.run
                                                         (q41.run (q59.run (q72.run i)))))))) q91 (@Transfer.Prog.rep_readType _ _ _ _ _ q85) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q12 _
                                                         (fun i => ℝ) q117 (@Transfer.tr_std q72.stage Type ℝ) :); have q119 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q58 _ q57 _ (fun i => q60 (q72.run i)) q118
                                                         (Rep.reidx q61 q72) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q53 _ q71 _ q73 q119 q74 :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _
                                                         (@ieval._proof_1 q53 q12 q57 q71) _ q120 :); (Transfer.tr_eq _ _ (density z W Z q71) (ieval q57 q71) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q78 _ q116) q121 :) :);
                                                         (@Transfer.tr_all q59.stage q53 (fun i => Atlas.Chip (q18 (q30.run (q41.run (q59.run i))) (q6 (q17.run (q30.run (q41.run (q59.run i))))))) (fun i => density z W Z i = ieval q57 i)
                                                         (fun i i_1 => Atlas.len (q31 (q41.run (q59.run i))) (q42 (q59.run i)) i_1 / (Atlas.Chip.cell i_1).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q30.run (q41.run
                                                         (q59.run i))))).K) * Nat.cast (Nat.card (q44 (q59.run i))) * Nat.cast (q8 (q17.run (q30.run (q41.run (q59.run i))))) * Nat.cast (q8 (q17.run (q30.run (q41.run
                                                         (q59.run i)))))) = q60 i i_1) q70 q123 :) :); have q126 := (@Transfer.tr_ex q41.stage q58 (fun i => Atlas.Chip (q18 (q30.run (q41.run i)) (q6 (q17.run (q30.run (q41.run i))))) → ℝ)
                                                         (fun f' => ∀ (i : Obj.El q53), density z W Z i = ieval f' i) (fun i f' => ∀ (i_1 : Atlas.Chip (q18 (q30.run (q41.run i)) (q6 (q17.run (q30.run (q41.run i)))))), Atlas.len (q31
                                                         (q41.run i)) (q42 i) i_1 / (Atlas.Chip.cell i_1).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q30.run (q41.run i)))).K) * Nat.cast (Nat.card (q44 i)) * Nat.cast (q8 (q17.run (q30.run
                                                         (q41.run i)))) * Nat.cast (q8 (q17.run (q30.run (q41.run i))))) = f' i_1) q56 q125 :);
                                                         have q130 : (∀ (q127 : ShelfModel.Sample), ∃ (f' : Atlas.Chip (q18 (q30.run (q41.run q127)) (q6 (q17.run (q30.run (q41.run q127))))) → ℝ), ∀ (i : Atlas.Chip (q18 (q30.run
                                                           (q41.run q127)) (q6 (q17.run (q30.run (q41.run q127)))))), Atlas.len (q31 (q41.run q127)) (q42 q127) i / (Atlas.Chip.cell i).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q30.run
                                                           (q41.run q127)))).K) * Nat.cast (Nat.card (q44 q127)) * Nat.cast (q8 (q17.run (q30.run (q41.run q127)))) * Nat.cast (q8 (q17.run (q30.run (q41.run q127))))) = f' i) := (fun
                                                         (q127 : ShelfModel.Sample) => let q128 := (q17.run (q30.run (q41.run q127)) :); (@q0 (q2 q128) (q6 q128) (q8 q128) (q10 q128) (q18 (q30.run (q41.run q127))) (q21 (q30.run
                                                         (q41.run q127))) (q31 (q41.run q127)) (q42 q127) (q44 q127) :) :); have q131 := (Transfer.finish (Native (density z W Z)) _ q126 q130 :); (Transfer.doneBase q41.stage _ q131 :) :);
                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41.stage (Type 1) Type) q132 :) :); (Transfer.discharge _ _ q33 _ _ q40 q134 :) :);
                                                         (Transfer.discharge _ _ q33 _ _ q29 q135 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17.stage (Type 1) Type) q136 :) :);
                                                         (Transfer.discharge _ _ q20 _ _ q16 q138 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q139 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                         (@Transfer.tr_std q1 Type ℕ) q141 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q143 :) :);
                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q145 :)
                                                       exact Transfer.doneClose _ _ q147); clear p I X Y Z mono W h l u; intro capture p capture capture capture I W Z capture); exact ⟨_,fun _ => rfl⟩) (fun c => ?_)
  unfold density
  rw [div_le_div_iff_of_pos_right (by (set_option backward.isDefEq.respectTransparency false in
                                       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                       let q5 : (Hy ℝ) := hnatCast (hcard z.L)
                                       let q7 := Tropic.Step.one q4
                                       let q8 := NF.dg z.k
                                       have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q7 q5) fun h => q5) (Tropic.fork q4 2 (fun h => q7) (Tropic.fork q4 3 (fun h =>
                                         Tropic.Op.sub q4 q7 q8) fun h => q8)) }) 4 q8 7 rfl rfl
                                       have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q7 q5) fun h => q5) (Tropic.fork q4 2 (fun h => q7) (Tropic.fork q4 3 (fun h =>
                                         Tropic.Op.sub q4 q7 q8) fun h => q8)) }) 3 (Tropic.Op.sub q4 q7 q8) 7 rfl rfl
                                       have q11 := @Iff.mp (1 ≤ q8) (Tropic.Good q4 true true (Tropic.Op.sub q4 q7 q8)) (Tropic.Op.leSub q4 q7 q8) (NF.dg_ge z.k)
                                       have q15 := fun (q6 : ¬Tropic.Promo q4 true q7 q8) => have q12 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q9 q6)
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q10 q11) :); have q13 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ q7 _ (@Tropic.Lin.radd q4 _ _ _
                                         (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) q8 _ (@Tropic.spot_intro q4 _ 4 q8 7 rfl rfl) q7 _ (@Tropic.spot_intro q4 _ 2 q7 7 rfl rfl) (@Tropic.Op.subRow q4 q7 q8))) _ q12 :);
                                         (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q7 q5) fun h => q5) (Tropic.fork q4 2 (fun h => q7) (Tropic.fork q4 3 (fun h =>
                                            Tropic.Op.sub q4 q7 q8) fun h => q8)) }) true q7 true (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro q4 _ 2 q7 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4)))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q13 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (Tropic.Step.pos_one q4) :)
                                       have q16 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q15)
                                       have q17 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.h) (Scale.v z.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_h _))
                                       have q18 := Tropic.Step.cmp_link q4 (Scale.v z.sharp) (Scale.v z.G) q7 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q17)
                                       have q19 := Tropic.Step.cmp_link _ (Tropic.Step.two q4) _ _ q16 q18
                                       let q21 := q8 * q5
                                       let q22 : (Hy ℝ) := hnatCast z.n
                                       have q23 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.sharp) q22 (hnatCast z.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds _))
                                       let q25 := q21 * q22
                                       have q28 := fun (q26 : ¬Tropic.Good q4 true false q8) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q15) (Tropic.Step.sign_cover _ _ q26)
                                       have q29 := Tropic.Step.prod_sign q4 q8 q5 q21 rfl false false (Classical.byContradiction q28) (trop_hnatCast (hcard z.L))
                                       have q32 := fun (q30 : ¬Tropic.Good q4 true false q22) => @Iff.mp (q22 > 0) (¬Tropic.Good q4 true true q22) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q22) (@And.left _ _ (@Settings.on_n _))
                                         (Tropic.Step.sign_cover _ _ q30)
                                       have q33 := Tropic.Step.prod_sign q4 q21 q22 q25 rfl false false q29 (Classical.byContradiction q32)
                                       let q34 := ent z * q22
                                       have q35 := Tropic.Step.prod_sign q4 q25 q22 q34 rfl false false q33 (Classical.byContradiction q32)
                                       have q47 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q7 q5) fun h => q5) (Tropic.fork q4 2 (fun h => q7) (Tropic.fork q4 3 (fun h =>
                                         Tropic.Op.sub q4 q7 q8) fun h => q8)) }) 1 q5 7 rfl rfl
                                       have q48 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q7 q5) fun h => q5) (Tropic.fork q4 2 (fun h => q7) (Tropic.fork q4 3 (fun h =>
                                         Tropic.Op.sub q4 q7 q8) fun h => q8)) }) 0 (Tropic.Op.sub q4 q7 q5) 7 rfl rfl
                                       have q49 := @Iff.mp (1 ≤ q5) (Tropic.Good q4 true true (Tropic.Op.sub q4 q7 q5)) (Tropic.Op.leSub q4 q7 q5) (Settings.lge z.toSettings)
                                       have q53 := fun (q1 : ¬0 < area z) => have q38 := (fun (q36 : ¬Tropic.Good q4 true true q34) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ q34) q36) :); have q39 := (Tropic.Step.sign_zero _ _ q35
                                         (Classical.byContradiction q38) :); have q41 := (fun (q24 : ¬Tropic.Good q4 false false q25) => Tropic.Step.prod_nz q4 q25 q22 q34 rfl q24 (Tropic.Step.cmp_z _ _ _ _ q23) q39 :); have q43 := (fun
                                         (q20 : ¬Tropic.Good q4 false false q21) => Tropic.Step.prod_nz q4 q21 q22 q25 rfl q20 (Tropic.Step.cmp_z _ _ _ _ q23) (Classical.byContradiction q41) :); have q45 := (fun
                                         (q2 : ¬Tropic.Good q4 false false q5) => Tropic.Step.prod_nz q4 q8 q5 q21 rfl q19 q2 (Classical.byContradiction q43) :); have q46 := (Tropic.Step.of_zero q4 q5 true
                                         (Classical.byContradiction q45) :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q47 q46) (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q48 q49) :); have q51 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero _ _ _ _ _ (@Tropic.Lin.radd _ _ _ _
                                         (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ q50 :);
                                         (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ q51 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (Tropic.Step.pos_one q4) :)
                                       exact Classical.byContradiction q53)),div_le_div_iff_of_pos_right (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                              rename_i qi1
                                                                                                              have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                              let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                                                              let q4 := Tropic.Step.one q3
                                                                                                              have q5 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4
                                                                                                                                                   (Cell.lo c)) fun h => Cell.lo c) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h =>
                                                                                                                Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c)) fun h => Cell.freq c)) }) 0 (Tropic.Op.sub q3 q4 (Cell.lo c)) 11 rfl rfl
                                                                                                              have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4
                                                                                                                                                   (Cell.lo c)) fun h => Cell.lo c) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h =>
                                                                                                                Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c)) fun h => Cell.freq c)) }) 1 (Cell.lo c) 11 rfl rfl
                                                                                                              have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4
                                                                                                                                                   (Cell.lo c)) fun h => Cell.lo c) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h =>
                                                                                                                Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c)) fun h => Cell.freq c)) }) 2 q4 11 rfl rfl
                                                                                                              have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q3 q4 (Cell.lo c))
                                                                                                              have q9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 4 _ 11 rfl rfl) _ _ q6
                                                                                                                (Tropic.Op.subRow q3 (Cell.lo c) (Cell.freq c))
                                                                                                              have q10 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9)
                                                                                                              have q13 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4
                                                                                                                                                    (Cell.lo c)) fun h => Cell.lo c) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h =>
                                                                                                                Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c)) fun h => Cell.freq c)) }) 4 (Cell.freq c) 11 rfl rfl
                                                                                                              have q16 := @Iff.mp (1 ≤ Cell.lo c) (Tropic.Good q3 true true (Tropic.Op.sub q3 q4 (Cell.lo c))) (Tropic.Op.leSub q3 q4
                                                                                                                (Cell.lo c)) (@And.left _ _ (@Cell.frequencies qi1 z p c))
                                                                                                              have q17 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c))) (Tropic.Op.leSub q3 (Cell.lo c)
                                                                                                                (Cell.freq c)) (@And.left _ _ (@And.right _ _ (@Cell.frequencies qi1 z p c)))
                                                                                                              have q18 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4
                                                                                                                                                    (Cell.lo c)) fun h => Cell.lo c) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h =>
                                                                                                                Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c)) fun h => Cell.freq c)) }) 3 (Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c)) 11 rfl rfl
                                                                                                              have q19 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q5 q16)
                                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q18 q17)
                                                                                                              have q21 := fun (q1 : ¬0 < Cell.freq c) => have q12 := (fun (q11 : ¬Tropic.Good q3 true true (Cell.freq c)) => q1 (@Iff.mpr _ _
                                                                                                                (@Tropic.Op.ltNot q3 _ _) q11) :); have q14 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q13 (Classical.byContradiction q12) :);
                                                                                                                have q15 := (Tropic.Lin.plus _ _ _ _ _ q10 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q14 :);
                                                                                                                (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (Cell.lo c))
                                                                                                                                           fun h => Cell.lo c) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3
                                                                                                                   (Cell.lo c) (Cell.freq c)) fun h => Cell.freq c)) }) true q4 true (Tropic.Pack.spot (Nat.pow 11 2))
                                                                                                                   (@Tropic.spot_intro _ _ 2 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                   (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4)))
                                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))
                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))
                                                                                                                   (Tropic.Lin.plus _ _ _ _ _ q15 _ q19) 0 (@Tropic.checked q3 _ _ 11 rfl rfl) (Tropic.Step.pos_one q3) :)
                                                                                                              exact Classical.byContradiction q21))]
  (suffices q0 : ∀ (capture : StationField), ∀ {x14 : Nat.Primes}, ∀ (x15 : ℕ), ∀ (x16 : ℝ), ∀ (x17 : (p : Nat.Primes) → Atlas capture p x15 x16), ∀ {x18 : Type}, ∀ {x19 : Atlas.Land (x17 x14) x18}, ∀ {x20 : Atlas.Land (x17 x14) x18}, (Atlas.Link x19 x20) → ∀ {x22 : Atlas.Land (x17 x14) x18}, (Atlas.landLe x19 x22) → ∀ {x24 : Atlas.Land (x17 x14) x18}, (Atlas.landLe x24 x20) → ∀ (x26 : Atlas.Chip
     (x17 x14)), @LE.le ℝ Real.partialOrder.toLE (Atlas.len x22 x24 x26) (Atlas.len x19 x20 x26) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fixed StationField
      let q11 := fixed ℝ
      let q19 := atlases z
      let q20 := maps z
      let q23 := GermKit.U.standard Type
      let q34 := parcel z p I
      let q131 := Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q23 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q11
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q20) I
      have q132 := @density._proof_1 qi1 z p I X Y c
      have q140 := @density._proof_1 qi1 z p I W Z c
      have q167 := fun (q1 : ShelfModel.Stage) => have q165 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q163 := (fun (q5 : ShelfModel.Sample → Nat.Primes) (q6 : Rep q1 p q5) => have q161 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 z.n q7) => have q13 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q7 q12 q8 :); have q159 := (fun (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q1 z.bar q9) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ q9 q13 q10 :);
        have q15 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q14 :); have q158 := (fun (q16 : Reidx q1) (q17 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q16.run i)) p (q7
        (q16.run i)) (q9 (q16.run i))) (q18 : Rep q16.stage q20 q17) => have q24 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16) :);
        have q25 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run i)) q24 (Rep.reidx q6 q16) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run i)) q25
        (Rep.reidx q8 q16) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run i)) q26 (Rep.reidx q10 q16) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ q17 q27 q18 :); have q156 := (fun (q21 : ShelfModel.Sample → Type) (q22 : Rep q16.stage I q21) => have q29 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q23 _ I _ q21 q28 q22 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q29 :); have q155 := (fun (q31 : Reidx q16.stage) (q32 : (i : ShelfModel.Sample) → Atlas.Land (q17
        (q31.run i) (q5 (q16.run (q31.run i)))) (q21 (q31.run i))) (q33 : Rep q31.stage W q32) => have q35 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run (q31.run i)))
        (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q3 q16) q31) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q31.run i))) q35 (Rep.reidx
        (Rep.reidx q6 q16) q31) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q31.run i))) q36 (Rep.reidx (Rep.reidx q8 q16) q31) :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q31.run i))) q37 (Rep.reidx (Rep.reidx q10 q16) q31) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q17
        (q31.run i)) q38 (@Rep.reidx _ q19 _ q20 q17 q18 q31) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q23 _ I _ (fun i => q21 (q31.run i)) q39 (Rep.reidx q22 q31) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q40 :); have q154 := (fun (q42 : Reidx q31.stage) (q43 : (i : ShelfModel.Sample) → Atlas.Land (q17 (q31.run (q42.run i)) (q5 (q16.run (q31.run (q42.run i))))) (q21 (q31.run (q42.run i))))
        (q44 : Rep q42.stage Z q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run (q31.run (q42.run i)))) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q16) q31) q42) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q31.run (q42.run i)))) q45 (Rep.reidx (Rep.reidx (Rep.reidx q6 q16) q31) q42) :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q31.run (q42.run i)))) q46 (Rep.reidx (Rep.reidx (Rep.reidx q8 q16) q31) q42) :); have q48 := (Rep.reidx (Rep.reidx
        (Rep.reidx q10 q16) q31) q42 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q31.run (q42.run i)))) q47 q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q17 (q31.run (q42.run i))) q49 (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 q17 q18 q31) q42) :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q23 _ I _ (fun i => q21 (q31.run (q42.run i))) q50 (Rep.reidx (Rep.reidx q22 q31) q42) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 _ W _ (fun i => q32 (q42.run i)) q51
        (@Rep.reidx _ q34 _ W q32 q33 q42) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 _ Z _ q43 q52 q44 :); have q54 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Atlas.Link ρ.1.2 ρ.2) _ _ q53 :); have q153 := (fun (q55 : Reidx q42.stage) (q56 : ∀ (i : ShelfModel.Sample), Atlas.Link (q32 (q42.run (q55.run i))) (q43 (q55.run i))) => have q57 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q8 q16) q31) q42) q55 :); have q58 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q16) q31) q42) q55 :); have q59 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q16) q31) q42) q55 :);
        have q60 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run (q31.run (q42.run (q55.run i))))) (@Transfer.Prog.models_empty q55.stage) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q31.run (q42.run (q55.run i))))) q60 q58 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q31.run (q42.run
        (q55.run i))))) q61 q57 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q31.run (q42.run (q55.run i))))) q62 (Rep.reidx q48 q55) :); have q64 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q17 (q31.run (q42.run (q55.run i)))) q63 (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 q17 q18 q31) q42) q55) :);
        have q65 := (Rep.reidx (Rep.reidx (Rep.reidx q22 q31) q42) q55 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q23 _ I _ (fun i => q21 (q31.run (q42.run (q55.run i)))) q64 q65 :);
        have q67 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q66 :); have q152 := (fun (q68 : Reidx q55.stage) (q69 : (i : ShelfModel.Sample) → Atlas.Land (q17 (q31.run (q42.run (q55.run (q68.run i))))
        (q5 (q16.run (q31.run (q42.run (q55.run (q68.run i))))))) (q21 (q31.run (q42.run (q55.run (q68.run i)))))) (q70 : Rep q68.stage X q69) => have q71 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2
        (q16.run (q31.run (q42.run (q55.run (q68.run i)))))) (@Transfer.Prog.models_empty q68.stage) (@Rep.reidx _ q4 _ _ _ q59 q68) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run
        (q31.run (q42.run (q55.run (q68.run i)))))) q71 (Rep.reidx q58 q68) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q31.run (q42.run (q55.run (q68.run i)))))) q72
        (Rep.reidx q57 q68) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q31.run (q42.run (q55.run (q68.run i)))))) q73 (@Rep.reidx _ q11 _ _ _ (Rep.reidx q48 q55) q68) :);
        have q75 := (Rep.reidx (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 q17 q18 q31) q42) q55) q68 :); have q76 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q17 (q31.run (q42.run (q55.run (q68.run i))))) q74 q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q23 _ I _ (fun i => q21 (q31.run (q42.run
        (q55.run (q68.run i))))) q76 (Rep.reidx q65 q68) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 _ W _ (fun i => q32 (q42.run (q55.run (q68.run i)))) q77 (@Rep.reidx _ q34 _ W _
        (@Rep.reidx _ q34 _ W _ (@Rep.reidx _ q34 _ W q32 q33 q42) q55) q68) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 _ X _ q69 q78 q70 :); have q80 := (Transfer.Prog.tr_readProp _
        (fun ρ => Atlas.landLe ρ.1.2 ρ.2) _ _ q79 :); have q151 := (fun (q81 : Reidx q68.stage) (q82 : ∀ (i : ShelfModel.Sample), Atlas.landLe (q32 (q42.run (q55.run (q68.run (q81.run i))))) (q69 (q81.run i))) =>
        have q83 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run (q31.run (q42.run (q55.run (q68.run (q81.run i))))))) (@Transfer.Prog.models_empty q81.stage) (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q59 q68) q81) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q31.run (q42.run (q55.run (q68.run (q81.run i))))))) q83 (Rep.reidx
        (Rep.reidx q58 q68) q81) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q31.run (q42.run (q55.run (q68.run (q81.run i))))))) q84 (@Rep.reidx _ _ _ _ _ (Rep.reidx q57 q68) q81) :);
        have q86 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q31.run (q42.run (q55.run (q68.run (q81.run i))))))) q85 (@Rep.reidx _ q11 _ _ _ (@Rep.reidx _ q11 _ _ _ (Rep.reidx q48 q55) q68) q81) :);
        have q87 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q17 (q31.run (q42.run (q55.run (q68.run (q81.run i)))))) q86 (@Rep.reidx _ q19 _ q20 _ q75 q81) :);
        have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q23 _ I _ (fun i => q21 (q31.run (q42.run (q55.run (q68.run (q81.run i)))))) q87 (@Rep.reidx _ q23 _ I _ (Rep.reidx q65 q68) q81) :); have q89 := (Transfer.Prog.rep_readType _
        (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q88 :); have q134 := (Rep.reidx (@Rep.reidx _ q34 _ W _ (@Rep.reidx _ q34 _ W _ (@Rep.reidx _ q34 _ W q32 q33 q42) q55) q68) q81 :); have q150 := (fun (q90 : Reidx q81.stage)
        (q91 : (i : ShelfModel.Sample) → Atlas.Land (q17 (q31.run (q42.run (q55.run (q68.run (q81.run (q90.run i)))))) (q5 (q16.run (q31.run (q42.run (q55.run (q68.run (q81.run (q90.run i))))))))) (q21 (q31.run (q42.run (q55.run (q68.run
        (q81.run (q90.run i)))))))) (q92 : Rep q90.stage Y q91) => have q93 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run (q31.run (q42.run (q55.run (q68.run (q81.run (q90.run i))))))))
        (@Transfer.Prog.models_empty q90.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q59 q68) q81) q90) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run
        (q31.run (q42.run (q55.run (q68.run (q81.run (q90.run i)))))))) q93 (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx q58 q68) q81) q90) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run
        (q31.run (q42.run (q55.run (q68.run (q81.run (q90.run i)))))))) q94 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q57 q68) q81) q90) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9
        (q16.run (q31.run (q42.run (q55.run (q68.run (q81.run (q90.run i)))))))) q95 (@Rep.reidx _ q11 _ _ _ (@Rep.reidx _ q11 _ _ _ (@Rep.reidx _ q11 _ _ _ (Rep.reidx q48 q55) q68) q81) q90) :); have q97 := (Transfer.Prog.models_push _
        (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q17 (q31.run (q42.run (q55.run (q68.run (q81.run (q90.run i))))))) q96 (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 _ q75 q81) q90) :);
        have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q23 _ I _ (fun i => q21 (q31.run (q42.run (q55.run (q68.run (q81.run (q90.run i))))))) q97 (@Rep.reidx _ q23 _ I _ (@Rep.reidx _ q23 _ I _ (Rep.reidx q65 q68) q81) q90) :);
        have q99 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 _ Y _ q91 q98 q92 :); have q100 := (Rep.reidx (@Rep.reidx _ q34 _ Z _ (@Rep.reidx _ q34 _ Z _
        (@Rep.reidx _ q34 _ Z q43 q44 q55) q68) q81) q90 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 _ Z _ (fun i => q43 (q55.run (q68.run (q81.run (q90.run i))))) q99 q100 :);
        have q102 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.landLe ρ.1.2 ρ.2) _ _ q101 :); have q149 := (fun (q103 : Reidx q90.stage) (q104 : ∀ (i : ShelfModel.Sample), Atlas.landLe (q91 (q103.run i)) (q43 (q55.run (q68.run (q81.run
        (q90.run (q103.run i))))))) => have q105 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q59 q68) q81) q90) q103 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _
        (fun i => q2 (q16.run (q31.run (q42.run (q55.run (q68.run (q81.run (q90.run (q103.run i))))))))) (@Transfer.Prog.models_empty q103.stage) q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _
        (fun i => q5 (q16.run (q31.run (q42.run (q55.run (q68.run (q81.run (q90.run (q103.run i))))))))) q106 (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx q58 q68) q81) q90) q103) :);
        have q108 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q31.run (q42.run (q55.run (q68.run (q81.run (q90.run (q103.run i))))))))) q107 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ (Rep.reidx q57 q68) q81) q90) q103) :); have q109 := (Rep.reidx (@Rep.reidx _ q11 _ _ _ (@Rep.reidx _ q11 _ _ _ (@Rep.reidx _ q11 _ _ _ (Rep.reidx q48 q55) q68) q81) q90) q103 :);
        have q110 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q31.run (q42.run (q55.run (q68.run (q81.run (q90.run (q103.run i))))))))) q108 q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q17 (q31.run (q42.run (q55.run (q68.run (q81.run (q90.run (q103.run i)))))))) q110 (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 _
        (@Rep.reidx _ q19 _ q20 _ q75 q81) q90) q103) :); have q112 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q111 :); have q148 := (fun (q113 : Reidx q103.stage) (q114 : (i : ShelfModel.Sample) → Atlas.Chip
        (q17 (q31.run (q42.run (q55.run (q68.run (q81.run (q90.run (q103.run (q113.run i)))))))) (q5 (q16.run (q31.run (q42.run (q55.run (q68.run (q81.run (q90.run (q103.run (q113.run i)))))))))))) (q115 : Rep q113.stage c q114) =>
        have q116 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run (q31.run (q42.run (q55.run (q68.run (q81.run (q90.run (q103.run (q113.run i)))))))))) (@Transfer.Prog.models_empty q113.stage)
        (@Rep.reidx _ q4 _ _ _ q105 q113) :); have q117 := (Rep.reidx (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx q58 q68) q81) q90) q103) q113 :); have q118 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q31.run (q42.run (q55.run (q68.run (q81.run (q90.run (q103.run (q113.run i)))))))))) q116 q117 :); have q119 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ (Rep.reidx q57 q68) q81) q90) q103) q113 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q31.run (q42.run (q55.run (q68.run (q81.run (q90.run (q103.run
        (q113.run i)))))))))) q118 q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q31.run (q42.run (q55.run (q68.run (q81.run (q90.run (q103.run (q113.run i)))))))))) q120
        (@Rep.reidx _ q11 _ _ _ q109 q113) :); have q122 := (Rep.reidx (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 _ q75 q81) q90) q103) q113 :); have q123 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q17 (q31.run (q42.run (q55.run (q68.run (q81.run (q90.run (q103.run (q113.run i))))))))) q121 q122 :); have q124 := (Rep.reidx (@Rep.reidx _ q23 _ I _
        (@Rep.reidx _ q23 _ I _ (@Rep.reidx _ q23 _ I _ (Rep.reidx q65 q68) q81) q90) q103) q113 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) q23 _ I _ (fun i => q21 (q31.run (q42.run (q55.run (q68.run (q81.run (q90.run
        (q103.run (q113.run i))))))))) q123 q124 :); have q126 := (Rep.reidx (@Rep.reidx _ q34 _ X _ (@Rep.reidx _ q34 _ X _ (@Rep.reidx _ q34 _ X q69 q70 q81) q90) q103) q113 :); have q127 := (Transfer.Prog.models_push _ (fun ρ =>
        Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 _ X _ (fun i => q69 (q81.run (q90.run (q103.run (q113.run i))))) q125 q126 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 _ Y _ (fun i =>
        q91 (q103.run (q113.run i))) q127 (@Rep.reidx _ q34 _ Y _ (@Rep.reidx _ q34 _ Y q91 q92 q103) q113) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (chip z p) _ c _ q114 q128 q115 :);
        have q130 := (Transfer.Prog.rep_read _ _ _ _ _ (@density._proof_1 qi1 z p I X Y c) _ q129 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (Transfer.Prog.read
        ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (chip z p) (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 q131 X) Y) c) q11 q132) _ (fun i => Atlas.len (q69 (q81.run (q90.run (q103.run (q113.run i))))) (q91 (q103.run (q113.run i))) (q114 i)) (@Transfer.Prog.models_empty q113.stage) q130 :);
        have q135 := (Rep.reidx (Rep.reidx (Rep.reidx q134 q90) q103) q113 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 _ W _ (fun i => q32 (q42.run (q55.run (q68.run (q81.run (q90.run
        (q103.run (q113.run i)))))))) q125 q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 _ Z _ (fun i => q43 (q55.run (q68.run (q81.run (q90.run (q103.run (q113.run i))))))) q136
        (@Rep.reidx _ q34 _ Z _ (@Rep.reidx _ q34 _ Z _ q100 q103) q113) :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (chip z p) _ c _ q114 q137 q115 :);
        have q139 := (Transfer.Prog.rep_read _ _ _ _ _ (@density._proof_1 qi1 z p I W Z c) _ q138 :); have q141 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (Transfer.Prog.read
        ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (chip z p) (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 q131 W) Z) c) q11 q140) _ (fun i => Atlas.len (q32 (q42.run (q55.run (q68.run (q81.run (q90.run (q103.run (q113.run i)))))))) (q43 (q55.run (q68.run (q81.run (q90.run (q103.run (q113.run i)))))))
        (q114 i)) q133 q139 :); have q142 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q141 :); have q146 := (fun (q143 : ShelfModel.Sample) => have q144 := (q56 (q68.run (q81.run (q90.run (q103.run (q113.run q143))))) :);
        (q0 _ _ _ _ q144 (q82 (q90.run (q103.run (q113.run q143)))) (q104 (q113.run q143)) (q114 q143) :) :); (Transfer.doneBase q113.stage _ (Transfer.finish _ _ q142 q146) :) :); (Transfer.discharge _ _ (chip z p) _ _ q112 q148 :) :);
        (Transfer.dischargeProof _ _ _ u _ q102 q149 :) :); (Transfer.discharge _ _ q34 _ _ q89 q150 :) :); (Transfer.dischargeProof _ _ _ l _ q80 q151 :) :); (Transfer.discharge _ _ q34 _ _ q67 q152 :) :);
        (Transfer.dischargeProof _ _ _ h _ q54 q153 :) :); (Transfer.discharge _ _ q34 _ _ q41 q154 :) :); (Transfer.discharge _ _ q34 _ _ q30 q155 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16.stage
        (Type 1) Type) q156 :) :); (Transfer.discharge _ _ q19 _ _ q15 q158 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q159 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q161 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q163 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q165 :)
      exact Transfer.doneClose _ _ q167); clear p I X Y Z mono W h l u c; intro capture p capture capture capture I W Z h X l Y u c)
  exact c.P.len_le (h c).1 (l c) (u c)

variable [fin : HFinite I]

lemma link_ground (h : z.sea ≤ X) (l : X ≤ Y) (k : Y ≤ X ⊔ z.earth) : z.Link X Y := by
  (suffices q0 : ∀ {I : Type} [fin : Finite I] (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) {X : Atlas.Land (capture_3 p) I}, Atlas.landLe
     (Atlas.sea (capture_3 p) I) X → ∀ {Y : Atlas.Land (capture_3 p) I}, Atlas.landLe X Y → Atlas.landLe Y (Atlas.landSup X (Atlas.earth (capture_3 p) I)) → Atlas.Link X Y from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q23 := atlases z
      let q34 := parcel z p I
      have q122 := fun (q1 : ShelfModel.Stage) => have q120 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q119 : (∀ (q5 : Reidx q1), (∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) → Transfer.Need q5.stage (Transfer.charge (Transfer.charge (Transfer.charge
                                                                             (Transfer.charge ShelfModel.Stage.first (std ℝ) z.bar) (std ℕ) z.n) (std Nat.Primes) p) (std StationField) z.k) (Link z X Y)) := (fun (q5 : Reidx q1)
        (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => let q7 := (q5.stage :); have q117 := (fun (q8 : ShelfModel.Sample → StationField) (q9 : Rep q7 z.k q8) => have q16 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ z.k _ q8 (@Transfer.Prog.models_empty q7) q9 :); have q115 := (fun (q10 : ShelfModel.Sample → Nat.Primes) (q11 : Rep q7 p q10) => have q113 := (fun (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q7 z.n q12) =>
        have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q12 q16 q13 :); have q111 := (fun (q14 : ShelfModel.Sample → ℝ) (q15 : Rep q7 z.bar q14) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ z.bar _ q14 q17 q15 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q18 :); have q110 := (fun (q20 : Reidx q7)
        (q21 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q8 (q20.run i)) p (q12 (q20.run i)) (q14 (q20.run i))) (q22 : Rep q20.stage (maps z) q21) => have q24 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ z.k _ (fun i => q8 (q20.run i)) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx q9 q20) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q10 (q20.run i)) q24
        (Rep.reidx q11 q20) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q12 (q20.run i)) q25 (Rep.reidx q13 q20) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _
        (fun i => q14 (q20.run i)) q26 (Rep.reidx q15 q20) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q23 _ (maps z) _ q21 q27 q22 :); have q29 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q20.run i))) q28 (Rep.reidx (Rep.reidx q3 q5) q20) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q29 :);
        have q109 := (fun (q31 : Reidx q20.stage) (q32 : (i : ShelfModel.Sample) → Atlas.Land (q21 (q31.run i) (q10 (q20.run (q31.run i)))) (q2 (q5.run (q20.run (q31.run i))))) (q33 : Rep q31.stage X q32) =>
        have q35 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q8 (q20.run (q31.run i))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q9 q20) q31) :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q10 (q20.run (q31.run i))) q35 (Rep.reidx (Rep.reidx q11 q20) q31) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q12 (q20.run (q31.run i))) q36 (Rep.reidx (Rep.reidx q13 q20) q31) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q14 (q20.run (q31.run i))) q37 (Rep.reidx
        (Rep.reidx q15 q20) q31) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q23 _ (maps z) _ (fun i => q21 (q31.run i)) q38 (@Rep.reidx _ q23 _ _ q21 q22 q31) :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q20.run (q31.run i)))) q39 (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q20) q31) :);
        have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@sea._proof_1 qi1 z p I) _ q40 :); have q42 := (@Transfer.Prog.models_push q31.stage
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q23 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) I) (sea z) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q8 (q20.run (q31.run i))⟩, q10 (q20.run (q31.run i))⟩, q12 (q20.run (q31.run i))⟩, q14 (q20.run
        (q31.run i))⟩, q21 (q31.run i)⟩, q2 (q5.run (q20.run (q31.run i)))⟩) (fun i => Atlas.sea (q21 (q31.run i) (q10 (q20.run (q31.run i)))) (q2 (q5.run (q20.run (q31.run i))))) q40 q41 :); have q43 := (Transfer.Prog.models_push _
        (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 _ X _ q32 q42 q33 :); have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.landLe ρ.1.2 ρ.2) _ _ q43 :); have q108 := (fun (q45 : Reidx q31.stage)
        (q46 : ∀ (i : ShelfModel.Sample), Atlas.landLe (Atlas.sea (q21 (q31.run (q45.run i)) (q10 (q20.run (q31.run (q45.run i))))) (q2 (q5.run (q20.run (q31.run (q45.run i)))))) (q32 (q45.run i))) => have q47 := (Rep.reidx (Rep.reidx
        (Rep.reidx q13 q20) q31) q45 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q8 (q20.run (q31.run (q45.run i)))) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx
        (Rep.reidx (Rep.reidx q9 q20) q31) q45) :); have q49 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q20) q31) q45 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q10 (q20.run (q31.run
        (q45.run i)))) q48 q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q12 (q20.run (q31.run (q45.run i)))) q50 q47 :); have q52 := (Rep.reidx (Rep.reidx (Rep.reidx q15 q20) q31) q45 :);
        have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q14 (q20.run (q31.run (q45.run i)))) q51 q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q23 _ (maps z) _ (fun i => q21 (q31.run (q45.run i))) q53 (@Rep.reidx _ q23 _ _ _ (@Rep.reidx _ q23 _ _ q21 q22 q31) q45) :); have q55 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q20) q31) q45 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q20.run (q31.run (q45.run i))))) q54 q55 :);
        have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q56 :); have q107 := (fun (q58 : Reidx q45.stage) (q59 : (i : ShelfModel.Sample) → Atlas.Land (q21 (q31.run (q45.run (q58.run i))) (q10
        (q20.run (q31.run (q45.run (q58.run i)))))) (q2 (q5.run (q20.run (q31.run (q45.run (q58.run i))))))) (q60 : Rep q58.stage Y q59) => have q61 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q20) q31) q45) q58 :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q8 (q20.run (q31.run (q45.run (q58.run i))))) (@Transfer.Prog.models_empty q58.stage) q61 :);
        have q63 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q10 (q20.run (q31.run (q45.run (q58.run i))))) q62 (Rep.reidx q49 q58) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ z.n _ (fun i => q12 (q20.run (q31.run (q45.run (q58.run i))))) q63 (Rep.reidx q47 q58) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q14 (q20.run (q31.run (q45.run
        (q58.run i))))) q64 (Rep.reidx q52 q58) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q23 _ (maps z) _ (fun i => q21 (q31.run (q45.run (q58.run i)))) q65
        (@Rep.reidx _ q23 _ _ _ (@Rep.reidx _ q23 _ _ _ (@Rep.reidx _ q23 _ _ q21 q22 q31) q45) q58) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q20.run (q31.run
        (q45.run (q58.run i)))))) q66 (@Rep.reidx _ _ _ I _ q55 q58) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 _ X _ (fun i => q32 (q45.run (q58.run i))) q67 (@Rep.reidx _ q34 _ X _
        (@Rep.reidx _ q34 _ X q32 q33 q45) q58) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 _ Y _ q59 q68 q60 :); have q70 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Atlas.landLe ρ.1.2 ρ.2) _ _ q69 :); have q106 := (fun (q71 : Reidx q58.stage) (q72 : ∀ (i : ShelfModel.Sample), Atlas.landLe (q32 (q45.run (q58.run (q71.run i)))) (q59 (q71.run i))) => have q73 := (Transfer.Prog.models_push _
        (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q8 (q20.run (q31.run (q45.run (q58.run (q71.run i)))))) (@Transfer.Prog.models_empty q71.stage) (@Rep.reidx _ _ _ _ _ q61 q71) :);
        have q74 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q10 (q20.run (q31.run (q45.run (q58.run (q71.run i)))))) q73 (Rep.reidx (Rep.reidx q49 q58) q71) :); have q75 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q12 (q20.run (q31.run (q45.run (q58.run (q71.run i)))))) q74 (Rep.reidx (Rep.reidx q47 q58) q71) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q14
        (q20.run (q31.run (q45.run (q58.run (q71.run i)))))) q75 (@Rep.reidx _ _ _ _ _ (Rep.reidx q52 q58) q71) :); have q77 := (Rep.reidx (@Rep.reidx _ q23 _ _ _ (@Rep.reidx _ q23 _ _ _ (@Rep.reidx _ q23 _ _ q21 q22 q31) q45) q58) q71 :);
        have q78 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q23 _ (maps z) _ (fun i => q21 (q31.run (q45.run (q58.run (q71.run i))))) q76 q77 :); have q79 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q20.run (q31.run (q45.run (q58.run (q71.run i))))))) q78 (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q55 q58) q71) :); have q80 := (Transfer.Prog.models_push _
        (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 _ Y _ (fun i => q59 (q71.run i)) q79 (@Rep.reidx _ q34 _ Y q59 q60 q71) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 _ X _ (fun i =>
        q32 (q45.run (q58.run (q71.run i)))) q79 (@Rep.reidx _ q34 _ X _ (@Rep.reidx _ q34 _ X _ (@Rep.reidx _ q34 _ X q32 q33 q45) q58) q71) :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (@earth._proof_1 qi1 z p I) _ q79 :);
        have q83 := (@Transfer.Prog.models_push q71.stage ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 (Transfer.Prog.push
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q23 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) I) X) (earth z) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q8 (q20.run (q31.run (q45.run (q58.run (q71.run i)))))⟩, q10 (q20.run (q31.run (q45.run (q58.run
        (q71.run i)))))⟩, q12 (q20.run (q31.run (q45.run (q58.run (q71.run i)))))⟩, q14 (q20.run (q31.run (q45.run (q58.run (q71.run i)))))⟩, q21 (q31.run (q45.run (q58.run (q71.run i))))⟩, q2 (q5.run (q20.run (q31.run (q45.run (q58.run
        (q71.run i))))))⟩, q32 (q45.run (q58.run (q71.run i)))⟩) (fun i => Atlas.earth (q21 (q31.run (q45.run (q58.run (q71.run i)))) (q10 (q20.run (q31.run (q45.run (q58.run (q71.run i))))))) (q2 (q5.run (q20.run (q31.run (q45.run (q58.run
        (q71.run i)))))))) q81 q82 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxLand._proof_1 qi1 z p I X (earth z)) _ q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 _
        (X ⊔ earth z) _ (fun i => Atlas.landSup (q32 (q45.run (q58.run (q71.run i)))) (Atlas.earth (q21 (q31.run (q45.run (q58.run (q71.run i)))) (q10 (q20.run (q31.run (q45.run (q58.run (q71.run i))))))) (q2 (q5.run (q20.run (q31.run
        (q45.run (q58.run (q71.run i))))))))) q80 q84 :); have q86 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.landLe ρ.1.2 ρ.2) _ _ q85 :); have q105 := (fun (q87 : Reidx q71.stage) (q88 : ∀ (i : ShelfModel.Sample), Atlas.landLe (q59
        (q71.run (q87.run i))) (Atlas.landSup (q32 (q45.run (q58.run (q71.run (q87.run i))))) (Atlas.earth (q21 (q31.run (q45.run (q58.run (q71.run (q87.run i))))) (q10 (q20.run (q31.run (q45.run (q58.run (q71.run (q87.run i)))))))) (q2
        (q5.run (q20.run (q31.run (q45.run (q58.run (q71.run (q87.run i))))))))))) => have q89 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q8 (q20.run (q31.run (q45.run (q58.run (q71.run
        (q87.run i))))))) (@Transfer.Prog.models_empty q87.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q61 q71) q87) :); have q90 := (Rep.reidx (Rep.reidx (Rep.reidx q49 q58) q71) q87 :); have q91 := (Transfer.Prog.models_push _
        (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q10 (q20.run (q31.run (q45.run (q58.run (q71.run (q87.run i))))))) q89 q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q12 (q20.run (q31.run
        (q45.run (q58.run (q71.run (q87.run i))))))) q91 (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q47 q58) q71) q87) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q14 (q20.run (q31.run (q45.run
        (q58.run (q71.run (q87.run i))))))) q92 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q52 q58) q71) q87) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q23 _
        (maps z) _ (fun i => q21 (q31.run (q45.run (q58.run (q71.run (q87.run i)))))) q93 (@Rep.reidx _ q23 _ _ _ q77 q87) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run
        (q20.run (q31.run (q45.run (q58.run (q71.run (q87.run i)))))))) q94 (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q55 q58) q71) q87) :); have q96 := (Rep.reidx (@Rep.reidx _ q34 _ X _ (@Rep.reidx _ q34 _ X _
        (@Rep.reidx _ q34 _ X q32 q33 q45) q58) q71) q87 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 _ X _ (fun i => q32 (q45.run (q58.run (q71.run (q87.run i))))) q95 q96 :);
        have q98 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 _ Y _ (fun i => q59 (q71.run (q87.run i))) q97 (@Rep.reidx _ q34 _ Y _ (@Rep.reidx _ q34 _ Y q59 q60 q71) q87) :);
        have q99 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.Link ρ.1.2 ρ.2) _ _ q98 :); have q103 := (fun (q100 : ShelfModel.Sample) => have q101 := (q6 (q20.run (q31.run (q45.run (q58.run (q71.run (q87.run q100)))))) :);
        (@q0 _ q101 _ _ _ _ _ _ (q46 (q58.run (q71.run (q87.run q100)))) _ (q72 (q87.run q100)) (q88 q100) :) :); (Transfer.doneBase q87.stage _ (Transfer.finish (Link z X Y) _ q99 q103) :) :);
        (Transfer.dischargeProof _ _ _ k _ q86 q105 :) :); (Transfer.dischargeProof _ _ _ l _ q70 q106 :) :); (Transfer.discharge _ _ q34 _ _ q57 q107 :) :); (Transfer.dischargeProof _ _ _ h _ q44 q108 :) :);
        (Transfer.discharge _ _ q34 _ _ q30 q109 :) :); (Transfer.discharge _ _ q23 _ _ q19 q110 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type ℝ) q111 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q7 Type ℕ) q113 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type Nat.Primes) q115 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type 1) StationField) q117 :) :);
        (Transfer.dischargeProof _ _ _ fin _ q4 q119 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q120 :)
      exact Transfer.doneClose _ _ q122); clear p I X Y fin link_ground h l k; intro I fin capture p capture capture capture X h Y l k); let := fin
  intro c
  refine linked_of_le (l c) (rix_ne_zero ?_ le_rfl (k c))
  change rix (X c) (X c ⊔ _) ≠ 0
  rw [rix_sup]
  exact rix_ne_zero ((c.P.crate_link ..).lanes I).1 (h c) le_rfl


lemma link_rect : z.Link (p := p) (I := I) z.sea z.earth :=
  link_ground le_rfl Land.sea_earth le_sup_right

lemma vol_le (h : z.sea ≤ X) (k : Y ≤ X ⊔ z.earth) :
    z.vol X Y ≤ z.vol (I := I) (p := p) z.sea z.earth :=
  ((link_ground h le_sup_left le_rfl).mono le_rfl k).trans <|
    (z.vol_sup ..).le.trans (link_rect.mono h le_rfl)

lemma mod_vol (hp : z.Has p) (mi : z.G.Mod (z.multiple I))
    (h : z.sea ≤ X) (k : Y ≤ X ⊔ z.earth) : z.G.Mod (z.vol X Y) := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := z.toSettings
   let q3 := vol z X Y
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q2.bar q6) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
   have q8 := Tropic.Step.cmp_link q5 (Scale.v q2.r) q2.bar q6 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q7)
   have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q11 := 2 * q2.bar
   let q12 := q11 * (multiple z I * wideMaster z)
   have q13 := Tropic.Op.subRow q5 q3 (vol z (p := p) (I := I) (sea z) (earth z))
   let q14 := Scale.v q2.G
   let q15 := @Tropic.Basis.mk q5 (nat_lit 27) (@Tropic.fork q5 (nat_lit 6) (@Tropic.fork q5 (nat_lit 2) (@Tropic.fork q5 (nat_lit 0) (fun h => q6) (@Tropic.fork q5 (nat_lit 1) (fun h => q3) (fun (x24 : ℕ) => @HSub.hSub (Obj.El (fixed ℝ))
     (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@vol _ z p I (sea z) (earth z)) q12))) (@Tropic.fork q5 (nat_lit 4) (@Tropic.fork q5 (nat_lit 3) (fun (x24 : ℕ) => @Tropic.Op.sub q5 q3 (@vol _ z p I (sea z) (earth z))) (fun (x24 : ℕ) =>
     @vol _ z p I (sea z) (earth z))) (Tropic.fork q5 5 (fun h => q12) fun h => q11))) (Tropic.fork q5 10 (Tropic.fork q5 8 (Tropic.fork q5 7 (fun h => q2.bar) fun h => q2.bar ^ 2) (Tropic.fork q5 9 (fun h => multiple z I) fun h =>
     multiple z I * wideMaster z)) (Tropic.fork q5 12 (Tropic.fork q5 11 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5 (Scale.v q2.h)) (Tropic.fork q5 13 (fun h => q14) fun h => Tropic.Step.cost q5 q14))))
   have q16 := Tropic.spot_intro q5 q15 3 (Tropic.Op.sub q5 q3 (vol z (p := p) (I := I) (sea z) (earth z))) 27 rfl rfl
   have q17 := Tropic.spot_intro q5 q15 4 (vol z (p := p) (I := I) (sea z) (earth z)) 27 rfl rfl
   have q18 := Tropic.Lin.radd _ _ _ _ q16 _ _ q17 _ _ (Tropic.spot_intro q5 q15 1 q3 27 rfl rfl) q13
   have q19 := Tropic.Op.subRow q5 (vol z (p := p) (I := I) (sea z) (earth z)) q12
   have q20 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q15 2 _ 27 rfl rfl) _ _ (Tropic.spot_intro q5 q15 5 q12 27 rfl rfl) _ _ q17 q19
   have q21 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q20)
   have q22 := Tropic.Op.leSub q5 q3 (vol z (p := p) (I := I) (sea z) (earth z))
   have q23 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q3 (vol z (p := p) (I := I) (sea z) (earth z)))) q22 (@vol_le qi1 _ _ _ _ _ fin h k)
   have q24 := Tropic.Lin.plus _ _ _ _ _ q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q16 q23)
   have q26 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q15 0 q6 27 rfl rfl)
   let q27 := Tropic.Mag.join q5 (Tropic.Mag.join q5 q14 (Scale.v q2.r)) (Scale.v q2.h)
   have q28 := Tropic.Mag.ofUnit _ _ q27 _ (Tropic.Mag.negUnit _ _ _ q26)
   have q29 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q28 3) _ (@Tropic.Mag.ofUnit q5 q15 q27 _ (@Tropic.Mag.ofPow q5 q15 _ _ (@Tropic.spot_intro q5 q15 7 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 8 _ 27 rfl rfl) 2 rfl
     (Tropic.Step.cmp_z _ _ _ _ q7)))
   have q30 := Tropic.spot_intro q5 q15 9 (multiple z I) 27 rfl rfl
   have q31 := Tropic.spot_intro q5 q15 8 (q2.bar ^ 2 :) 27 rfl rfl
   have q32 := Tropic.spot_intro q5 q15 10 (multiple z I * wideMaster z) 27 rfl rfl
   let q35 := Tropic.Step.two q5
   have q45 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q5 q27 _ _ (@Tropic.Mag.rootMark q5 q27))
   have q47 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q5 q27 _ _ (@Tropic.Mag.rootMark q5 q27))
   have q48 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 7 q2.bar 27 rfl rfl) _ _ (Tropic.spot_intro q5 q15 0 q6 27 rfl rfl) (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q7) q47
   have q52 := Tropic.Op.scaleMul q5 2 q2.bar q11 1 2 rfl (Tropic.Op.castRow q5 2)
   have q53 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q15 6 q11 27 rfl rfl) _ _ (Tropic.spot_intro q5 q15 7 q2.bar 27 rfl rfl) _ _ q52
   have q54 := Tropic.Lin.ofZero _ _ false q11 _ (Tropic.Lin.rzNeg _ _ _ q53)
   have q67 := Tropic.spot_intro q5 q15 11 (Scale.v q2.h) 27 rfl rfl
   have q68 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q15 12 _ 27 rfl rfl) (@Tropic.Mag.rightMark q5 q27 _ _ (@Tropic.Mag.rootMark q5 q27))
   have q69 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.r) (Scale.v q2.h) q6) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
   have q70 := Tropic.Mag.weak _ _ _ q35 _ _ q67 _ _ (@Tropic.spot_intro q5 q15 12 _ 27 rfl rfl) (Tropic.Step.cost_lb q5 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q69) (Tropic.Mag.twoMark q5 q27)
   have q71 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q27 _ q26) _ (Tropic.Mag.plus _ _ _ _ q68 _ q70)
   have q72 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q6 27 rfl rfl) _ _ q67 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))) q8 _ q71 (@Tropic.checked q5 q15 _ 27 rfl rfl)
   have q73 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q15 14 _ 27 rfl rfl) q45
   have q74 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.h) q14 q6) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
   have q75 := Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q5 q15 13 q14 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 14 _ 27 rfl rfl) (Tropic.Step.cost_lb q5 q14) (Tropic.Step.cmp_z _ _ _ _ q74) (Tropic.Mag.twoMark q5 q27)
   have q76 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q27 _ q26) _ (Tropic.Mag.plus _ _ _ _ q73 _ q75)
   have q77 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q6 27 rfl rfl) _ _ (Tropic.spot_intro q5 q15 13 q14 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))) q8 _ q76
     (@Tropic.checked q5 q15 _ 27 rfl rfl)
   have q89 := Tropic.spot_intro q5 q15 2 (vol z (p := p) (I := I) (sea z) (earth z) - q12) 27 rfl rfl
   have q90 := @Iff.mp _ (¬Tropic.Cmp q5 q14 q6 (vol z (p := p) (I := I) (sea z) (earth z) - q12)) (@Iff.refl _) (@vol_all qi1 _ _ _ fin hp mi)
   have q93 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))))) 27 rfl rfl
   have q95 := fun (q1 : ¬Scale.Mod q2.G q3) => have q79 := (fun (q25 : Tropic.Promo q5 true q3 q12) => have q37 := (fun (q33 : Tropic.Good q5 false false (multiple z I * wideMaster z)) => have q34 := (Tropic.Step.prod_right q5 q11
     (multiple z I * wideMaster z) q12 rfl q33 :); (Tropic.Step.cmp_link _ q35 _ _ (Tropic.Step.promo_cmp _ _ _ _ q25) (Tropic.Step.cmp_z q5 q14 q3 q6 q1) q34 :) :); have q38 := (Tropic.Mag.ofMul _ _ _ _ q30 _ _ q31 _ _ q32 rfl q37 :);
     have q39 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q27 _ q38) _ (@Tropic.Mag.ofUnit q5 q15 q27 _ (@Tropic.Mag.ofMul q5 q15 q11 _ (@Tropic.spot_intro q5 q15 6 q11 27 rfl rfl) _ _ q32 q12 _
     (Tropic.spot_intro q5 q15 5 q12 27 rfl rfl) rfl (@Tropic.Step.cmp_link q5 q35 q3 q12 (Tropic.Step.promo_cmp _ _ _ _ q25) (Tropic.Step.cmp_z q5 q14 q3 q6 q1)))) :); have q44 := (fun (q40 : Tropic.Good q5 false false (multiple z I)) =>
     have q41 := (Tropic.Step.prod_left q5 (multiple z I) (q2.bar ^ 2 :) (multiple z I * wideMaster z) rfl q40 :); have q42 := (Tropic.Step.prod_right q5 q11 (multiple z I * wideMaster z) q12 rfl q41 :); (Tropic.Step.cmp_link _ q35 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q25) (Tropic.Step.cmp_z q5 q14 q3 q6 q1) q42 :) :); have q46 := (Tropic.Mag.weak _ _ _ _ _ _ q30 _ _ (Tropic.spot_intro q5 q15 0 q6 27 rfl rfl) mi q44 q45 :); have q49 := (Tropic.Mag.plus _ _ _ _ q46 _
     (Tropic.Mag.times _ _ _ _ q48 3) :); have q50 := (Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q5 q15 1 q3 27 rfl rfl) _ _ (Tropic.spot_intro q5 q15 5 q12 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q25)
     (Tropic.Step.cmp_z q5 q14 q3 q6 q1) (Tropic.Mag.twoMark q5 q27) :); have q60 := (fun (q57 : Tropic.Good q5 false false q11) => have q58 := (Tropic.Step.prod_left q5 q11 (multiple z I * wideMaster z) q12 rfl q57 :);
     (Tropic.Step.cmp_link _ q35 _ _ (Tropic.Step.promo_cmp _ _ _ _ q25) (Tropic.Step.cmp_z q5 q14 q3 q6 q1) q58 :) :); have q62 := (fun (q51 : ¬Tropic.Cmp q5 q35 q11 q2.bar) => have q55 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q5 q15 7 q2.bar 27 rfl rfl) q51 :); have q56 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) q55 2 :); (Tropic.Lin.finish q5 q15 false q11 true (Tropic.Pack.spot (Nat.pow 27 6))
     (Tropic.spot_intro q5 q15 6 q11 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 7)) 2))))
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) 2)) (Tropic.Lin.plus _ _ _ _ _ q54 _ q56) 0 (@Tropic.checked q5 q15 _ 27 rfl rfl) q60 :) :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q15 6 q11 27 rfl rfl) _ _ (Tropic.spot_intro q5 q15 7 q2.bar 27 rfl rfl) (Classical.byContradiction q62) q60 (Tropic.Mag.twoMark q5 q27) :); have q64 := (Tropic.Mag.plus _ _ _ _ q49 _
     (Tropic.Mag.plus _ _ _ _ q50 _ q63) :); have q65 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q29 _ q39) _ q64 :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q6 27 rfl rfl) _ _
     (Tropic.spot_intro q5 q15 1 q3 27 rfl rfl) q1 q8 _ q65 (@Tropic.checked q5 q15 _ 27 rfl rfl) :); have q78 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q66 q72) q77 :); (Tropic.Mag.finish _ _ q78 :) :);
     have q80 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q15 5 q12 27 rfl rfl) q79 :); have q84 := (fun (q82 : Tropic.Good q5 true true q3) => have q83 := (Tropic.Step.sign_zero q5 q3 (@vol_nonneg qi1 z p I X Y) q82 :);
     (Tropic.Step.cmp_z q5 q14 q3 q6 q1 q83 :) :); have q86 := (fun (q9 : ¬Tropic.Promo q5 true q3 (vol z (p := p) (I := I) (sea z) (earth z) - q12)) => have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 5))) q80 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))) (@Tropic.Lin.ofNotPromo q5 q15 q3 _ _ _ (@Tropic.spot_intro q5 q15 2 _ 27 rfl rfl) q9) :); (Tropic.Lin.finish q5 q15 true q3 true (Tropic.Pack.spot
     (Nat.pow 27 1)) (@Tropic.spot_intro q5 _ 1 q3 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q81) 0 (@Tropic.checked q5 q15 _ 27 rfl rfl) q84 :) :);
     have q87 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q86) :); have q88 := (Tropic.Step.cmp_link _ q35 _ _ q87 (Tropic.Step.cmp_z q5 q14 q3 q6 q1) :); have q91 := (Tropic.Mag.strong _ _ q14 _ _ _ q89 _ _
     (Tropic.spot_intro q5 q15 0 q6 27 rfl rfl) q90 q88 :); have q92 := (Tropic.Mag.plus _ _ _ _ q91 _ (@Tropic.Mag.weak q5 q15 q14 q35 q3 _ (Tropic.spot_intro q5 q15 1 q3 27 rfl rfl) _ _ q89 q87 (Tropic.Step.cmp_z q5 q14 q3 q6 q1)
     (@Tropic.Mag.twoMark q5 q14)) :); have q94 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q6 27 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q3 27 rfl rfl) q1 q8 _ q92 q93 :); (Tropic.Mag.finish _ _ q94 :)
   exact Classical.byContradiction q95)

omit [HFinite I] in
lemma vol_trim (l : X ≤ Y) (k : Y ≤ X ⊔ z.earth) :
    z.vol (X ⊓ z.earth) (Y ⊓ z.earth) = z.vol X Y := by
  rw [← inf_of_le_left l, inf_assoc, z.vol_inf, ← z.vol_sup X, inf_of_le_left l,
    inf_comm Y _, ← sup_inf_assoc_of_le _ l, inf_of_le_right k]

end Params
end OAI.NumberTheory.RankCircuits.Square
