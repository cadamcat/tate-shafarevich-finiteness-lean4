-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Gust
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Rack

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

variable {A} {I : Type}

@[reducible] def pointLe (c : A.Chip) (X Y : A.Land I) := X c ≤ Y c

variable (c : A.Chip)

lemma inf_apply (X Y : A.Land I) :
    landInf X Y c = X c ⊓ Y c := rfl
lemma sup_apply (X Y : A.Land I) :
    landSup X Y c = X c ⊔ Y c := rfl

lemma send_apply (r : A.Rod I I) (X) :
    Rod.send r X c = (X c).map (r c) := rfl
lemma pull_apply (r : A.Rod I I) (X) :
    Rod.pull r X c = (X c).comap (r c) := rfl
lemma wind_apply (a : A.Wind) :
    a.pen (I := I) c = (a c : c.P.F) • LinearMap.id := rfl
lemma mul_apply (a b : A.Wind) :
    Wind.mul a b c = a c * b c := rfl
lemma inv_apply (a : A.Wind) :
    Wind.inv a c = (a c)⁻¹ := rfl

-- Use dsimp? unfold gust strips pen.blow even function head.

end Atlas
end


namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

variable {z} {K L M N : z.soil p}

set_option maxHeartbeats 4000000 in
def pointLe (c : z.Cell p) (K L : z.soil p) :=
  Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2)
    (delta% ρ.2))) × Type) × Atlas.Chip ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2))) × Atlas.Land ((delta% (delta% (delta% ρ.1).1).2)
    (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) (delta% (delta% ρ.1).2)) × Atlas.Land ((delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2))
    (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Atlas.pointLe (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
    ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) × Type) × Atlas.Chip
    ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2))) × Atlas.Land ((delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) (delta% (delta% ρ.1).2)) (fun ρ =>
    Atlas.Land ((delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2)) (delta% (delta% (delta% ρ.1).1).2)) (parcel z p z.L) (Transfer.Prog.push
    ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) × Type) × Atlas.Chip
    ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2))) (fun ρ => Atlas.Land ((delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) (delta% (delta% ρ.1).2))
    (parcel z p z.L) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2)
    (delta% ρ.2))) × Type) (fun ρ => Atlas.Chip ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2))) (chip z p) (Transfer.Prog.push
    ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2)) (atlases z)
    (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
    ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) (delta% z.toSettings.9)) (delta% z.toSettings.6))
    (maps z)) (delta% z.toSettings.12)) c) K) L)

scoped notation:50 K:51 " ≤ₗ[" c "] " L:51 => pointLe c K L

lemma pointwise : K ≤ L ↔ ∀ c, K ≤ₗ[c] L := by (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2)
                                                  (capture_4 : Type) {K L : Atlas.Land (capture_3 p) capture_4}, Atlas.landLe K L ↔ ∀ (c : Atlas.Chip (capture_3 p)), Atlas.pointLe c K L from (by
                                                   set_option backward.isDefEq.respectTransparency false in
                                                   rename_i qi1
                                                   let q19 := z.L
                                                   let q30 := parcel z p q19
                                                   have q89 := fun (q1 : ShelfModel.Stage) => have q87 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                                     (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q85 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q83 := (fun
                                                     (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q10 q7 :); have q81 := (fun (q8 : ShelfModel.Sample → ℝ)
                                                     (q9 : Rep q1 z.bar q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                     (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q12 :); have q80 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q14.run i)) p (q6 (q14.run i))
                                                     (q8 (q14.run i))) (q16 : Rep q14.stage (maps z) q15) => have q20 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run i))
                                                     (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run i)) q20
                                                     (Rep.reidx q5 q14) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run i)) q21 (Rep.reidx q7 q14) :);
                                                     have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run i)) q22 (Rep.reidx q9 q14) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q15 q23 q16 :); have q78 := (fun (q17 : ShelfModel.Sample → Type) (q18 : Rep q14.stage q19 q17) =>
                                                     have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q19 _ q17 q24 q18 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land
                                                     (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q25 :); have q77 := (fun (q27 : Reidx q14.stage) (q28 : (i : ShelfModel.Sample) → Atlas.Land (q15 (q27.run i) (q4 (q14.run (q27.run i)))) (q17 (q27.run i)))
                                                     (q29 : Rep q27.stage K q28) => have q31 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q27.run i)))
                                                     (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx q3 q14) q27) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run
                                                     (q27.run i))) q31 (Rep.reidx (Rep.reidx q5 q14) q27) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q27.run i))) q32 (Rep.reidx
                                                     (Rep.reidx q7 q14) q27) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q27.run i))) q33 (Rep.reidx (Rep.reidx q9 q14) q27) :);
                                                     have q35 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q15 (q27.run i)) q34
                                                     (@Rep.reidx _ _ _ _ q15 q16 q27) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q19 _ (fun i => q17 (q27.run i)) q35 (Rep.reidx q18 q27) :);
                                                     have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q36 :); have q76 := (fun (q38 : Reidx q27.stage) (q39 : (i : ShelfModel.Sample) → Atlas.Land
                                                     (q15 (q27.run (q38.run i)) (q4 (q14.run (q27.run (q38.run i))))) (q17 (q27.run (q38.run i)))) (q40 : Rep q38.stage L q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q27.run (q38.run i)))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q27) q38) :);
                                                     have q42 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q27.run (q38.run i)))) q41 (Rep.reidx (Rep.reidx (Rep.reidx q5 q14) q27) q38) :);
                                                     have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q27.run (q38.run i)))) q42 (Rep.reidx (Rep.reidx (Rep.reidx q7 q14) q27) q38) :);
                                                     have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q27.run (q38.run i)))) q43 (Rep.reidx (Rep.reidx (Rep.reidx q9 q14) q27) q38) :);
                                                     have q45 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q15 (q27.run (q38.run i))) q44 (@Rep.reidx _ _ _ _ _
                                                     (@Rep.reidx _ _ _ _ q15 q16 q27) q38) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q19 _ (fun i => q17 (q27.run (q38.run i))) q45 (Rep.reidx
                                                     (Rep.reidx q18 q27) q38) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q30 _ K _ (fun i => q28 (q38.run i)) q46
                                                     (@Rep.reidx _ q30 _ K q28 q29 q38) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q30 _ L _ q39 q47 q40 :);
                                                     have q49 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.landLe ρ.1.2 ρ.2) _ _ q48 :); have q69 := (fun (q50 : Cell z p) (q51 : Reidx q38.stage)
                                                     (q52 : (i : ShelfModel.Sample) → Atlas.Chip (q15 (q27.run (q38.run (q51.run i))) (q4 (q14.run (q27.run (q38.run (q51.run i))))))) (q53 : Rep q51.stage q50 q52) => have q54 := (Rep.reidx
                                                     (Rep.reidx (Rep.reidx (Rep.reidx q7 q14) q27) q38) q51 :); have q55 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q14) q27) q38) q51 :); have q56 := (Rep.reidx (Rep.reidx (Rep.reidx
                                                     (Rep.reidx q3 q14) q27) q38) q51 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q27.run (q38.run (q51.run i)))))
                                                     (@Transfer.Prog.models_empty q51.stage) q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q27.run (q38.run
                                                     (q51.run i))))) q57 q55 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q27.run (q38.run (q51.run i))))) q58 q54 :);
                                                     have q60 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q14) q27) q38) q51 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q27.run
                                                     (q38.run (q51.run i))))) q59 q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q15 (q27.run
                                                     (q38.run (q51.run i)))) q61 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q15 q16 q27) q38) q51) :); have q63 := (Rep.reidx (Rep.reidx (Rep.reidx q18 q27) q38) q51 :);
                                                     have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q17 (q27.run (q38.run (q51.run i)))) q62 q63 :);
                                                     have q65 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (chip z p) _ q50 _ q52 q64 q53 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land
                                                     (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q30 _ K _ (fun i => q28 (q38.run (q51.run i))) q65 (@Rep.reidx _ q30 _ K _ (@Rep.reidx _ q30 _ K q28 q29 q38) q51) :);
                                                     have q67 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2) q30 _ L _ (fun i => q39 (q51.run i)) q66 (@Rep.reidx _ q30 _ L q39 q40 q51) :);
                                                     (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.pointLe ρ.1.1.2 ρ.1.2 ρ.2) _ _ q67 :) :); have q70 := (@Transfer.tr_all q38.stage (chip z p) (fun i => Atlas.Chip (q15 (q27.run (q38.run i))
                                                     (q4 (q14.run (q27.run (q38.run i)))))) (fun c => pointLe c K L) (fun i c => Atlas.pointLe c (q28 (q38.run i)) (q39 i)) (@Transfer.Prog.rep_readType _ _ _ _ _ q45) q69 :);
                                                     have q74 : (∀ (q71 : ShelfModel.Sample), Atlas.landLe (q28 (q38.run q71)) (q39 q71) ↔ ∀ (c : Atlas.Chip (q15 (q27.run (q38.run q71)) (q4 (q14.run (q27.run
                                                       (q38.run q71)))))), Atlas.pointLe c (q28 (q38.run q71)) (q39 q71)) := (fun (q71 : ShelfModel.Sample) => let q72 := (q14.run (q27.run (q38.run q71)) :); (@q0 (q2 q72) (q4 q72) (q6 q72)
                                                     (q8 q72) (q15 (q27.run (q38.run q71))) (q17 (q27.run (q38.run q71))) (q28 (q38.run q71)) (q39 q71) :) :); have q75 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q49 q70) q74 :);
                                                     (Transfer.doneBase q38.stage _ q75 :) :); (Transfer.discharge _ _ q30 _ _ q37 q76 :) :); (Transfer.discharge _ _ q30 _ _ q26 q77 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                     (@Transfer.tr_std q14.stage (Type 1) Type) q78 :) :); (Transfer.discharge _ _ (atlases z) _ _ q13 q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q81 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q85 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q87 :)
                                                   exact Transfer.doneClose _ _ q89); clear p K L pointwise; intro capture p capture capture capture capture K L); rfl

lemma point_mem (c : z.Cell p) : K ≤ₗ[c] L ↔ ∀ x : z.yarn c, x ∈ₗ K → x ∈ₗ L := by
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) (capture_4 : Type) (c : Atlas.Chip
     (capture_3 p)) {K L : Atlas.Land (capture_3 p) capture_4}, Atlas.pointLe c K L ↔ ∀ (x : Atlas.Chip.Vec c capture_4), Atlas.landHas K x → Atlas.landHas L x from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q17 := atlases z
      let q20 := z.L
      let q40 := parcel z p q20
      have q110 := fun (q1 : ShelfModel.Stage) => have q108 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q106 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q104 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q11 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q10 q7 :); have q102 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q8 q11 q9 :);
        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q12 :); have q101 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q14.run i)) p (q6
        (q14.run i)) (q8 (q14.run i))) (q16 : Rep q14.stage (maps z) q15) => have q21 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage)
        (Rep.reidx q3 q14) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run i)) q21 (Rep.reidx q5 q14) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q6 (q14.run i)) q22 (Rep.reidx q7 q14) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run i)) q23 (Rep.reidx q9 q14) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ q15 q24 q16 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q25 :); have q99 := (fun (q18 : ShelfModel.Sample → Type)
        (q19 : Rep q14.stage q20 q18) => have q98 := (fun (q27 : Reidx q14.stage) (q28 : (i : ShelfModel.Sample) → Atlas.Chip (q15 (q27.run i) (q4 (q14.run (q27.run i))))) (q29 : Rep q27.stage c q28) =>
        have q30 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q27.run i))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx q3 q14) q27) :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q27.run i))) q30 (Rep.reidx (Rep.reidx q5 q14) q27) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q6 (q14.run (q27.run i))) q31 (Rep.reidx (Rep.reidx q7 q14) q27) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q27.run i))) q32 (Rep.reidx (Rep.reidx q9 q14) q27) :);
        have q34 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ (fun i => q15 (q27.run i)) q33 (@Rep.reidx _ q17 _ _ q15 q16 q27) :); have q35 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ (fun i => q18 (q27.run i)) q34 (Rep.reidx q19 q27) :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q35 :); have q97 := (fun
        (q37 : Reidx q27.stage) (q38 : (i : ShelfModel.Sample) → Atlas.Land (q15 (q27.run (q37.run i)) (q4 (q14.run (q27.run (q37.run i))))) (q18 (q27.run (q37.run i)))) (q39 : Rep q37.stage K q38) =>
        have q41 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q27.run (q37.run i)))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q14) q27) q37) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q27.run (q37.run i)))) q41 (Rep.reidx (Rep.reidx (Rep.reidx q5 q14) q27) q37) :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q27.run (q37.run i)))) q42 (Rep.reidx (Rep.reidx (Rep.reidx q7 q14) q27) q37) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q27.run (q37.run i)))) q43 (Rep.reidx (Rep.reidx (Rep.reidx q9 q14) q27) q37) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _
        (maps z) _ (fun i => q15 (q27.run (q37.run i))) q44 (@Rep.reidx _ q17 _ _ _ (@Rep.reidx _ q17 _ _ q15 q16 q27) q37) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ (fun i => q18
        (q27.run (q37.run i))) q45 (Rep.reidx (Rep.reidx q19 q27) q37) :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q46 :); have q96 := (fun (q48 : Reidx q37.stage)
        (q49 : (i : ShelfModel.Sample) → Atlas.Land (q15 (q27.run (q37.run (q48.run i))) (q4 (q14.run (q27.run (q37.run (q48.run i)))))) (q18 (q27.run (q37.run (q48.run i))))) (q50 : Rep q48.stage L q49) => have q51 := (Rep.reidx (Rep.reidx
        (Rep.reidx (Rep.reidx q7 q14) q27) q37) q48 :); have q52 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q14) q27) q37) q48 :); have q53 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q27) q37) q48 :);
        have q54 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q27.run (q37.run (q48.run i))))) (@Transfer.Prog.models_empty q48.stage) q53 :);
        have q55 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q27.run (q37.run (q48.run i))))) q54 q52 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6
        (q14.run (q27.run (q37.run (q48.run i))))) q55 q51 :); have q57 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q14) q27) q37) q48 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run
        (q27.run (q37.run (q48.run i))))) q56 q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ (fun i => q15 (q27.run (q37.run (q48.run i)))) q58
        (@Rep.reidx _ q17 _ _ _ (@Rep.reidx _ q17 _ _ _ (@Rep.reidx _ q17 _ _ q15 q16 q27) q37) q48) :); have q60 := (Rep.reidx (Rep.reidx (Rep.reidx q19 q27) q37) q48 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ z.L _ (fun i => q18 (q27.run (q37.run (q48.run i)))) q59 q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (chip z p) _ c _ (fun i => q28 (q37.run
        (q48.run i))) q61 (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c q28 q29 q37) q48) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q40 _ K _ (fun i => q38 (q48.run i)) q62
        (@Rep.reidx _ q40 _ K q38 q39 q48) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2) q40 _ L _ q49 q63 q50 :); have q65 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Atlas.pointLe ρ.1.1.2 ρ.1.2 ρ.2) _ _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) (chip z p) _ c _ (fun i => q28 (q37.run (q48.run i))) q59 (@Rep.reidx _ _ _ c _
        (@Rep.reidx _ _ _ c q28 q29 q37) q48) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ (fun i => q18 (q27.run (q37.run (q48.run i)))) q66 q60 :);
        have q68 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.2) _ _ q67 :); have q88 := (fun (q69 : Obj.El (yarn z c)) (q70 : Reidx q48.stage) (q71 : (i : ShelfModel.Sample) → Atlas.Chip.Vec (q28 (q37.run (q48.run
        (q70.run i)))) (q18 (q27.run (q37.run (q48.run (q70.run i)))))) (q72 : Rep q70.stage q69 q71) => have q73 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q27.run (q37.run
        (q48.run (q70.run i)))))) (@Transfer.Prog.models_empty q70.stage) (@Rep.reidx _ _ _ _ _ q53 q70) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q27.run (q37.run (q48.run
        (q70.run i)))))) q73 (Rep.reidx q52 q70) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q27.run (q37.run (q48.run (q70.run i)))))) q74 (Rep.reidx q51 q70) :);
        have q76 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q27.run (q37.run (q48.run (q70.run i)))))) q75 (@Rep.reidx _ _ _ _ _ q57 q70) :); have q77 := (Rep.reidx (@Rep.reidx _ q17 _ _ _
        (@Rep.reidx _ q17 _ _ _ (@Rep.reidx _ q17 _ _ q15 q16 q27) q37) q48) q70 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ (fun i => q15 (q27.run (q37.run
        (q48.run (q70.run i))))) q76 q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ (fun i => q18 (q27.run (q37.run (q48.run (q70.run i))))) q78 (Rep.reidx q60 q70) :);
        have q80 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (chip z p) _ c _ (fun i => q28 (q37.run (q48.run (q70.run i)))) q79 (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c _
        (@Rep.reidx _ _ _ c q28 q29 q37) q48) q70) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q40 _ K _ (fun i => q38 (q48.run (q70.run i))) q80 (@Rep.reidx _ q40 _ K _
        (@Rep.reidx _ q40 _ K q38 q39 q48) q70) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.1.1.2) (vec z c q20) _ q69 _ q71 q81 q72 :); have q83 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Atlas.landHas ρ.1.2 ρ.2) _ _ q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q40 _ L _ (fun i => q49 (q70.run i)) q80 (@Rep.reidx _ q40 _ L q49 q50 q70) :);
        have q85 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.1.1.2) (vec z c q20) _ q69 _ q71 q84 q72 :); have q86 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.landHas ρ.1.2 ρ.2) _ _ q85 :); (Transfer.tr_arrow
        (Land.Holds K q69) (Land.Holds L q69) _ _ q83 q86 :) :); have q89 := (Transfer.tr_all (yarn z c) _ (fun x => Land.Holds K x → Land.Holds L x) (fun i x => Atlas.landHas (q38 (q48.run i)) x → Atlas.landHas (q49 i) x) q68 q88 :);
        have q94 : (∀ (q90 : ShelfModel.Sample), Atlas.pointLe (q28 (q37.run (q48.run q90))) (q38 (q48.run q90)) (q49 q90) ↔ ∀ (x : Atlas.Chip.Vec (q28 (q37.run (q48.run q90))) (q18 (q27.run (q37.run (q48.run q90))))), Atlas.landHas (q38
          (q48.run q90)) x → Atlas.landHas (q49 q90) x) := (fun (q90 : ShelfModel.Sample) => let q91 := (q27.run (q37.run (q48.run q90)) :); let q92 := (q14.run q91 :); (@q0 (q2 q92) (q4 q92) (q6 q92) (q8 q92) (q15 q91) (q18 q91) (q28
        (q37.run (q48.run q90))) (q38 (q48.run q90)) (q49 q90) :) :); have q95 := (Transfer.finish _ _ (Transfer.tr_iff (pointLe c K L) _ _ _ q65 q89) q94 :); (Transfer.doneBase q48.stage _ q95 :) :);
        (Transfer.discharge _ _ q40 _ _ q47 q96 :) :); (Transfer.discharge _ _ q40 _ _ q36 q97 :) :); (Transfer.discharge _ _ (chip z p) _ _ q26 q98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14.stage
        (Type 1) Type) q99 :) :); (Transfer.discharge _ _ q17 _ _ q13 q101 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q102 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q104 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q106 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q108 :)
      exact Transfer.doneClose _ _ q110); clear p K L point_mem c; intro capture p capture capture capture capture c K L); rfl

variable (z)

lemma crates_formula (j : ℕˢ) :
    (z.crates j : z.soil p) = z.ballast j ◃ z.earth ⊔ z.stroke 8 ◃ z.earth := by
  (suffices q0 : ∀ (fld : StationField), (@Kit fld.K _ (NF.kits._proof_1 ⟨PUnit.unit, fld⟩)) → ∀ (L : Type), ∀ (n : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) n) → ∀ (bar : ℝ) (hl : IsTotallyComplex fld.K) (hf : Finite L)
     (he : Nonempty L) (maps : (p : Nat.Primes) → Atlas fld p n bar) {p : Nat.Primes} (j : ℕ), let a₀ : Atlas fld p n bar := maps p; let this : IsTotallyComplex fld.K := hl; let this : Finite L := hf;
     let this : Fintype L := Fintype.ofFinite L; let this : Nonempty L := he; Atlas.crates (maps p) j L = Atlas.landSup (Atlas.Rod.send (Atlas.Wind.pen (Atlas.ballast (Nat.cast j))) (Atlas.earth (maps p) L)) (Atlas.Rod.send (Atlas.Wind.pen
     (Atlas.gust fun (c : Atlas.Chip (maps p)) => Nat.cast (nat_lit 8) * Atlas.Chip.beat c)) (Atlas.earth (maps p) L)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q13 := z.L
      let q78 : (Wind z p) := ballast z (hnatCast j)
      let q79 : (Land z p q13) := earth z
      have q80 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
      let q81 : (Wind z p) := stroke z 8
      have q82 := @instMaxLand._proof_1 qi1 z p q13 (Wind.blow q78 q79) (Wind.blow q81 q79)
      have q83 := @Rod.send._proof_1 qi1 z p q13 q13 (Wind.pen q78) q79
      let q91 := rods z p q13 q13
      let q96 := parcel z p q13
      have q99 := @Rod.send._proof_1 qi1 z p q13 q13 (Wind.pen q81) q79
      have q152 := fun (q1 : ShelfModel.Stage) => have q150 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q148 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q146 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Kit (q2 (q4.run (q6.run i))).K) (q8 : Rep q6.stage z.kit q7) => have q144 := (fun (q9 : Reidx q6.stage) (q10 : ∀ (i : ShelfModel.Sample), q7 (q9.run i) = q7
        (q9.run i)) => have q142 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q9.stage q13 q11) => have q140 := (fun (q14 : Reidx q9.stage) (q15 : ∀ (i : ShelfModel.Sample), q11 (q14.run i) = q11 (q14.run i)) =>
        have q29 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q9) q14 :); have q138 := (fun (q16 : ShelfModel.Sample → ℕ) (q17 : Rep q14.stage z.n q16) => have q136 := (fun (q18 : Reidx q14.stage)
        (q19 : ∀ (i : ShelfModel.Sample), q16 (q18.run i) = q16 (q18.run i)) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q18.stage) (@Transfer.tr_std q18.stage ℕ 0) :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run i)) q20 (Rep.reidx q17 q18) :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q21 :); have q134 := (fun
        (q23 : Reidx q18.stage) (q24 : ∀ (i : ShelfModel.Sample), 0 < q16 (q18.run (q23.run i))) => have q35 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q14) q18) q23 :); have q132 := (fun (q25 : ShelfModel.Sample → ℝ)
        (q26 : Rep q23.stage z.bar q25) => have q130 := (fun (q27 : Reidx q23.stage) (q28 : ∀ (i : ShelfModel.Sample), q25 (q27.run i) = q25 (q27.run i)) => have q30 := (Rep.reidx (Rep.reidx (Rep.reidx q29 q18) q23) q27 :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run (q27.run i)))))))) (@Transfer.Prog.models_empty q27.stage) q30 :);
        have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => IsTotallyComplex ρ.2.K) _ _ q31 :); have q43 := (Rep.reidx (Rep.reidx (Rep.reidx q17 q18) q23) q27 :); have q128 := (fun (q33 : Reidx q27.stage)
        (q34 : ∀ (i : ShelfModel.Sample), IsTotallyComplex (q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run (q27.run (q33.run i))))))))).K) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q13 _
        (fun i => q11 (q14.run (q18.run (q23.run (q27.run (q33.run i)))))) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx q35 q27) q33) :); have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q36 :);
        have q126 := (fun (q38 : Reidx q33.stage) (q39 : ∀ (i : ShelfModel.Sample), Finite (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run i)))))))) => have q46 := (Rep.reidx (Rep.reidx (Rep.reidx q26 q27) q33) q38 :);
        have q124 := (fun (q40 : Reidx q38.stage) (q41 : ∀ (i : ShelfModel.Sample), Nonempty (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run i))))))))) => have q42 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run i))))))))))) (@Transfer.Prog.models_empty q40.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ q30 q33) q38) q40) :); have q44 := (Rep.reidx (Rep.reidx (Rep.reidx q43 q33) q38) q40 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run (q23.run (q27.run
        (q33.run (q38.run (q40.run i))))))) q42 q44 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q25 (q27.run (q33.run (q38.run (q40.run i))))) q45 (Rep.reidx q46 q40) :);
        have q48 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q47 :); have q123 := (fun (q49 : Reidx q40.stage) (q50 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q4.run (q6.run
        (q9.run (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run i)))))))))))) p (q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run i)))))))) (q25 (q27.run (q33.run (q38.run (q40.run (q49.run i)))))))
        (q51 : Rep q49.stage (maps z) q50) => have q56 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q30 q33) q38) q40) q49 :); have q121 := (fun (q52 : Reidx q49.stage)
        (q53 : ∀ (i : ShelfModel.Sample), q50 (q52.run i) = q50 (q52.run i)) => have q57 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run
        (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run i))))))))))))) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx q56 q52) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run
        (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run i))))))))) q57 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q44 q49) q52) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q25
        (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run i))))))) q58 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q46 q40) q49) q52) :); have q60 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q50 (q52.run i)) q59 (@Rep.reidx _ _ _ _ q50 q51 q52) :); have q75 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (Rep.reidx (Rep.reidx q35 q27) q33) q38) q40) q49) q52 :); have q119 := (fun (q54 : ShelfModel.Sample → Nat.Primes) (q55 : Rep q52.stage p q54) => have q61 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ p _ q54 q60 q55 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@atlas._proof_1 qi1 z p) _ q61 :); have q63 := (Transfer.tr_eq _ _ (atlas z p) (atlas z p) _ _ q62 q62 :); have q118 := (fun
        (q64 : Reidx q52.stage) (q65 : ∀ (i : ShelfModel.Sample), q50 (q52.run (q64.run i)) (q54 (q64.run i)) = q50 (q52.run (q64.run i)) (q54 (q64.run i))) => have q68 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))))) (@Transfer.Prog.models_empty q64.stage)
        (@Rep.reidx _ _ _ _ _ (Rep.reidx q56 q52) q64) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q54 (q64.run i)) q68 (Rep.reidx q55 q64) :); have q70 := (Rep.reidx (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ q44 q49) q52) q64 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run
        (q64.run i)))))))))) q69 q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q25 (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))) q71 (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q46 q40) q49) q52) q64) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q50 (q52.run
        (q64.run i))) q72 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q50 q51 q52) q64) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q11 (q14.run (q18.run (q23.run (q27.run (q33.run
        (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))) q73 (Rep.reidx q75 q64) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q13 _ (fun i => q11 (q14.run (q18.run (q23.run (q27.run
        (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))) q73 (Rep.reidx q75 q64) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q13 _ (fun i => q11 (q14.run (q18.run (q23.run
        (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))) q92 (Rep.reidx q75 q64) :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@earth._proof_1 qi1 z p q13) _ q92 :);
        have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (@rhythm._proof_1 qi1 z p 8) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q73 (@Transfer.tr_std _ ℕ _)) :); have q101 := (@Transfer.Prog.models_push q64.stage
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ) (Pulse z p) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ)
        (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
        (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) (rhythm z 8) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run (q27.run
        (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))))⟩, q54 (q64.run i)⟩, q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))⟩, q25 (q27.run (q33.run (q38.run (q40.run
        (q49.run (q52.run (q64.run i)))))))⟩, q50 (q52.run (q64.run i))⟩) (fun i c => Nat.cast 8 * Atlas.Chip.beat c) q73 q100 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (@gust._proof_1 qi1 z p (rhythm z 8)) _ q101 :);
        have q103 := (@Transfer.Prog.models_push q64.stage ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Wind
        (ρ.1.2 ρ.1.1.1.1.2)) (winds z p) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q13) q81 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q9.run (q14.run
        (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))))⟩, q54 (q64.run i)⟩, q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))⟩, q25 (q27.run
        (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))⟩, q50 (q52.run (q64.run i))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))⟩) (fun i => Atlas.gust fun c =>
        Nat.cast 8 * Atlas.Chip.beat c) q88 q102 :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (@Wind.pen._proof_1 qi1 z p q81) _ q103 :); have q105 := (@Transfer.Prog.models_push q64.stage
        ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q91
        (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ)
        (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
        (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q13) q13) (Wind.pen q81) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run
        (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))))⟩, q54 (q64.run i)⟩, q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))⟩, q25 (q27.run (q33.run (q38.run
        (q40.run (q49.run (q52.run (q64.run i)))))))⟩, q50 (q52.run (q64.run i))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run
        (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))⟩) (fun i => Atlas.Wind.pen (Atlas.gust fun c => Nat.cast 8 * Atlas.Chip.beat c)) q93 q104 :); have q106 := (@Transfer.Prog.models_push q64.stage
        ((ρ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) × Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2) q96 (Transfer.Prog.push ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ =>
        Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q91 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q13) q13) (Wind.pen q81)) q79 (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run
        (q6.run (q9.run (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))))⟩, q54 (q64.run i)⟩, q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run
        (q64.run i)))))))))⟩, q25 (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))⟩, q50 (q52.run (q64.run i))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run
        (q64.run i))))))))))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))⟩, Atlas.Wind.pen (Atlas.gust fun c => Nat.cast 8 * Atlas.Chip.beat c)⟩) (fun i => Atlas.earth (q50
        (q52.run (q64.run i)) (q54 (q64.run i))) (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))) q105 q95 :); have q116 := (fun (q66 : ShelfModel.Sample → ℕ)
        (q67 : Rep q64.stage j q66) => have q74 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q66 q73 q67 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q13 _ (fun i => q11 (q14.run
        (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))) q74 (Rep.reidx q75 q64) :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (@crates._proof_1 qi1 z p q13 j) _ q76 :);
        have q84 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q66 (@Transfer.Prog.models_empty q64.stage) q67 :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt j) _ q84 :);
        have q86 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast j) _ (fun i => Nat.cast (q66 i)) q73 q85 :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (@ballast._proof_1 qi1 z p (hnatCast j)) _ q86 :);
        have q89 := (@Transfer.Prog.models_push q64.stage ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Wind
        (ρ.1.2 ρ.1.1.1.1.2)) (winds z p) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q13) q78 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q9.run (q14.run
        (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))))⟩, q54 (q64.run i)⟩, q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))⟩, q25 (q27.run
        (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))⟩, q50 (q52.run (q64.run i))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))⟩) (fun i => Atlas.ballast
        (Nat.cast (q66 i))) q88 q87 :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (@Wind.pen._proof_1 qi1 z p q78) _ q89 :); have q94 := (@Transfer.Prog.models_push q64.stage
        ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q91
        (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ)
        (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
        (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q13) q13) (Wind.pen q78) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run
        (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))))⟩, q54 (q64.run i)⟩, q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))⟩, q25 (q27.run (q33.run (q38.run
        (q40.run (q49.run (q52.run (q64.run i)))))))⟩, q50 (q52.run (q64.run i))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run
        (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))⟩) (fun i => Atlas.Wind.pen (Atlas.ballast (Nat.cast (q66 i)))) q93 q90 :); have q97 := (@Transfer.Prog.models_push q64.stage
        ((ρ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) × Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2) q96 (Transfer.Prog.push ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ =>
        Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q91 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q13) q13) (Wind.pen q78)) q79 (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run
        (q6.run (q9.run (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))))⟩, q54 (q64.run i)⟩, q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run
        (q64.run i)))))))))⟩, q25 (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))⟩, q50 (q52.run (q64.run i))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run
        (q64.run i))))))))))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))⟩, Atlas.Wind.pen (Atlas.ballast (Nat.cast (q66 i)))⟩) (fun i => Atlas.earth (q50 (q52.run (q64.run i))
        (q54 (q64.run i))) (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))) q94 q95 :); have q98 := (@Transfer.Prog.models_push q64.stage
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q96 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ)
        (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
        (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q13) (Wind.blow q78 q79) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run
        (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))))⟩, q54 (q64.run i)⟩, q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))⟩, q25 (q27.run (q33.run (q38.run
        (q40.run (q49.run (q52.run (q64.run i)))))))⟩, q50 (q52.run (q64.run i))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))⟩) (fun i => Atlas.Rod.send (Atlas.Wind.pen
        (Atlas.ballast (Nat.cast (q66 i)))) (Atlas.earth (q50 (q52.run (q64.run i)) (q54 (q64.run i))) (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))))) q92
        (Transfer.Prog.rep_read _ _ _ _ _ q83 _ q97) :); have q107 := (@Transfer.Prog.models_push q64.stage
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q96 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q96 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q13) (Wind.blow q78 q79)) (Wind.blow q81 q79) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2
        (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))))⟩, q54 (q64.run i)⟩, q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run
        (q64.run i)))))))))⟩, q25 (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))⟩, q50 (q52.run (q64.run i))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run
        (q64.run i))))))))))⟩, Atlas.Rod.send (Atlas.Wind.pen (Atlas.ballast (Nat.cast (q66 i)))) (Atlas.earth (q50 (q52.run (q64.run i)) (q54 (q64.run i))) (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run
        (q52.run (q64.run i))))))))))))⟩) (fun i => Atlas.Rod.send (Atlas.Wind.pen (Atlas.gust fun c => Nat.cast 8 * Atlas.Chip.beat c)) (Atlas.earth (q50 (q52.run (q64.run i)) (q54 (q64.run i))) (q11 (q14.run (q18.run (q23.run (q27.run
        (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))))) q98 (Transfer.Prog.rep_read _ _ _ _ _ q99 _ q106) :); have q108 := (Transfer.tr_eq _ _ (crates z j) _ _ _ q77 (Transfer.Prog.rep_read _ _ _ _ _ q82 _ q107) :);
        have q114 : (∀ (q109 : ShelfModel.Sample), let a₀ := q50 (q52.run (q64.run q109)) (q54 (q64.run q109)); let this := q34 (q38.run (q40.run (q49.run (q52.run (q64.run q109))))); let this := q39 (q40.run (q49.run (q52.run
          (q64.run q109)))); let this := Fintype.ofFinite (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run q109))))))))))); let this := q41 (q49.run (q52.run (q64.run q109))); Atlas.crates (q50
          (q52.run (q64.run q109)) (q54 (q64.run q109))) (q66 q109) (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run q109))))))))))) = Atlas.landSup (Atlas.Rod.send (Atlas.Wind.pen
          (Atlas.ballast (Nat.cast (q66 q109)))) (Atlas.earth (q50 (q52.run (q64.run q109)) (q54 (q64.run q109))) (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run q109)))))))))))))
          (Atlas.Rod.send (Atlas.Wind.pen (Atlas.gust fun c => Nat.cast 8 * Atlas.Chip.beat c)) (Atlas.earth (q50 (q52.run (q64.run q109)) (q54 (q64.run q109))) (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run
          (q52.run (q64.run q109)))))))))))))) := (fun (q109 : ShelfModel.Sample) => let q110 := (q49.run (q52.run (q64.run q109)) :); let q111 := (q38.run (q40.run q110) :); let q112 := (q27.run (q33.run q111) :); (@q0 _ (q7 (q9.run
        (q14.run (q18.run (q23.run q112))))) _ _ (q24 q112) (q25 q112) (q34 q111) (q39 (q40.run q110)) (q41 q110) (q50 (q52.run (q64.run q109))) (q54 (q64.run q109)) (q66 q109) :) :); (Transfer.doneBase q64.stage _
        (Transfer.finish _ _ q108 q114) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q64.stage Type ℕ) q116 :) :); (Transfer.dischargeProof _ _ _ rfl _ q63 q118 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q52.stage Type Nat.Primes) q119 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q50 q50 q51 q51) q121 :) :); (Transfer.discharge _ _ (atlases z) _ _ q48 q123 :) :);
        (Transfer.dischargeProof _ _ _ (Settings.nonempty z.toSettings) _ (@Transfer.tr_nonempty _ q13 _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q35 q27) q33) q38)) q124 :) :); (Transfer.dischargeProof _ _ _
        (Settings.finite z.toSettings) _ (Transfer.tr_fact (IsHFinite q13) _ q37) q126 :) :); (Transfer.dischargeProof _ _ _ (Ambient.complex z.toAmbient) _ q32 q128 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q26 q26) q130 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23.stage Type ℝ) q132 :) :); (Transfer.dischargeProof _ _ _ (Settings.n_pos z.toSettings) _ q22 q134 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q17 q17) q136 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14.stage Type ℕ) q138 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q12 q12) q140 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage (Type 1) Type) q142 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q7 q7 q8 q8) q144 :) :);
        (Transfer.discharge _ _ (NF.kits z.k) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q4))) q146 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q148 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q150 :)
      exact Transfer.doneClose _ _ q152); clear p crates_formula j; intro fld kit L n hn bar _ _ _ maps p j a₀ _ _ _ _); funext c
  simp only [_root_.OAI.NumberTheory.RankCircuits.WPrism.lanes_shift, _root_.OAI.NumberTheory.RankCircuits.WPrism.lanes_inf, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.pull_apply, _root_.OAI.NumberTheory.RankCircuits.WPrism.lanes_sup, _root_.OAI.NumberTheory.RankCircuits.WPrism.len_lanes, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.crates.eq_1, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.sup_apply, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.ballast.eq_1, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.send_apply, _root_.OAI.NumberTheory.RankCircuits.WPrism.penNib_le, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.mul_apply, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.wind_apply, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.sea.eq_1, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.inf_apply, _root_.OAI.NumberTheory.RankCircuits.WPrism.lanes_inj, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.inv_apply, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.gust.eq_1, _root_.OAI.NumberTheory.RankCircuits.WPrism.lanes_unshift, _root_.OAI.NumberTheory.RankCircuits.WPrism.lanes_le, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.earth.eq_1, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.pointLe, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.earth, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.gust, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.sea, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.ballast, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.crates,zpow_natCast]
  rfl


lemma sea_formula :
    (z.sea : z.soil p) =
      z.ballast (z.countMaster p) ◃ z.earth ⊔ z.stroke 8 ◃ z.earth := by
  rw [← z.crates_master,z.crates_formula]


end Params
end OAI.NumberTheory.RankCircuits.Square
