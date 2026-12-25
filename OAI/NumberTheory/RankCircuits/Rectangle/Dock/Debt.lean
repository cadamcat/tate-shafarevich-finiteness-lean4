-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Wind

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

variable {z} {K L M N : z.soil p}

lemma Link.refl (K : z.soil p) : z.Link K K := by
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) (capture_4 : Type) (K : Atlas.Land
     (capture_3 p) capture_4), Atlas.Link K K from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q29 := parcel z p z.L
      have q56 := fun (q1 : ShelfModel.Stage) => have q54 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q52 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q50 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q11 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q10 q7 :); have q48 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q8 q11 q9 :);
        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q12 :); have q47 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q14.run i)) p (q6
        (q14.run i)) (q8 (q14.run i))) (q16 : Rep q14.stage (maps z) q15) => have q19 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage)
        (Rep.reidx q3 q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run i)) q19 (Rep.reidx q5 q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q6 (q14.run i)) q20 (Rep.reidx q7 q14) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run i)) q21 (Rep.reidx q9 q14) :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q15 q22 q16 :); have q45 := (fun (q17 : ShelfModel.Sample → Type) (q18 : Rep q14.stage z.L q17) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ z.L _ q17 q23 q18 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q24 :); have q44 := (fun (q26 : Reidx q14.stage)
        (q27 : (i : ShelfModel.Sample) → Atlas.Land (q15 (q26.run i) (q4 (q14.run (q26.run i)))) (q17 (q26.run i))) (q28 : Rep q26.stage K q27) => have q30 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _
        (fun i => q2 (q14.run (q26.run i))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx q3 q14) q26) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q26.run i))) q30
        (Rep.reidx (Rep.reidx q5 q14) q26) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q26.run i))) q31 (Rep.reidx (Rep.reidx q7 q14) q26) :); have q33 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q26.run i))) q32 (Rep.reidx (Rep.reidx q9 q14) q26) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _
        (maps z) _ (fun i => q15 (q26.run i)) q33 (@Rep.reidx _ _ _ _ q15 q16 q26) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q17 (q26.run i)) q34 (Rep.reidx q18 q26) :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q29 _ K _ q27 q35 q28 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q29 _ K _ q27 q36 q28 :);
        have q38 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.Link ρ.1.2 ρ.2) _ _ q37 :); have q42 : (∀ (q39 : ShelfModel.Sample), Atlas.Link (q27 q39) (q27 q39)) := (fun (q39 : ShelfModel.Sample) => let q40 := (q14.run (q26.run q39) :);
        (@q0 (q2 q40) (q4 q40) (q6 q40) (q8 q40) (q15 (q26.run q39)) (q17 (q26.run q39)) (q27 q39) :) :); (Transfer.doneBase q26.stage _ (Transfer.finish (Link z K K) _ q38 q42) :) :); (Transfer.discharge _ _ q29 _ _ q25 q44 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14.stage (Type 1) Type) q45 :) :); (Transfer.discharge _ _ (atlases z) _ _ q13 q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q48 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q52 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q54 :)
      exact Transfer.doneClose _ _ q56); clear p refl K; intro capture p capture capture capture capture K); intro; exact Linked.refl _

lemma Link.symm (h : z.Link K L) : z.Link L K := by
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2)
     (capture_4 : Type) {K L : Atlas.Land (capture_3 p) capture_4}, Atlas.Link K L → Atlas.Link L K from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q19 := z.L
      let q30 := parcel z p q19
      have q83 := fun (q1 : ShelfModel.Stage) => have q81 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q79 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q77 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q11 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q10 q7 :); have q75 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q8 q11 q9 :);
        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q12 :); have q74 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q14.run i)) p (q6
        (q14.run i)) (q8 (q14.run i))) (q16 : Rep q14.stage (maps z) q15) => have q20 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage)
        (Rep.reidx q3 q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run i)) q20 (Rep.reidx q5 q14) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q6 (q14.run i)) q21 (Rep.reidx q7 q14) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run i)) q22 (Rep.reidx q9 q14) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q15 q23 q16 :); have q72 := (fun (q17 : ShelfModel.Sample → Type) (q18 : Rep q14.stage q19 q17) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q19 _ q17 q24 q18 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q25 :); have q71 := (fun (q27 : Reidx q14.stage)
        (q28 : (i : ShelfModel.Sample) → Atlas.Land (q15 (q27.run i) (q4 (q14.run (q27.run i)))) (q17 (q27.run i))) (q29 : Rep q27.stage K q28) => have q31 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _
        (fun i => q2 (q14.run (q27.run i))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx q3 q14) q27) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q27.run i))) q31
        (Rep.reidx (Rep.reidx q5 q14) q27) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q27.run i))) q32 (Rep.reidx (Rep.reidx q7 q14) q27) :); have q34 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q27.run i))) q33 (Rep.reidx (Rep.reidx q9 q14) q27) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _
        (maps z) _ (fun i => q15 (q27.run i)) q34 (@Rep.reidx _ _ _ _ q15 q16 q27) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q19 _ (fun i => q17 (q27.run i)) q35 (Rep.reidx q18 q27) :);
        have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q36 :); have q70 := (fun (q38 : Reidx q27.stage) (q39 : (i : ShelfModel.Sample) → Atlas.Land (q15 (q27.run (q38.run i)) (q4 (q14.run
        (q27.run (q38.run i))))) (q17 (q27.run (q38.run i)))) (q40 : Rep q38.stage L q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q27.run (q38.run i))))
        (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q27) q38) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q27.run (q38.run i)))) q41 (Rep.reidx
        (Rep.reidx (Rep.reidx q5 q14) q27) q38) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q27.run (q38.run i)))) q42 (Rep.reidx (Rep.reidx (Rep.reidx q7 q14) q27) q38) :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q27.run (q38.run i)))) q43 (Rep.reidx (Rep.reidx (Rep.reidx q9 q14) q27) q38) :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q15 (q27.run (q38.run i))) q44 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q15 q16 q27) q38) :); have q46 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ q19 _ (fun i => q17 (q27.run (q38.run i))) q45 (Rep.reidx (Rep.reidx q18 q27) q38) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q30 _ K _ (fun i => q28
        (q38.run i)) q46 (@Rep.reidx _ q30 _ K q28 q29 q38) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q30 _ L _ q39 q47 q40 :); have q49 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Atlas.Link ρ.1.2 ρ.2) _ _ q48 :); have q69 := (fun (q50 : Reidx q38.stage) (q51 : ∀ (i : ShelfModel.Sample), Atlas.Link (q28 (q38.run (q50.run i))) (q39 (q50.run i))) => have q52 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q7 q14) q27) q38) q50 :); have q53 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q14) q27) q38) q50 :); have q54 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q27) q38) q50 :);
        have q55 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q27.run (q38.run (q50.run i))))) (@Transfer.Prog.models_empty q50.stage) q54 :);
        have q56 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q27.run (q38.run (q50.run i))))) q55 q53 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6
        (q14.run (q27.run (q38.run (q50.run i))))) q56 q52 :); have q58 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q14) q27) q38) q50 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run
        (q27.run (q38.run (q50.run i))))) q57 q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q15 (q27.run (q38.run (q50.run i)))) q59
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q15 q16 q27) q38) q50) :); have q61 := (Rep.reidx (Rep.reidx (Rep.reidx q18 q27) q38) q50 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q19 _ (fun i => q17 (q27.run (q38.run (q50.run i)))) q60 q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q30 _ L _ (fun i => q39 (q50.run i)) q62
        (@Rep.reidx _ q30 _ L q39 q40 q50) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q30 _ K _ (fun i => q28 (q38.run (q50.run i))) q63 (@Rep.reidx _ q30 _ K _
        (@Rep.reidx _ q30 _ K q28 q29 q38) q50) :); have q65 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.Link ρ.1.2 ρ.2) _ _ q64 :); have q67 := (fun (q66 : ShelfModel.Sample) => q0 _ _ _ _ _ (q51 q66) :); (Transfer.doneBase q50.stage _
        (Transfer.finish (Link z L K) _ q65 q67) :) :); (Transfer.dischargeProof _ _ _ h _ q49 q69 :) :); (Transfer.discharge _ _ q30 _ _ q37 q70 :) :); (Transfer.discharge _ _ q30 _ _ q26 q71 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q14.stage (Type 1) Type) q72 :) :); (Transfer.discharge _ _ (atlases z) _ _ q13 q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q75 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℕ) q77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q79 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q81 :)
      exact Transfer.doneClose _ _ q83); clear p K L symm h; intro capture p capture capture capture capture K L h); exact fun c => (h c).symm

lemma Link.trans (h : z.Link K L) (k : z.Link L M) : z.Link K M := by
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2)
     (capture_4 : Type) {K L : Atlas.Land (capture_3 p) capture_4}, Atlas.Link K L → ∀ {M : Atlas.Land (capture_3 p) capture_4}, Atlas.Link L M → Atlas.Link K M from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q17 := atlases z
      let q20 := z.L
      let q31 := parcel z p q20
      have q110 := fun (q1 : ShelfModel.Stage) => have q108 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q106 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q104 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q11 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q10 q7 :); have q102 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q8 q11 q9 :);
        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q12 :); have q101 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q14.run i)) p (q6
        (q14.run i)) (q8 (q14.run i))) (q16 : Rep q14.stage (maps z) q15) => have q21 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage)
        (Rep.reidx q3 q14) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run i)) q21 (Rep.reidx q5 q14) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q6 (q14.run i)) q22 (Rep.reidx q7 q14) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run i)) q23 (Rep.reidx q9 q14) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ q15 q24 q16 :); have q99 := (fun (q18 : ShelfModel.Sample → Type) (q19 : Rep q14.stage q20 q18) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q20 _ q18 q25 q19 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q26 :); have q98 := (fun (q28 : Reidx q14.stage)
        (q29 : (i : ShelfModel.Sample) → Atlas.Land (q15 (q28.run i) (q4 (q14.run (q28.run i)))) (q18 (q28.run i))) (q30 : Rep q28.stage K q29) => have q32 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _
        (fun i => q2 (q14.run (q28.run i))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx q3 q14) q28) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q28.run i))) q32
        (Rep.reidx (Rep.reidx q5 q14) q28) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q28.run i))) q33 (Rep.reidx (Rep.reidx q7 q14) q28) :); have q35 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q28.run i))) q34 (Rep.reidx (Rep.reidx q9 q14) q28) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _
        (fun i => q15 (q28.run i)) q35 (@Rep.reidx _ q17 _ _ q15 q16 q28) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ (fun i => q18 (q28.run i)) q36 (Rep.reidx q19 q28) :);
        have q38 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q37 :); have q97 := (fun (q39 : Reidx q28.stage) (q40 : (i : ShelfModel.Sample) → Atlas.Land (q15 (q28.run (q39.run i)) (q4 (q14.run
        (q28.run (q39.run i))))) (q18 (q28.run (q39.run i)))) (q41 : Rep q39.stage L q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q28.run (q39.run i))))
        (@Transfer.Prog.models_empty q39.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q28) q39) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q28.run (q39.run i)))) q42 (Rep.reidx
        (Rep.reidx (Rep.reidx q5 q14) q28) q39) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q28.run (q39.run i)))) q43 (Rep.reidx (Rep.reidx (Rep.reidx q7 q14) q28) q39) :);
        have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q28.run (q39.run i)))) q44 (Rep.reidx (Rep.reidx (Rep.reidx q9 q14) q28) q39) :); have q46 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ (fun i => q15 (q28.run (q39.run i))) q45 (@Rep.reidx _ q17 _ _ _ (@Rep.reidx _ q17 _ _ q15 q16 q28) q39) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q20 _ (fun i => q18 (q28.run (q39.run i))) q46 (Rep.reidx (Rep.reidx q19 q28) q39) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q31 _ K _ (fun i => q29
        (q39.run i)) q47 (@Rep.reidx _ q31 _ K q29 q30 q39) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q31 _ L _ q40 q48 q41 :); have q50 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Atlas.Link ρ.1.2 ρ.2) _ _ q49 :); have q96 := (fun (q51 : Reidx q39.stage) (q52 : ∀ (i : ShelfModel.Sample), Atlas.Link (q29 (q39.run (q51.run i))) (q40 (q51.run i))) => have q53 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q7 q14) q28) q39) q51 :); have q54 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q14) q28) q39) q51 :); have q55 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q28) q39) q51 :);
        have q56 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q28.run (q39.run (q51.run i))))) (@Transfer.Prog.models_empty q51.stage) q55 :);
        have q57 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q28.run (q39.run (q51.run i))))) q56 q54 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6
        (q14.run (q28.run (q39.run (q51.run i))))) q57 q53 :); have q59 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q14) q28) q39) q51 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run
        (q28.run (q39.run (q51.run i))))) q58 q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ (fun i => q15 (q28.run (q39.run (q51.run i)))) q60
        (@Rep.reidx _ q17 _ _ _ (@Rep.reidx _ q17 _ _ _ (@Rep.reidx _ q17 _ _ q15 q16 q28) q39) q51) :); have q62 := (Rep.reidx (Rep.reidx (Rep.reidx q19 q28) q39) q51 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q20 _ (fun i => q18 (q28.run (q39.run (q51.run i)))) q61 q62 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q63 :); have q95 := (fun
        (q65 : Reidx q51.stage) (q66 : (i : ShelfModel.Sample) → Atlas.Land (q15 (q28.run (q39.run (q51.run (q65.run i)))) (q4 (q14.run (q28.run (q39.run (q51.run (q65.run i))))))) (q18 (q28.run (q39.run (q51.run (q65.run i))))))
        (q67 : Rep q65.stage M q66) => have q68 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q28.run (q39.run (q51.run (q65.run i)))))) (@Transfer.Prog.models_empty q65.stage)
        (@Rep.reidx _ _ _ _ _ q55 q65) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q28.run (q39.run (q51.run (q65.run i)))))) q68 (Rep.reidx q54 q65) :);
        have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q28.run (q39.run (q51.run (q65.run i)))))) q69 (Rep.reidx q53 q65) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q28.run (q39.run (q51.run (q65.run i)))))) q70 (@Rep.reidx _ _ _ _ _ q59 q65) :); have q72 := (Rep.reidx (@Rep.reidx _ q17 _ _ _ (@Rep.reidx _ q17 _ _ _
        (@Rep.reidx _ q17 _ _ q15 q16 q28) q39) q51) q65 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ (fun i => q15 (q28.run (q39.run (q51.run
        (q65.run i))))) q71 q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ (fun i => q18 (q28.run (q39.run (q51.run (q65.run i))))) q73 (Rep.reidx q62 q65) :);
        have q75 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q31 _ L _ (fun i => q40 (q51.run (q65.run i))) q74 (@Rep.reidx _ q31 _ L _ (@Rep.reidx _ q31 _ L q40 q41 q51) q65) :);
        have q76 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q31 _ M _ q66 q75 q67 :); have q77 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.Link ρ.1.2 ρ.2) _ _ q76 :); have q94 := (fun
        (q78 : Reidx q65.stage) (q79 : ∀ (i : ShelfModel.Sample), Atlas.Link (q40 (q51.run (q65.run (q78.run i)))) (q66 (q78.run i))) => have q80 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i =>
        q2 (q14.run (q28.run (q39.run (q51.run (q65.run (q78.run i))))))) (@Transfer.Prog.models_empty q78.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q55 q65) q78) :); have q81 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q28.run (q39.run (q51.run (q65.run (q78.run i))))))) q80 (Rep.reidx (Rep.reidx q54 q65) q78) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6
        (q14.run (q28.run (q39.run (q51.run (q65.run (q78.run i))))))) q81 (@Rep.reidx _ _ _ _ _ (Rep.reidx q53 q65) q78) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q28.run (q39.run
        (q51.run (q65.run (q78.run i))))))) q82 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q59 q65) q78) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ (fun i => q15
        (q28.run (q39.run (q51.run (q65.run (q78.run i)))))) q83 (@Rep.reidx _ q17 _ _ _ q72 q78) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ (fun i => q18 (q28.run (q39.run (q51.run
        (q65.run (q78.run i)))))) q84 (@Rep.reidx _ _ _ _ _ (Rep.reidx q62 q65) q78) :); have q86 := (Rep.reidx (@Rep.reidx _ q31 _ K _ (@Rep.reidx _ q31 _ K _ (@Rep.reidx _ q31 _ K q29 q30 q39) q51) q65) q78 :);
        have q87 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q31 _ K _ (fun i => q29 (q39.run (q51.run (q65.run (q78.run i))))) q85 q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q31 _ M _ (fun i => q66 (q78.run i)) q87 (@Rep.reidx _ q31 _ M q66 q67 q78) :); have q89 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.Link ρ.1.2 ρ.2) _ _ q88 :); have q92 := (fun
        (q90 : ShelfModel.Sample) => q0 _ _ _ _ _ (q52 (q65.run (q78.run q90))) (q79 q90) :); (Transfer.doneBase q78.stage _ (Transfer.finish (Link z K M) _ q89 q92) :) :); (Transfer.dischargeProof _ _ _ k _ q77 q94 :) :);
        (Transfer.discharge _ _ q31 _ _ q64 q95 :) :); (Transfer.dischargeProof _ _ _ h _ q50 q96 :) :); (Transfer.discharge _ _ q31 _ _ q38 q97 :) :); (Transfer.discharge _ _ q31 _ _ q27 q98 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q14.stage (Type 1) Type) q99 :) :); (Transfer.discharge _ _ q17 _ _ q13 q101 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q102 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℕ) q104 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q106 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q108 :)
      exact Transfer.doneClose _ _ q110); clear p K L M trans h k; intro capture p capture capture capture capture K L h M k); exact fun c => (h c).trans (k c)

variable (z)

/-- Signed volume. -/
def debt (K L : z.soil p) := z.vol K L - z.vol L K
def delta (K L : z.soil p) (c) := z.density K L c - z.density L K c

lemma debt_eval (K L : z.soil p) : z.debt K L = heval (z.cloud p) (z.delta K L) :=
  (eval_subNative _ (f := z.density K L) (g := z.density L K) (by (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2)
                                                                     (capture_4 : Type) (K L : Atlas.Land (capture_3 p) capture_4), ∃ (f' : Atlas.Chip (capture_3 p) → ℝ), ∀ (i : Atlas.Chip
                                                                     (capture_3 p)), Atlas.len K L i / (Atlas.Chip.cell i).b / (Nat.cast (Module.finrank ℚ capture.K) * Nat.cast
                                                                     (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1) = f' i from (by
                                                                      set_option backward.isDefEq.respectTransparency false in
                                                                      rename_i qi1
                                                                      let q4 := fixed StationField
                                                                      let q5 := z.k
                                                                      let q12 := fixed ℝ
                                                                      let q20 := atlases z
                                                                      let q23 := z.L
                                                                      let q34 := parcel z p q23
                                                                      let q52 := chip z p
                                                                      let q57 := Arr q52 q12
                                                                      let q96 : (Hy ℝ) := hnatCast z.n
                                                                      let q97 := hcard q23
                                                                      let q98 : (Hy ℝ) := hnatCast q97
                                                                      let q99 := NF.dg q5 * q98
                                                                      have q100 := @instMulHy._proof_1 ℝ Real.instMul (NF.dg q5) q98
                                                                      have q143 := fun (q1 : ShelfModel.Stage) => have q141 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q13 := (Transfer.Prog.models_push _
                                                                        (fun ρ => StationField) q4 _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q139 := (fun (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q1 p q6) =>
                                                                        have q137 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 z.n q8) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q8 q13 q9 :);
                                                                        have q135 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q1 z.bar q10) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ q10 q14 q11 :);
                                                                        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q15 :); have q134 := (fun (q17 : Reidx q1)
                                                                        (q18 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q17.run i)) p (q8 (q17.run i)) (q10 (q17.run i))) (q19 : Rep q17.stage (maps z) q18) =>
                                                                        have q24 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q3 q17) :);
                                                                        have q25 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run i)) q24 (Rep.reidx q7 q17) :);
                                                                        have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run i)) q25 (Rep.reidx q9 q17) :); have q27 := (Transfer.Prog.models_push _
                                                                        (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run i)) q26 (Rep.reidx q11 q17) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ q18 q27 q19 :); have q132 := (fun (q21 : ShelfModel.Sample → Type) (q22 : Rep q17.stage q23 q21) =>
                                                                        have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q23 _ q21 q28 q22 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                        Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q29 :); have q131 := (fun (q31 : Reidx q17.stage) (q32 : (i : ShelfModel.Sample) → Atlas.Land (q18 (q31.run i) (q6 (q17.run
                                                                        (q31.run i)))) (q21 (q31.run i))) (q33 : Rep q31.stage K q32) => have q35 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run
                                                                        (q31.run i))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q3 q17) q31) :); have q36 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                        Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q31.run i))) q35 (Rep.reidx (Rep.reidx q7 q17) q31) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                        (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q31.run i))) q36 (Rep.reidx (Rep.reidx q9 q17) q31) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _
                                                                        (fun i => q10 (q17.run (q31.run i))) q37 (Rep.reidx (Rep.reidx q11 q17) q31) :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q31.run i)) q38 (@Rep.reidx _ q20 _ _ q18 q19 q31) :);
                                                                        have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q23 _ (fun i => q21 (q31.run i)) q39 (Rep.reidx q22 q31) :);
                                                                        have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q40 :); have q130 := (fun (q42 : Reidx q31.stage)
                                                                        (q43 : (i : ShelfModel.Sample) → Atlas.Land (q18 (q31.run (q42.run i)) (q6 (q17.run (q31.run (q42.run i))))) (q21 (q31.run (q42.run i)))) (q44 : Rep q42.stage L q43) =>
                                                                        have q45 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q31.run (q42.run i)))) (@Transfer.Prog.models_empty q42.stage)
                                                                        (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q31) q42) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q31.run
                                                                        (q42.run i)))) q45 (Rep.reidx (Rep.reidx (Rep.reidx q7 q17) q31) q42) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run
                                                                        (q31.run (q42.run i)))) q46 (Rep.reidx (Rep.reidx (Rep.reidx q9 q17) q31) q42) :); have q48 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q17) q31) q42 :);
                                                                        have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q31.run (q42.run i)))) q47 q48 :); have q50 := (Transfer.Prog.models_push _
                                                                        (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q31.run (q42.run i))) q49 (@Rep.reidx _ q20 _ _ _
                                                                        (@Rep.reidx _ q20 _ _ q18 q19 q31) q42) :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q50 :);
                                                                        have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q52 _ (fun i => Atlas.Chip (q18 (q31.run (q42.run i)) (q6 (q17.run (q31.run
                                                                        (q42.run i)))))) (@Transfer.Prog.models_empty q42.stage) q51 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q12 _ (fun i =>
                                                                        ℝ) q53 (@Transfer.tr_std q42.stage Type ℝ) :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q54 :); have q123 := (fun (q56 : Obj.El q57)
                                                                        (q58 : Reidx q42.stage) (q59 : (i : ShelfModel.Sample) → Atlas.Chip (q18 (q31.run (q42.run (q58.run i))) (q6 (q17.run (q31.run (q42.run (q58.run i)))))) → ℝ)
                                                                        (q60 : Rep q58.stage q56 q59) => have q61 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q17) q31) q42) q58 :); have q62 := (Rep.reidx (Rep.reidx (Rep.reidx
                                                                        (Rep.reidx q7 q17) q31) q42) q58 :); have q63 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q31) q42) q58 :); have q64 := (Transfer.Prog.models_push _
                                                                        (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q31.run (q42.run (q58.run i))))) (@Transfer.Prog.models_empty q58.stage) q63 :);
                                                                        have q65 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q31.run (q42.run (q58.run i))))) q64 q62 :);
                                                                        have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q31.run (q42.run (q58.run i))))) q65 q61 :);
                                                                        have q67 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q31.run (q42.run (q58.run i))))) q66 (Rep.reidx q48 q58) :);
                                                                        have q68 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q31.run (q42.run (q58.run i)))) q67
                                                                        (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ q18 q19 q31) q42) q58) :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip
                                                                        (ρ.2 ρ.1.1.1.2)) _ _ q68 :); have q85 := (Rep.reidx (Rep.reidx (Rep.reidx q22 q31) q42) q58 :);
                                                                        have q121 : (∀ (q70 : Obj.El q52) (q71 : Reidx q58.stage) (q72 : (i : ShelfModel.Sample) → Atlas.Chip (k₀ := q2 (q17.run (q31.run (q42.run (q58.run (q71.run i))))))
                                                                          (p := q6 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) (q18 (q31.run (q42.run (q58.run (q71.run i)))) (q6 (q17.run (q31.run (q42.run (q58.run
                                                                          (q71.run i)))))))), Rep q71.stage (α := fun (i : ShelfModel.Sample) => Atlas.Chip (k₀ := q2 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) (p := q6 (q17.run
                                                                          (q31.run (q42.run (q58.run (q71.run i)))))) (q18 (q31.run (q42.run (q58.run (q71.run i)))) (q6 (q17.run (q31.run (q42.run (q58.run
                                                                          (q71.run i)))))))) q70 q72 → Transfer.Tr q71.stage (density z K L q70 = ieval q56 q70) fun (i : ShelfModel.Sample) => HDiv.hDiv (α := ℝ) (Sigma.mk (β := fun
                                                                          (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (Atlas.len (q32 (q42.run (q58.run (q71.run i)))) (q43 (q58.run (q71.run i)))
                                                                          (q72 i) / (Atlas.Chip.cell (q72 i)).b)) (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))).K)) (Nat.cast
                                                                          (Nat.card (q21 (q31.run (q42.run (q58.run (q71.run i))))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) * Nat.cast (q8 (q17.run (q31.run
                                                                          (q42.run (q58.run (q71.run i)))))))).1.2 (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (Atlas.len (q32 (q42.run (q58.run
                                                                          (q71.run i)))) (q43 (q58.run (q71.run i))) (q72 i) / (Atlas.Chip.cell (q72 i)).b)) (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run
                                                                          (q58.run (q71.run i)))))).K)) (Nat.cast (Nat.card (q21 (q31.run (q42.run (q58.run (q71.run i))))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run
                                                                          (q71.run i)))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))))).2 = (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst
                                                                          (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type))) => ρ.fst (β := fun
                                                                          (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun
                                                                          (ρ : (_ : Unit) × Type) => Type)).fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun
                                                                          (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun
                                                                          (ρ : (_ : Unit) × Type) => Type)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Type) (Sigma.mk (β := fun (ρ : Unit) => Type) () (Atlas.Chip (k₀ := q2 (q17.run
                                                                          (q31.run (q42.run (q58.run (q71.run i)))))) (p := q6 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) (q18 (q31.run (q42.run (q58.run (q71.run i)))) (q6 (q17.run
                                                                          (q31.run (q42.run (q58.run (q71.run i))))))))) ℝ) (q59 (q71.run i))) (q72 i) : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type) =>
                                                                          Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type))) × ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun
                                                                          (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type)).fst (β := fun (ρ : (_ : Unit) × Type) =>
                                                                          Type).snd (β := fun (ρ : Unit) => Type)).1.2 (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd
                                                                          (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun
                                                                          (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type)).fst (β := fun (ρ : (_ : Unit) × Type) =>
                                                                          Type).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun
                                                                          (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Type) (Sigma.mk (β := fun (ρ : Unit) => Type)
                                                                          () (Atlas.Chip (k₀ := q2 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) (p := q6 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) (q18 (q31.run (q42.run
                                                                          (q58.run (q71.run i)))) (q6 (q17.run (q31.run (q42.run (q58.run (q71.run i))))))))) ℝ) (q59 (q71.run i))) (q72 i)).2) := (fun (q70 : Obj.El q52)
                                                                        (q71 : Reidx q58.stage) (q72 : (i : ShelfModel.Sample) → Atlas.Chip (q18 (q31.run (q42.run (q58.run (q71.run i)))) (q6 (q17.run (q31.run (q42.run (q58.run
                                                                        (q71.run i)))))))) (q73 : Rep q71.stage q70 q72) => have q74 := (@density._proof_1 qi1 z p q23 K L q70 :); let q75 := (Transfer.Prog.read
                                                                        ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                                        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2)
                                                                        (Transfer.Prog.push ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                                        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q52 (Transfer.Prog.push
                                                                        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                                        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 (Transfer.Prog.push
                                                                        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
                                                                        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 (Transfer.Prog.push
                                                                        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type)
                                                                        (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ =>
                                                                        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q12
                                                                        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ =>
                                                                        Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) p) z.n) z.bar) (maps z)) q23) K) L) q70) q12 q74 :);
                                                                        let q76 := (q75 / Cell.freq q70 :); have q77 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q76 (area z) :);
                                                                        have q78 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q75 (Cell.freq q70) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _
                                                                        (fun i => q2 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) (@Transfer.Prog.models_empty q71.stage) (@Rep.reidx _ q4 _ _ _ q63 q71) :);
                                                                        have q80 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) q79
                                                                        (Rep.reidx q62 q71) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) q80
                                                                        (Rep.reidx q61 q71) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) q81
                                                                        (@Rep.reidx _ q12 _ _ _ (Rep.reidx q48 q58) q71) :); have q83 := (Rep.reidx (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ _
                                                                        (@Rep.reidx _ q20 _ _ q18 q19 q31) q42) q58) q71 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _
                                                                        (fun i => q18 (q31.run (q42.run (q58.run (q71.run i))))) q82 q83 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q23 _
                                                                        (fun i => q21 (q31.run (q42.run (q58.run (q71.run i))))) q84 (Rep.reidx q85 q71) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land
                                                                        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 _ K _ (fun i => q32 (q42.run (q58.run (q71.run i)))) q86 (@Rep.reidx _ q34 _ K _ (@Rep.reidx _ q34 _ K _
                                                                        (@Rep.reidx _ q34 _ K q32 q33 q42) q58) q71) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 _ L _ (fun i => q43
                                                                        (q58.run (q71.run i))) q87 (@Rep.reidx _ q34 _ L _ (@Rep.reidx _ q34 _ L q43 q44 q58) q71) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip
                                                                        (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q52 _ q70 _ q72 q88 q73 :); have q90 := (@Transfer.Prog.models_empty q71.stage :);
                                                                        have q91 := (Transfer.Prog.rep_read _ _ _ _ _ q74 _ q89 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q75 _ (fun i => Atlas.len (q32 (q42.run (q58.run
                                                                        (q71.run i)))) (q43 (q58.run (q71.run i))) (q72 i)) q90 q91 :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (@Cell.freq._proof_1 qi1 z p q70) _
                                                                        (@Transfer.Prog.models_push _ _ _ q52 _ q70 _ q72 q84 q73) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (Cell.freq q70) _ (fun i => (Atlas.Chip.cell
                                                                        (q72 i)).b) q92 q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q76 _ (fun i => Atlas.len (q32 (q42.run (q58.run (q71.run i)))) (q43 (q58.run
                                                                        (q71.run i))) (q72 i) / (Atlas.Chip.cell (q72 i)).b) (@Transfer.Prog.models_empty q71.stage) (Transfer.Prog.rep_read _ _ _ _ _ q78 _ q94) :);
                                                                        have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.dg._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ q90 (@Rep.reidx _ q4 _ _ _ q63 q71)) :);
                                                                        have q102 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (NF.dg q5) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run (q58.run
                                                                        (q71.run i)))))).K)) q90 q101 :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q23) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q23 _ _ q90
                                                                        (Rep.reidx q85 q71)) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q97 _ (fun i => Nat.card (q21 (q31.run (q42.run (q58.run
                                                                        (q71.run i)))))) q90 q103 :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q97) _ q104 :);
                                                                        have q106 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q98 _ (fun i => Nat.cast (Nat.card (q21 (q31.run (q42.run (q58.run (q71.run i))))))) q102 q105 :);
                                                                        have q107 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q99 _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run (q58.run
                                                                        (q71.run i)))))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run (q58.run (q71.run i))))))) q90 (Transfer.Prog.rep_read _ _ _ _ _ q100 _ q106) :);
                                                                        have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q90
                                                                        (Rep.reidx q61 q71)) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q96 _ (fun i => Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run
                                                                        (q71.run i))))))) q107 q108 :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q99 q96) _ q109 :);
                                                                        have q111 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (ent z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run (q58.run
                                                                        (q71.run i)))))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run (q58.run (q71.run i)))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run
                                                                        (q71.run i))))))) q90 q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q96 _ (fun i => Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run
                                                                        (q71.run i))))))) q111 q108 :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul (ent z) q96) _ q112 :);
                                                                        have q114 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (area z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run (q58.run
                                                                        (q71.run i)))))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run (q58.run (q71.run i)))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) * Nat.cast
                                                                        (q8 (q17.run (q31.run (q42.run (q58.run (q71.run i))))))) q95 q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q52 _
                                                                        (fun i => Atlas.Chip (q18 (q31.run (q42.run (q58.run (q71.run i)))) (q6 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))))) q90
                                                                        (@Transfer.Prog.rep_readType _ _ _ _ _ q84) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q12 _ (fun i => ℝ) q115
                                                                        (@Transfer.tr_std q71.stage Type ℝ) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q57 _ q56 _ (fun i => q59 (q71.run i)) q116
                                                                        (Rep.reidx q60 q71) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q52 _ q70 _ q72 q117 q73 :); have q119 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                        (@ieval._proof_1 q52 q12 q56 q70) _ q118 :); (Transfer.tr_eq _ _ (density z K L q70) (ieval q56 q70) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q77 _ q114) q119 :) :);
                                                                        (@Transfer.tr_all q58.stage q52 (fun i => Atlas.Chip (q18 (q31.run (q42.run (q58.run i))) (q6 (q17.run (q31.run (q42.run (q58.run i))))))) (fun i =>
                                                                        density z K L i = ieval q56 i) (fun i i_1 => Atlas.len (q32 (q42.run (q58.run i))) (q43 (q58.run i)) i_1 / (Atlas.Chip.cell i_1).b / (Nat.cast (Module.finrank ℚ (q2
                                                                        (q17.run (q31.run (q42.run (q58.run i))))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run (q58.run i))))) * Nat.cast (q8 (q17.run (q31.run (q42.run
                                                                        (q58.run i))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run i)))))) = q59 i i_1) q69 q121 :) :); have q124 := (@Transfer.tr_ex q42.stage q57 (fun i => Atlas.Chip
                                                                        (q18 (q31.run (q42.run i)) (q6 (q17.run (q31.run (q42.run i))))) → ℝ) (fun f' => ∀ (i : Obj.El q52), density z K L i = ieval f' i) (fun i f' => ∀ (i_1 : Atlas.Chip (q18
                                                                        (q31.run (q42.run i)) (q6 (q17.run (q31.run (q42.run i)))))), Atlas.len (q32 (q42.run i)) (q43 i) i_1 / (Atlas.Chip.cell i_1).b / (Nat.cast (Module.finrank ℚ (q2
                                                                        (q17.run (q31.run (q42.run i)))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run i)))) * Nat.cast (q8 (q17.run (q31.run (q42.run i)))) * Nat.cast (q8 (q17.run (q31.run
                                                                        (q42.run i))))) = f' i_1) q55 q123 :); have q128 : (∀ (q125 : ShelfModel.Sample), ∃ (f' : Atlas.Chip (q18 (q31.run (q42.run q125)) (q6 (q17.run (q31.run
                                                                                                                 (q42.run q125))))) → ℝ), ∀ (i : Atlas.Chip (q18 (q31.run (q42.run q125)) (q6 (q17.run (q31.run (q42.run q125)))))), Atlas.len
                                                                                                                 (q32 (q42.run q125)) (q43 q125) i / (Atlas.Chip.cell i).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run
                                                                                                                 (q42.run q125)))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run q125)))) * Nat.cast (q8 (q17.run (q31.run
                                                                                                                 (q42.run q125)))) * Nat.cast (q8 (q17.run (q31.run (q42.run q125))))) = f' i) := (fun (q125 : ShelfModel.Sample) =>
                                                                        let q126 := (q17.run (q31.run (q42.run q125)) :); (@q0 (q2 q126) (q6 q126) (q8 q126) (q10 q126) (q18 (q31.run (q42.run q125))) (q21 (q31.run (q42.run q125))) (q32
                                                                        (q42.run q125)) (q43 q125) :) :); have q129 := (Transfer.finish (Native (density z K L)) _ q124 q128 :); (Transfer.doneBase q42.stage _ q129 :) :);
                                                                        (Transfer.discharge _ _ q34 _ _ q41 q130 :) :); (Transfer.discharge _ _ q34 _ _ q30 q131 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17.stage
                                                                        (Type 1) Type) q132 :) :); (Transfer.discharge _ _ q20 _ _ q16 q134 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q135 :) :);
                                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q137 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q139 :) :);
                                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q141 :)
                                                                      exact Transfer.doneClose _ _ q143); clear p debt_eval K L; intro capture p capture capture capture capture K L); exact ⟨_,fun _ => rfl⟩) (by 
                                                                                                           (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ)
                                                                                                              (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) (capture_4 : Type) (L K : Atlas.Land
                                                                                                              (capture_3 p) capture_4), ∃ (f' : Atlas.Chip (capture_3 p) → ℝ), ∀ (i : Atlas.Chip
                                                                                                              (capture_3 p)), Atlas.len L K i / (Atlas.Chip.cell i).b / (Nat.cast (Module.finrank ℚ capture.K) * Nat.cast
                                                                                                              (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1) = f' i from (by
                                                                                                               set_option backward.isDefEq.respectTransparency false in
                                                                                                               rename_i qi1
                                                                                                               let q4 := fixed StationField
                                                                                                               let q5 := z.k
                                                                                                               let q12 := fixed ℝ
                                                                                                               let q20 := atlases z
                                                                                                               let q23 := z.L
                                                                                                               let q34 := parcel z p q23
                                                                                                               let q52 := chip z p
                                                                                                               let q57 := Arr q52 q12
                                                                                                               let q96 : (Hy ℝ) := hnatCast z.n
                                                                                                               let q97 := hcard q23
                                                                                                               let q98 : (Hy ℝ) := hnatCast q97
                                                                                                               let q99 := NF.dg q5 * q98
                                                                                                               have q100 := @instMulHy._proof_1 ℝ Real.instMul (NF.dg q5) q98
                                                                                                               have q143 := fun (q1 : ShelfModel.Stage) => have q141 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) =>
                                                                                                                 have q13 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                                                 have q139 := (fun (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q1 p q6) => have q137 := (fun (q8 : ShelfModel.Sample → ℕ)
                                                                                                                 (q9 : Rep q1 z.n q8) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q8 q13 q9 :); have q135 := (fun
                                                                                                                 (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q1 z.bar q10) => have q15 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                                 ℝ) q12 _ z.bar _ q10 q14 q11 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                                                 (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q15 :); have q134 := (fun (q17 : Reidx q1)
                                                                                                                 (q18 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q17.run i)) p (q8 (q17.run i)) (q10 (q17.run i)))
                                                                                                                 (q19 : Rep q17.stage (maps z) q18) => have q24 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2
                                                                                                                 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q3 q17) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                                 Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run i)) q24 (Rep.reidx q7 q17) :); have q26 := (Transfer.Prog.models_push _
                                                                                                                 (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run i)) q25 (Rep.reidx q9 q17) :); have q27 := (Transfer.Prog.models_push _
                                                                                                                 (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run i)) q26 (Rep.reidx q11 q17) :); have q28 := (Transfer.Prog.models_push _
                                                                                                                 (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ q18 q27 q19 :); have q132 := (fun
                                                                                                                 (q21 : ShelfModel.Sample → Type) (q22 : Rep q17.stage q23 q21) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                                                 (GermKit.U.standard Type) _ q23 _ q21 q28 q22 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land
                                                                                                                 (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q29 :); have q131 := (fun (q31 : Reidx q17.stage) (q32 : (i : ShelfModel.Sample) → Atlas.Land (q18
                                                                                                                 (q31.run i) (q6 (q17.run (q31.run i)))) (q21 (q31.run i))) (q33 : Rep q31.stage L q32) =>
                                                                                                                 have q35 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q31.run i)))
                                                                                                                 (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q3 q17) q31) :); have q36 := (Transfer.Prog.models_push _
                                                                                                                 (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q31.run i))) q35 (Rep.reidx (Rep.reidx q7 q17) q31) :);
                                                                                                                 have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q31.run i))) q36 (Rep.reidx
                                                                                                                 (Rep.reidx q9 q17) q31) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run
                                                                                                                 (q31.run i))) q37 (Rep.reidx (Rep.reidx q11 q17) q31) :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                                 (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q31.run i)) q38
                                                                                                                 (@Rep.reidx _ q20 _ _ q18 q19 q31) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                                                 (GermKit.U.standard Type) _ q23 _ (fun i => q21 (q31.run i)) q39 (Rep.reidx q22 q31) :);
                                                                                                                 have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q40 :); have q130 := (fun
                                                                                                                 (q42 : Reidx q31.stage) (q43 : (i : ShelfModel.Sample) → Atlas.Land (q18 (q31.run (q42.run i)) (q6 (q17.run (q31.run
                                                                                                                 (q42.run i))))) (q21 (q31.run (q42.run i)))) (q44 : Rep q42.stage K q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                                 StationField) q4 _ z.k _ (fun i => q2 (q17.run (q31.run (q42.run i)))) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx
                                                                                                                 (Rep.reidx (Rep.reidx q3 q17) q31) q42) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _
                                                                                                                 (fun i => q6 (q17.run (q31.run (q42.run i)))) q45 (Rep.reidx (Rep.reidx (Rep.reidx q7 q17) q31) q42) :);
                                                                                                                 have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q31.run (q42.run i)))) q46
                                                                                                                 (Rep.reidx (Rep.reidx (Rep.reidx q9 q17) q31) q42) :); have q48 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q17) q31) q42 :);
                                                                                                                 have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q31.run (q42.run i)))) q47 q48 :);
                                                                                                                 have q50 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i =>
                                                                                                                 q18 (q31.run (q42.run i))) q49 (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ q18 q19 q31) q42) :);
                                                                                                                 have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q50 :);
                                                                                                                 have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q52 _ (fun i => Atlas.Chip (q18 (q31.run
                                                                                                                 (q42.run i)) (q6 (q17.run (q31.run (q42.run i)))))) (@Transfer.Prog.models_empty q42.stage) q51 :);
                                                                                                                 have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q12 _ (fun i => ℝ) q53
                                                                                                                 (@Transfer.tr_std q42.stage Type ℝ) :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q54 :);
                                                                                                                 have q123 := (fun (q56 : Obj.El q57) (q58 : Reidx q42.stage) (q59 : (i : ShelfModel.Sample) → Atlas.Chip (q18 (q31.run (q42.run
                                                                                                                 (q58.run i))) (q6 (q17.run (q31.run (q42.run (q58.run i)))))) → ℝ) (q60 : Rep q58.stage q56 q59) => have q61 := (Rep.reidx
                                                                                                                 (Rep.reidx (Rep.reidx (Rep.reidx q9 q17) q31) q42) q58 :); have q62 := (Rep.reidx (Rep.reidx (Rep.reidx
                                                                                                                 (Rep.reidx q7 q17) q31) q42) q58 :); have q63 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q31) q42) q58 :);
                                                                                                                 have q64 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q31.run (q42.run
                                                                                                                 (q58.run i))))) (@Transfer.Prog.models_empty q58.stage) q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                                 Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q31.run (q42.run (q58.run i))))) q64 q62 :);
                                                                                                                 have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q31.run (q42.run
                                                                                                                 (q58.run i))))) q65 q61 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q31.run
                                                                                                                 (q42.run (q58.run i))))) q66 (Rep.reidx q48 q58) :); have q68 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                                 (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q31.run (q42.run (q58.run i)))) q67
                                                                                                                 (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ q18 q19 q31) q42) q58) :);
                                                                                                                 have q69 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q68 :); have q85 := (Rep.reidx (Rep.reidx
                                                                                                                 (Rep.reidx q22 q31) q42) q58 :); have q121 : (∀ (q70 : Obj.El q52) (q71 : Reidx q58.stage)
                                                                                                                                                    (q72 : (i : ShelfModel.Sample) → Atlas.Chip (k₀ := q2 (q17.run (q31.run (q42.run (q58.run
                                                                                                                                                    (q71.run i)))))) (p := q6 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) (q18 (q31.run
                                                                                                                                                    (q42.run (q58.run (q71.run i)))) (q6 (q17.run (q31.run (q42.run (q58.run
                                                                                                                                                    (q71.run i)))))))), Rep q71.stage (α := fun (i : ShelfModel.Sample) => Atlas.Chip (k₀ := q2
                                                                                                                                                    (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) (p := q6 (q17.run (q31.run (q42.run
                                                                                                                                                    (q58.run (q71.run i)))))) (q18 (q31.run (q42.run (q58.run (q71.run i)))) (q6 (q17.run
                                                                                                                                                    (q31.run (q42.run (q58.run (q71.run i)))))))) q70 q72 → Transfer.Tr q71.stage
                                                                                                                                                    (density z L K q70 = ieval q56 q70) fun (i : ShelfModel.Sample) => HDiv.hDiv (α := ℝ)
                                                                                                                                                    (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) ()
                                                                                                                                                    (Atlas.len (q32 (q42.run (q58.run (q71.run i)))) (q43 (q58.run (q71.run i)))
                                                                                                                                                    (q72 i) / (Atlas.Chip.cell (q72 i)).b)) (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2
                                                                                                                                                    (q17.run (q31.run (q42.run (q58.run (q71.run i)))))).K)) (Nat.cast (Nat.card (q21 (q31.run
                                                                                                                                                    (q42.run (q58.run (q71.run i))))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run
                                                                                                                                                    (q71.run i)))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))))).1.2
                                                                                                                                                    (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) ()
                                                                                                                                                    (Atlas.len (q32 (q42.run (q58.run (q71.run i)))) (q43 (q58.run (q71.run i)))
                                                                                                                                                    (q72 i) / (Atlas.Chip.cell (q72 i)).b)) (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2
                                                                                                                                                    (q17.run (q31.run (q42.run (q58.run (q71.run i)))))).K)) (Nat.cast (Nat.card (q21 (q31.run
                                                                                                                                                    (q42.run (q58.run (q71.run i))))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run
                                                                                                                                                    (q71.run i)))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run
                                                                                                                                                    (q71.run i)))))))).2 = (Sigma.mk (β := fun
                                                                                                                                                    (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type) =>
                                                                                                                                                    Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) =>
                                                                                                                                                    Type))) => ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun
                                                                                                                                                    (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun
                                                                                                                                                    (ρ : (_ : Unit) × Type) => Type)).fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd
                                                                                                                                                    (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) =>
                                                                                                                                                    ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd
                                                                                                                                                    (β := fun (ρ : (_ : Unit) × Type) => Type)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) =>
                                                                                                                                                    Type) (Sigma.mk (β := fun (ρ : Unit) => Type) () (Atlas.Chip (k₀ := q2 (q17.run (q31.run
                                                                                                                                                    (q42.run (q58.run (q71.run i)))))) (p := q6 (q17.run (q31.run (q42.run (q58.run
                                                                                                                                                    (q71.run i)))))) (q18 (q31.run (q42.run (q58.run (q71.run i)))) (q6 (q17.run (q31.run
                                                                                                                                                    (q42.run (q58.run (q71.run i))))))))) ℝ) (q59 (q71.run i)))
                                                                                                                                                    (q72 i) : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun
                                                                                                                                                    (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun
                                                                                                                                                    (ρ : (_ : Unit) × Type) => Type))) × ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) =>
                                                                                                                                                    ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd
                                                                                                                                                    (β := fun (ρ : (_ : Unit) × Type) => Type)).fst (β := fun (ρ : (_ : Unit) × Type) =>
                                                                                                                                                    Type).snd (β := fun (ρ : Unit) => Type)).1.2 (Sigma.mk (β := fun
                                                                                                                                                    (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type) =>
                                                                                                                                                    Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) =>
                                                                                                                                                    Type))) => ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun
                                                                                                                                                    (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun
                                                                                                                                                    (ρ : (_ : Unit) × Type) => Type)).fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd
                                                                                                                                                    (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) =>
                                                                                                                                                    ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd
                                                                                                                                                    (β := fun (ρ : (_ : Unit) × Type) => Type)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) =>
                                                                                                                                                    Type) (Sigma.mk (β := fun (ρ : Unit) => Type) () (Atlas.Chip (k₀ := q2 (q17.run (q31.run
                                                                                                                                                    (q42.run (q58.run (q71.run i)))))) (p := q6 (q17.run (q31.run (q42.run (q58.run
                                                                                                                                                    (q71.run i)))))) (q18 (q31.run (q42.run (q58.run (q71.run i)))) (q6 (q17.run (q31.run
                                                                                                                                                    (q42.run (q58.run (q71.run i))))))))) ℝ) (q59 (q71.run i))) (q72 i)).2) := (fun
                                                                                                                 (q70 : Obj.El q52) (q71 : Reidx q58.stage) (q72 : (i : ShelfModel.Sample) → Atlas.Chip (q18 (q31.run (q42.run (q58.run
                                                                                                                 (q71.run i)))) (q6 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))))) (q73 : Rep q71.stage q70 q72) =>
                                                                                                                 have q74 := (@density._proof_1 qi1 z p q23 L K q70 :); let q75 := (Transfer.Prog.read
                                                                                                                 ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                                                                                 (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ)
                                                                                                                 (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
                                                                                                                 ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                                                                                 (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q52
                                                                                                                 (Transfer.Prog.push ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                                                                                 (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 (Transfer.Prog.push
                                                                                                                 ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type)
                                                                                                                 (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 (Transfer.Prog.push
                                                                                                                 ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2))
                                                                                                                 (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
                                                                                                                 ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ =>
                                                                                                                 (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 (Transfer.Prog.push
                                                                                                                 ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q12 (Transfer.Prog.push
                                                                                                                 ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
                                                                                                                 (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) p) z.n) z.bar)
                                                                                                                 (maps z)) q23) L) K) q70) q12 q74 :); let q76 := (q75 / Cell.freq q70 :);
                                                                                                                 have q77 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q76 (area z) :);
                                                                                                                 have q78 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q75 (Cell.freq q70) :); have q79 := (Transfer.Prog.models_push _
                                                                                                                 (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q31.run (q42.run (q58.run (q71.run i))))))
                                                                                                                 (@Transfer.Prog.models_empty q71.stage) (@Rep.reidx _ q4 _ _ _ q63 q71) :); have q80 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                                 Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) q79 (Rep.reidx q62 q71) :);
                                                                                                                 have q81 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q31.run (q42.run (q58.run
                                                                                                                 (q71.run i)))))) q80 (Rep.reidx q61 q71) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10
                                                                                                                 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) q81 (@Rep.reidx _ q12 _ _ _ (Rep.reidx q48 q58) q71) :);
                                                                                                                 have q83 := (Rep.reidx (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ q18 q19 q31) q42) q58) q71 :);
                                                                                                                 have q84 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i =>
                                                                                                                 q18 (q31.run (q42.run (q58.run (q71.run i))))) q82 q83 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                                                 (GermKit.U.standard Type) _ q23 _ (fun i => q21 (q31.run (q42.run (q58.run (q71.run i))))) q84 (Rep.reidx q85 q71) :);
                                                                                                                 have q87 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 _ L _ (fun i => q32 (q42.run
                                                                                                                 (q58.run (q71.run i)))) q86 (@Rep.reidx _ q34 _ L _ (@Rep.reidx _ q34 _ L _ (@Rep.reidx _ q34 _ L q32 q33 q42) q58) q71) :);
                                                                                                                 have q88 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 _ K _ (fun i => q43 (q58.run
                                                                                                                 (q71.run i))) q87 (@Rep.reidx _ q34 _ K _ (@Rep.reidx _ q34 _ K q43 q44 q58) q71) :); have q89 := (Transfer.Prog.models_push _
                                                                                                                 (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q52 _ q70 _ q72 q88 q73 :);
                                                                                                                 have q90 := (@Transfer.Prog.models_empty q71.stage :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ q74 _ q89 :);
                                                                                                                 have q92 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q75 _ (fun i => Atlas.len (q32 (q42.run (q58.run (q71.run i))))
                                                                                                                 (q43 (q58.run (q71.run i))) (q72 i)) q90 q91 :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                                                 (@Cell.freq._proof_1 qi1 z p q70) _ (@Transfer.Prog.models_push _ _ _ q52 _ q70 _ q72 q84 q73) :);
                                                                                                                 have q94 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (Cell.freq q70) _ (fun i => (Atlas.Chip.cell
                                                                                                                 (q72 i)).b) q92 q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q76 _ (fun i => Atlas.len (q32 (q42.run
                                                                                                                 (q58.run (q71.run i)))) (q43 (q58.run (q71.run i))) (q72 i) / (Atlas.Chip.cell (q72 i)).b)
                                                                                                                 (@Transfer.Prog.models_empty q71.stage) (Transfer.Prog.rep_read _ _ _ _ _ q78 _ q94) :);
                                                                                                                 have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.dg._proof_1 q5) _ (@Transfer.Prog.models_push _
                                                                                                                 (PUnit.{1}) _ q4 _ q5 _ _ q90 (@Rep.reidx _ q4 _ _ _ q63 q71)) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _
                                                                                                                 (NF.dg q5) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))).K)) q90 q101 :);
                                                                                                                 have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q23) _ (@Transfer.Prog.models_push _
                                                                                                                 (PUnit.{1}) _ _ _ q23 _ _ q90 (Rep.reidx q85 q71)) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q97 _
                                                                                                                 (fun i => Nat.card (q21 (q31.run (q42.run (q58.run (q71.run i)))))) q90 q103 :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                                                 (@hnatCast._proof_1 ℝ Real.instNatCast q97) _ q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q98 _
                                                                                                                 (fun i => Nat.cast (Nat.card (q21 (q31.run (q42.run (q58.run (q71.run i))))))) q102 q105 :);
                                                                                                                 have q107 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q99 _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run
                                                                                                                 (q42.run (q58.run (q71.run i)))))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run (q58.run (q71.run i))))))) q90
                                                                                                                 (Transfer.Prog.rep_read _ _ _ _ _ q100 _ q106) :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                                                 (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q90
                                                                                                                 (Rep.reidx q61 q71)) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q96 _ (fun i => Nat.cast (q8 (q17.run
                                                                                                                 (q31.run (q42.run (q58.run (q71.run i))))))) q107 q108 :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                                                 (@instMulHy._proof_1 ℝ Real.instMul q99 q96) _ q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (ent z) _
                                                                                                                 (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))).K) * Nat.cast (Nat.card (q21
                                                                                                                 (q31.run (q42.run (q58.run (q71.run i)))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run (q71.run i))))))) q90 q110 :);
                                                                                                                 have q112 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q96 _ (fun i => Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run
                                                                                                                 (q71.run i))))))) q111 q108 :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul
                                                                                                                 (ent z) q96) _ q112 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (area z) _ (fun i => Nat.cast
                                                                                                                 (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run
                                                                                                                 (q58.run (q71.run i)))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) * Nat.cast (q8 (q17.run (q31.run
                                                                                                                 (q42.run (q58.run (q71.run i))))))) q95 q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                                                 (GermKit.U.standard Type) _ q52 _ (fun i => Atlas.Chip (q18 (q31.run (q42.run (q58.run (q71.run i)))) (q6 (q17.run (q31.run
                                                                                                                 (q42.run (q58.run (q71.run i)))))))) q90 (@Transfer.Prog.rep_readType _ _ _ _ _ q84) :);
                                                                                                                 have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q12 _ (fun i => ℝ) q115
                                                                                                                 (@Transfer.tr_std q71.stage Type ℝ) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q57 _ q56 _ (fun i =>
                                                                                                                 q59 (q71.run i)) q116 (Rep.reidx q60 q71) :); have q118 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                                 ρ.1.1.2) q52 _ q70 _ q72 q117 q73 :); have q119 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                                                 (@ieval._proof_1 q52 q12 q56 q70) _ q118 :); (Transfer.tr_eq _ _ (density z L K q70) (ieval q56 q70) _ _
                                                                                                                 (Transfer.Prog.rep_read _ _ _ _ _ q77 _ q114) q119 :) :); (@Transfer.tr_all q58.stage q52 (fun i => Atlas.Chip (q18 (q31.run
                                                                                                                 (q42.run (q58.run i))) (q6 (q17.run (q31.run (q42.run (q58.run i))))))) (fun i => density z L K i = ieval q56 i) (fun i i_1 =>
                                                                                                                 Atlas.len (q32 (q42.run (q58.run i))) (q43 (q58.run i)) i_1 / (Atlas.Chip.cell i_1).b / (Nat.cast (Module.finrank ℚ (q2
                                                                                                                 (q17.run (q31.run (q42.run (q58.run i))))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run (q58.run i))))) * Nat.cast (q8
                                                                                                                 (q17.run (q31.run (q42.run (q58.run i))))) * Nat.cast (q8 (q17.run (q31.run (q42.run
                                                                                                                 (q58.run i)))))) = q59 i i_1) q69 q121 :) :); have q124 := (@Transfer.tr_ex q42.stage q57 (fun i => Atlas.Chip (q18 (q31.run
                                                                                                                 (q42.run i)) (q6 (q17.run (q31.run (q42.run i))))) → ℝ) (fun f' => ∀ (i : Obj.El q52), density z L K i = ieval f' i)
                                                                                                                 (fun i f' => ∀ (i_1 : Atlas.Chip (q18 (q31.run (q42.run i)) (q6 (q17.run (q31.run (q42.run i)))))), Atlas.len (q32 (q42.run i))
                                                                                                                 (q43 i) i_1 / (Atlas.Chip.cell i_1).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run i)))).K) * Nat.cast
                                                                                                                 (Nat.card (q21 (q31.run (q42.run i)))) * Nat.cast (q8 (q17.run (q31.run (q42.run i)))) * Nat.cast (q8 (q17.run (q31.run
                                                                                                                 (q42.run i))))) = f' i_1) q55 q123 :);
                                                                                                                 have q128 : (∀ (q125 : ShelfModel.Sample), ∃ (f' : Atlas.Chip (q18 (q31.run (q42.run q125)) (q6 (q17.run (q31.run
                                                                                                                   (q42.run q125))))) → ℝ), ∀ (i : Atlas.Chip (q18 (q31.run (q42.run q125)) (q6 (q17.run (q31.run (q42.run q125)))))), Atlas.len
                                                                                                                   (q32 (q42.run q125)) (q43 q125) i / (Atlas.Chip.cell i).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run
                                                                                                                   (q42.run q125)))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run q125)))) * Nat.cast (q8 (q17.run (q31.run
                                                                                                                   (q42.run q125)))) * Nat.cast (q8 (q17.run (q31.run (q42.run q125))))) = f' i) := (fun (q125 : ShelfModel.Sample) =>
                                                                                                                 let q126 := (q17.run (q31.run (q42.run q125)) :); (@q0 (q2 q126) (q6 q126) (q8 q126) (q10 q126) (q18 (q31.run (q42.run q125)))
                                                                                                                 (q21 (q31.run (q42.run q125))) (q32 (q42.run q125)) (q43 q125) :) :); have q129 := (Transfer.finish (Native
                                                                                                                 (density z L K)) _ q124 q128 :); (Transfer.doneBase q42.stage _ q129 :) :); (Transfer.discharge _ _ q34 _ _ q41 q130 :) :);
                                                                                                                 (Transfer.discharge _ _ q34 _ _ q30 q131 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17.stage
                                                                                                                 (Type 1) Type) q132 :) :); (Transfer.discharge _ _ q20 _ _ q16 q134 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                                                 (@Transfer.tr_std q1 Type ℝ) q135 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q137 :) :);
                                                                                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q139 :) :);
                                                                                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q141 :)
                                                                                                               exact Transfer.doneClose _ _ q143); clear p debt_eval K L; intro capture p capture capture capture capture L K); exact ⟨_,fun _ => rfl⟩)).symm

lemma debt_eq (h : K ≤ L) : z.debt K L = z.vol K L := by rw [debt,z.vol_zero h,sub_zero]

lemma debt_nonneg (h : K ≤ L) : 0 ≤ z.debt K L := by rw [z.debt_eq h]; exact z.vol_nonneg ..

lemma debt_neg (K L : z.soil p) : -z.debt K L = z.debt L K := neg_sub ..

lemma debt_self (K : z.soil p) : z.debt K K = 0 := sub_self _

lemma delta_eq (h : K ≤ L) (c) : z.delta K L c = z.density K L c := by
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2)
     (capture_4 : Type) {K L : Atlas.Land (capture_3 p) capture_4}, Atlas.landLe K L → ∀ (c : Atlas.Chip (capture_3 p)), Atlas.len K L c / (Atlas.Chip.cell c).b / (Nat.cast (Module.finrank ℚ capture.K) * Nat.cast
     (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1) - Atlas.len L K c / (Atlas.Chip.cell c).b / (Nat.cast (Module.finrank ℚ capture.K) * Nat.cast
     (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1) = Atlas.len K L c / (Atlas.Chip.cell c).b / (Nat.cast (Module.finrank ℚ capture.K) * Nat.cast (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fixed StationField
      let q5 := z.k
      let q12 := fixed ℝ
      let q20 := atlases z
      let q23 := z.L
      let q34 := parcel z p q23
      have q69 := @instSubHy._proof_1 ℝ Real.instSub (density z K L c) (density z L K c)
      let q70 := Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q12
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty q5) p) z.n) z.bar) (maps z)) q23
      have q71 := @density._proof_1 qi1 z p q23 K L c
      let q72 := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (chip z p) (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 q70 K) L) c) q12 q71
      let q73 := q72 / Cell.freq c
      have q74 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q73 (area z)
      have q75 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q72 (Cell.freq c)
      let q93 : (Hy ℝ) := hnatCast z.n
      let q94 := hcard q23
      let q95 : (Hy ℝ) := hnatCast q94
      let q96 := NF.dg q5 * q95
      have q97 := @instMulHy._proof_1 ℝ Real.instMul (NF.dg q5) q95
      have q113 := @density._proof_1 qi1 z p q23 L K c
      let q114 := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (chip z p) (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 q70 L) K) c) q12 q113
      let q115 := q114 / Cell.freq c
      have q116 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q115 (area z)
      have q117 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q114 (Cell.freq c)
      have q147 := fun (q1 : ShelfModel.Stage) => have q145 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q143 := (fun (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q1 p q6) => have q141 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 z.n q8) => have q14 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q8 q13 q9 :); have q139 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q1 z.bar q10) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ q10 q14 q11 :);
        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q15 :); have q138 := (fun (q17 : Reidx q1) (q18 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q17.run i)) p (q8
        (q17.run i)) (q10 (q17.run i))) (q19 : Rep q17.stage (maps z) q18) => have q24 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run i)) (@Transfer.Prog.models_empty q17.stage)
        (Rep.reidx q3 q17) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run i)) q24 (Rep.reidx q7 q17) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q8 (q17.run i)) q25 (Rep.reidx q9 q17) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run i)) q26 (Rep.reidx q11 q17) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ q18 q27 q19 :); have q136 := (fun (q21 : ShelfModel.Sample → Type) (q22 : Rep q17.stage q23 q21) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q23 _ q21 q28 q22 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q29 :); have q135 := (fun (q31 : Reidx q17.stage)
        (q32 : (i : ShelfModel.Sample) → Atlas.Land (q18 (q31.run i) (q6 (q17.run (q31.run i)))) (q21 (q31.run i))) (q33 : Rep q31.stage K q32) => have q35 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2
        (q17.run (q31.run i))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q3 q17) q31) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q31.run i))) q35 (Rep.reidx
        (Rep.reidx q7 q17) q31) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q31.run i))) q36 (Rep.reidx (Rep.reidx q9 q17) q31) :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q31.run i))) q37 (Rep.reidx (Rep.reidx q11 q17) q31) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18
        (q31.run i)) q38 (@Rep.reidx _ q20 _ _ q18 q19 q31) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q23 _ (fun i => q21 (q31.run i)) q39 (Rep.reidx q22 q31) :);
        have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q40 :); have q134 := (fun (q42 : Reidx q31.stage) (q43 : (i : ShelfModel.Sample) → Atlas.Land (q18 (q31.run (q42.run i)) (q6 (q17.run
        (q31.run (q42.run i))))) (q21 (q31.run (q42.run i)))) (q44 : Rep q42.stage L q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q31.run (q42.run i))))
        (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q31) q42) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q31.run (q42.run i)))) q45 (Rep.reidx
        (Rep.reidx (Rep.reidx q7 q17) q31) q42) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q31.run (q42.run i)))) q46 (Rep.reidx (Rep.reidx (Rep.reidx q9 q17) q31) q42) :);
        have q48 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q17) q31) q42 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q31.run (q42.run i)))) q47 q48 :);
        have q50 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q31.run (q42.run i))) q49 (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ q18 q19 q31) q42) :);
        have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q23 _ (fun i => q21 (q31.run (q42.run i))) q50 (Rep.reidx (Rep.reidx q22 q31) q42) :); have q52 := (Transfer.Prog.models_push _ (fun ρ =>
        Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 _ K _ (fun i => q32 (q42.run i)) q51 (@Rep.reidx _ q34 _ K q32 q33 q42) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 _ L _ q43 q52 q44 :); have q54 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.landLe ρ.1.2 ρ.2) _ _ q53 :); have q133 := (fun (q55 : Reidx q42.stage) (q56 : ∀ (i : ShelfModel.Sample), Atlas.landLe
        (q32 (q42.run (q55.run i))) (q43 (q55.run i))) => have q57 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q17) q31) q42) q55 :); have q58 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q17) q31) q42) q55 :);
        have q59 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q31) q42) q55 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q31.run (q42.run (q55.run i)))))
        (@Transfer.Prog.models_empty q55.stage) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q31.run (q42.run (q55.run i))))) q60 q58 :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q31.run (q42.run (q55.run i))))) q61 q57 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run
        (q31.run (q42.run (q55.run i))))) q62 (Rep.reidx q48 q55) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q31.run (q42.run (q55.run i)))) q63
        (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ q18 q19 q31) q42) q55) :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q64 :); have q82 := (Rep.reidx (Rep.reidx
        (Rep.reidx q22 q31) q42) q55 :); have q132 := (fun (q66 : Reidx q55.stage) (q67 : (i : ShelfModel.Sample) → Atlas.Chip (q18 (q31.run (q42.run (q55.run (q66.run i)))) (q6 (q17.run (q31.run (q42.run (q55.run (q66.run i))))))))
        (q68 : Rep q66.stage c q67) => have q76 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q31.run (q42.run (q55.run (q66.run i)))))) (@Transfer.Prog.models_empty q66.stage)
        (@Rep.reidx _ q4 _ _ _ q59 q66) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q31.run (q42.run (q55.run (q66.run i)))))) q76 (Rep.reidx q58 q66) :);
        have q78 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q31.run (q42.run (q55.run (q66.run i)))))) q77 (Rep.reidx q57 q66) :); have q79 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q31.run (q42.run (q55.run (q66.run i)))))) q78 (@Rep.reidx _ q12 _ _ _ (Rep.reidx q48 q55) q66) :); have q80 := (Rep.reidx (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ _
        (@Rep.reidx _ q20 _ _ q18 q19 q31) q42) q55) q66 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q31.run (q42.run (q55.run
        (q66.run i))))) q79 q80 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q23 _ (fun i => q21 (q31.run (q42.run (q55.run (q66.run i))))) q81 (Rep.reidx q82 q66) :);
        have q84 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 _ K _ (fun i => q32 (q42.run (q55.run (q66.run i)))) q83 (@Rep.reidx _ q34 _ K _ (@Rep.reidx _ q34 _ K _
        (@Rep.reidx _ q34 _ K q32 q33 q42) q55) q66) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 _ L _ (fun i => q43 (q55.run (q66.run i))) q84 (@Rep.reidx _ q34 _ L _
        (@Rep.reidx _ q34 _ L q43 q44 q55) q66) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (chip z p) _ c _ q67 q85 q68 :); have q87 := (@Transfer.Prog.models_empty q66.stage :);
        have q88 := (Transfer.Prog.rep_read _ _ _ _ _ q71 _ q86 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q72 _ (fun i => Atlas.len (q32 (q42.run (q55.run (q66.run i)))) (q43 (q55.run (q66.run i))) (q67 i)) q87 q88 :);
        have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (@Cell.freq._proof_1 qi1 z p c) _ (@Transfer.Prog.models_push _ _ _ _ _ c _ q67 q81 q68) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (Cell.freq c) _ (fun i =>
        (Atlas.Chip.cell (q67 i)).b) q89 q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q73 _ (fun i => Atlas.len (q32 (q42.run (q55.run (q66.run i)))) (q43 (q55.run (q66.run i))) (q67 i) / (Atlas.Chip.cell (q67 i)).b)
        (@Transfer.Prog.models_empty q66.stage) (Transfer.Prog.rep_read _ _ _ _ _ q75 _ q91) :); have q98 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.dg._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ q87
        (@Rep.reidx _ q4 _ _ _ q59 q66)) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (NF.dg q5) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run (q55.run (q66.run i)))))).K)) q87 q98 :);
        have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q23) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q23 _ _ q87 (Rep.reidx q82 q66)) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q94 _
        (fun i => Nat.card (q21 (q31.run (q42.run (q55.run (q66.run i)))))) q87 q100 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q94) _ q101 :); have q103 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q12 _ q95 _ (fun i => Nat.cast (Nat.card (q21 (q31.run (q42.run (q55.run (q66.run i))))))) q99 q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q96 _ (fun i => Nat.cast (Module.finrank ℚ (q2
        (q17.run (q31.run (q42.run (q55.run (q66.run i)))))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run (q55.run (q66.run i))))))) q87 (Transfer.Prog.rep_read _ _ _ _ _ q97 _ q103) :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q87 (Rep.reidx q57 q66)) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q93 _ (fun i => Nat.cast (q8 (q17.run
        (q31.run (q42.run (q55.run (q66.run i))))))) q104 q105 :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q96 q93) _ q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (ent z) _
        (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run (q55.run (q66.run i)))))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run (q55.run (q66.run i)))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q55.run
        (q66.run i))))))) q87 q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q93 _ (fun i => Nat.cast (q8 (q17.run (q31.run (q42.run (q55.run (q66.run i))))))) q108 q105 :);
        have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul (ent z) q93) _ q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (area z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run
        (q31.run (q42.run (q55.run (q66.run i)))))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run (q55.run (q66.run i)))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q55.run (q66.run i)))))) * Nat.cast (q8 (q17.run (q31.run (q42.run
        (q55.run (q66.run i))))))) q92 q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (density z K L c) _ (fun i => Atlas.len (q32 (q42.run (q55.run (q66.run i)))) (q43 (q55.run (q66.run i)))
        (q67 i) / (Atlas.Chip.cell (q67 i)).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run (q55.run (q66.run i)))))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run (q55.run (q66.run i)))))) * Nat.cast (q8 (q17.run (q31.run
        (q42.run (q55.run (q66.run i)))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q55.run (q66.run i)))))))) (@Transfer.Prog.models_empty q66.stage) (Transfer.Prog.rep_read _ _ _ _ _ q74 _ q111) :);
        have q118 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 _ L _ (fun i => q43 (q55.run (q66.run i))) q83 (@Rep.reidx _ q34 _ L _ (@Rep.reidx _ q34 _ L q43 q44 q55) q66) :); have q119 := (Rep.reidx
        (@Rep.reidx _ q34 _ K _ (@Rep.reidx _ q34 _ K q32 q33 q42) q55) q66 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 _ K _ (fun i => q32 (q42.run (q55.run
        (q66.run i)))) q118 q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (chip z p) _ c _ q67 q120 q68 :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _ q113 _ q121 :);
        have q123 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q114 _ (fun i => Atlas.len (q43 (q55.run (q66.run i))) (q32 (q42.run (q55.run (q66.run i)))) (q67 i)) q87 q122 :); have q124 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q12 _ (Cell.freq c) _ (fun i => (Atlas.Chip.cell (q67 i)).b) q123 q90 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q115 _ (fun i => Atlas.len (q43 (q55.run (q66.run i))) (q32 (q42.run (q55.run (q66.run i))))
        (q67 i) / (Atlas.Chip.cell (q67 i)).b) q87 (Transfer.Prog.rep_read _ _ _ _ _ q117 _ q124) :); have q126 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (area z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run
        (q42.run (q55.run (q66.run i)))))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run (q55.run (q66.run i)))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q55.run (q66.run i)))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q55.run
        (q66.run i))))))) q125 q110 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (density z L K c) _ (fun i => Atlas.len (q43 (q55.run (q66.run i))) (q32 (q42.run (q55.run (q66.run i)))) (q67 i) / (Atlas.Chip.cell
        (q67 i)).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run (q55.run (q66.run i)))))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run (q55.run (q66.run i)))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q55.run
        (q66.run i)))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q55.run (q66.run i)))))))) q112 (Transfer.Prog.rep_read _ _ _ _ _ q116 _ q126) :); have q128 := (Transfer.tr_eq _ _ (delta z K L c) (density z K L c) _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q69 _ q127) (Transfer.Prog.rep_read _ _ _ _ _ q74 _ q111) :); have q130 := (fun (q129 : ShelfModel.Sample) => q0 _ _ _ _ _ (q56 (q66.run q129)) (q67 q129) :); (Transfer.doneBase q66.stage _
        (Transfer.finish _ _ q128 q130) :) :); (Transfer.discharge _ _ (chip z p) _ _ q65 q132 :) :); (Transfer.dischargeProof _ _ _ h _ q54 q133 :) :); (Transfer.discharge _ _ q34 _ _ q41 q134 :) :);
        (Transfer.discharge _ _ q34 _ _ q30 q135 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17.stage (Type 1) Type) q136 :) :); (Transfer.discharge _ _ q20 _ _ q16 q138 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℝ) q139 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q141 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q143 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q145 :)
      exact Transfer.doneClose _ _ q147); clear p K L delta_eq h c; intro capture p capture capture capture capture K L h c); rw [Atlas.len,Atlas.len,c.P.len_zero (h c),zero_div,zero_div,sub_zero]


lemma debt_add (h : z.Link K L) (k : z.Link L M) :
    z.debt K L + z.debt L M = z.debt K M := by
  rw [debt_eval,debt_eval,debt_eval,←eval_addNative _ (f := z.delta K L) (g := z.delta L M)
    (by (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2)
           (capture_4 : Type) {K L : Atlas.Land (capture_3 p) capture_4}, ∃ (f' : Atlas.Chip (capture_3 p) → ℝ), ∀ (i : Atlas.Chip (capture_3 p)), Atlas.len K L i / (Atlas.Chip.cell i).b / (Nat.cast (Module.finrank ℚ capture.K) * Nat.cast
           (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1) - Atlas.len L K i / (Atlas.Chip.cell i).b / (Nat.cast (Module.finrank ℚ capture.K) * Nat.cast
           (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1) = f' i from (by
            set_option backward.isDefEq.respectTransparency false in
            rename_i qi1
            let q4 := fixed StationField
            let q5 := z.k
            let q12 := fixed ℝ
            let q20 := atlases z
            let q23 := z.L
            let q34 := parcel z p q23
            let q52 := chip z p
            let q57 := Arr q52 q12
            let q75 := Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
              ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ =>
              ℝ) q12 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
              StationField) q4 Transfer.Prog.empty q5) p) z.n) z.bar) (maps z)) q23
            let q98 : (Hy ℝ) := hnatCast z.n
            let q99 := hcard q23
            let q100 : (Hy ℝ) := hnatCast q99
            let q101 := NF.dg q5 * q100
            have q102 := @instMulHy._proof_1 ℝ Real.instMul (NF.dg q5) q100
            have q161 := fun (q1 : ShelfModel.Stage) => have q159 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q2
              (@Transfer.Prog.models_empty q1) q3 :); have q157 := (fun (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q1 p q6) => have q155 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 z.n q8) =>
              have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q8 q13 q9 :); have q153 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q1 z.bar q10) => have q15 := (Transfer.Prog.models_push _ (fun ρ =>
              ℝ) q12 _ z.bar _ q10 q14 q11 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q15 :); have q152 := (fun (q17 : Reidx q1)
              (q18 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q17.run i)) p (q8 (q17.run i)) (q10 (q17.run i))) (q19 : Rep q17.stage (maps z) q18) => have q24 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _
              (fun i => q2 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q3 q17) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run i)) q24 (Rep.reidx q7 q17) :);
              have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run i)) q25 (Rep.reidx q9 q17) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run i)) q26
              (Rep.reidx q11 q17) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ q18 q27 q19 :); have q150 := (fun (q21 : ShelfModel.Sample → Type)
              (q22 : Rep q17.stage q23 q21) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q23 _ q21 q28 q22 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land
              (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q29 :); have q149 := (fun (q31 : Reidx q17.stage) (q32 : (i : ShelfModel.Sample) → Atlas.Land (q18 (q31.run i) (q6 (q17.run (q31.run i)))) (q21 (q31.run i))) (q33 : Rep q31.stage K q32) =>
              have q35 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q31.run i))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q3 q17) q31) :);
              have q36 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q31.run i))) q35 (Rep.reidx (Rep.reidx q7 q17) q31) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
              (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q31.run i))) q36 (Rep.reidx (Rep.reidx q9 q17) q31) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q31.run i))) q37 (Rep.reidx
              (Rep.reidx q11 q17) q31) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q31.run i)) q38 (@Rep.reidx _ q20 _ _ q18 q19 q31) :);
              have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q23 _ (fun i => q21 (q31.run i)) q39 (Rep.reidx q22 q31) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land
              (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q40 :); have q148 := (fun (q42 : Reidx q31.stage) (q43 : (i : ShelfModel.Sample) → Atlas.Land (q18 (q31.run (q42.run i)) (q6 (q17.run (q31.run (q42.run i))))) (q21 (q31.run (q42.run i))))
              (q44 : Rep q42.stage L q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q31.run (q42.run i)))) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx
              (Rep.reidx q3 q17) q31) q42) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q31.run (q42.run i)))) q45 (Rep.reidx (Rep.reidx (Rep.reidx q7 q17) q31) q42) :);
              have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q31.run (q42.run i)))) q46 (Rep.reidx (Rep.reidx (Rep.reidx q9 q17) q31) q42) :); have q48 := (Rep.reidx (Rep.reidx
              (Rep.reidx q11 q17) q31) q42 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q31.run (q42.run i)))) q47 q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ =>
              (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q31.run (q42.run i))) q49 (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ q18 q19 q31) q42) :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ =>
              Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q50 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q52 _ (fun i => Atlas.Chip (q18 (q31.run (q42.run i)) (q6 (q17.run (q31.run (q42.run i))))))
              (@Transfer.Prog.models_empty q42.stage) q51 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q12 _ (fun i => ℝ) q53 (@Transfer.tr_std q42.stage Type ℝ) :);
              have q55 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q54 :); have q141 := (fun (q56 : Obj.El q57) (q58 : Reidx q42.stage) (q59 : (i : ShelfModel.Sample) → Atlas.Chip (q18 (q31.run (q42.run (q58.run i))) (q6
              (q17.run (q31.run (q42.run (q58.run i)))))) → ℝ) (q60 : Rep q58.stage q56 q59) => have q61 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q17) q31) q42) q58 :); have q62 := (Rep.reidx (Rep.reidx (Rep.reidx
              (Rep.reidx q7 q17) q31) q42) q58 :); have q63 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q31) q42) q58 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q31.run
              (q42.run (q58.run i))))) (@Transfer.Prog.models_empty q58.stage) q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q31.run (q42.run (q58.run i))))) q64 q62 :);
              have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q31.run (q42.run (q58.run i))))) q65 q61 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10
              (q17.run (q31.run (q42.run (q58.run i))))) q66 (Rep.reidx q48 q58) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q31.run (q42.run
              (q58.run i)))) q67 (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ q18 q19 q31) q42) q58) :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q68 :);
              have q87 := (Rep.reidx (Rep.reidx (Rep.reidx q22 q31) q42) q58 :); have q139 : (∀ (q70 : Obj.El q52) (q71 : Reidx q58.stage) (q72 : (i : ShelfModel.Sample) → Atlas.Chip (k₀ := q2 (q17.run (q31.run (q42.run (q58.run
                                                                                   (q71.run i)))))) (p := q6 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) (q18 (q31.run (q42.run (q58.run (q71.run i)))) (q6 (q17.run (q31.run (q42.run
                                                                                   (q58.run (q71.run i)))))))), Rep q71.stage (α := fun (i : ShelfModel.Sample) => Atlas.Chip (k₀ := q2 (q17.run (q31.run (q42.run (q58.run (q71.run i))))))
                                                                                   (p := q6 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) (q18 (q31.run (q42.run (q58.run (q71.run i)))) (q6 (q17.run (q31.run (q42.run (q58.run
                                                                                   (q71.run i)))))))) q70 q72 → Transfer.Tr q71.stage (delta z K L q70 = ieval q56 q70) fun (i : ShelfModel.Sample) => HSub.hSub (α := ℝ) (Sigma.mk (β := fun
                                                                                   (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (Atlas.len (q32 (q42.run (q58.run (q71.run i)))) (q43 (q58.run (q71.run i)))
                                                                                   (q72 i) / (Atlas.Chip.cell (q72 i)).b / (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))).K))
                                                                                   (Nat.cast (Nat.card (q21 (q31.run (q42.run (q58.run (q71.run i))))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) * Nat.cast (q8
                                                                                   (q17.run (q31.run (q42.run (q58.run (q71.run i))))))))) (Atlas.len (q43 (q58.run (q71.run i))) (q32 (q42.run (q58.run (q71.run i))))
                                                                                   (q72 i) / (Atlas.Chip.cell (q72 i)).b / (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))).K))
                                                                                   (Nat.cast (Nat.card (q21 (q31.run (q42.run (q58.run (q71.run i))))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) * Nat.cast (q8
                                                                                   (q17.run (q31.run (q42.run (q58.run (q71.run i))))))))).1.2 (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (Atlas.len
                                                                                   (q32 (q42.run (q58.run (q71.run i)))) (q43 (q58.run (q71.run i))) (q72 i) / (Atlas.Chip.cell (q72 i)).b / (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2
                                                                                   (q17.run (q31.run (q42.run (q58.run (q71.run i)))))).K)) (Nat.cast (Nat.card (q21 (q31.run (q42.run (q58.run (q71.run i))))))) * Nat.cast (q8 (q17.run
                                                                                   (q31.run (q42.run (q58.run (q71.run i)))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run (q71.run i))))))))) (Atlas.len (q43 (q58.run (q71.run i)))
                                                                                   (q32 (q42.run (q58.run (q71.run i)))) (q72 i) / (Atlas.Chip.cell (q72 i)).b / (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run
                                                                                   (q58.run (q71.run i)))))).K)) (Nat.cast (Nat.card (q21 (q31.run (q42.run (q58.run (q71.run i))))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run
                                                                                   (q71.run i)))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run (q71.run i))))))))).2 = (Sigma.mk (β := fun
                                                                                   (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun
                                                                                   (ρ : (_ : Unit) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun
                                                                                   (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type)).fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type))
                                                                                   (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd
                                                                                   (β := fun (ρ : (_ : Unit) × Type) => Type)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Type) (Sigma.mk (β := fun (ρ : Unit) => Type) () (Atlas.Chip
                                                                                   (k₀ := q2 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) (p := q6 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) (q18 (q31.run (q42.run (q58.run
                                                                                   (q71.run i)))) (q6 (q17.run (q31.run (q42.run (q58.run (q71.run i))))))))) ℝ) (q59 (q71.run i))) (q72 i) : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst
                                                                                   (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type))) × ρ.fst (β := fun
                                                                                   (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun
                                                                                   (ρ : (_ : Unit) × Type) => Type)).fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type)).1.2 (Sigma.mk (β := fun
                                                                                   (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun
                                                                                   (ρ : (_ : Unit) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun
                                                                                   (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type)).fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type))
                                                                                   (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd
                                                                                   (β := fun (ρ : (_ : Unit) × Type) => Type)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Type) (Sigma.mk (β := fun (ρ : Unit) => Type) () (Atlas.Chip
                                                                                   (k₀ := q2 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) (p := q6 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) (q18 (q31.run (q42.run (q58.run
                                                                                   (q71.run i)))) (q6 (q17.run (q31.run (q42.run (q58.run (q71.run i))))))))) ℝ) (q59 (q71.run i))) (q72 i)).2) := (fun (q70 : Obj.El q52)
              (q71 : Reidx q58.stage) (q72 : (i : ShelfModel.Sample) → Atlas.Chip (q18 (q31.run (q42.run (q58.run (q71.run i)))) (q6 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))))) (q73 : Rep q71.stage q70 q72) =>
              have q74 := (@instSubHy._proof_1 ℝ Real.instSub (density z K L q70) (density z L K q70) :); have q76 := (@density._proof_1 qi1 z p q23 K L q70 :); let q77 := (Transfer.Prog.read
              ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
              (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
              ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
              (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q52 (Transfer.Prog.push
              ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
              (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
              (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 q75 K) L) q70) q12 q76 :); let q78 := (q77 / Cell.freq q70 :); have q79 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q78 (area z) :);
              have q80 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q77 (Cell.freq q70) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q31.run (q42.run (q58.run
              (q71.run i)))))) (@Transfer.Prog.models_empty q71.stage) (@Rep.reidx _ q4 _ _ _ q63 q71) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q31.run (q42.run (q58.run
              (q71.run i)))))) q81 (Rep.reidx q62 q71) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) q82 (Rep.reidx q61 q71) :);
              have q84 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) q83 (@Rep.reidx _ q12 _ _ _ (Rep.reidx q48 q58) q71) :); have q85 := (Rep.reidx
              (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ q18 q19 q31) q42) q58) q71 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i =>
              q18 (q31.run (q42.run (q58.run (q71.run i))))) q84 q85 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q23 _ (fun i => q21 (q31.run (q42.run (q58.run (q71.run i))))) q86
              (Rep.reidx q87 q71) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 _ K _ (fun i => q32 (q42.run (q58.run (q71.run i)))) q88 (@Rep.reidx _ q34 _ K _ (@Rep.reidx _ q34 _ K _
              (@Rep.reidx _ q34 _ K q32 q33 q42) q58) q71) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 _ L _ (fun i => q43 (q58.run (q71.run i))) q89 (@Rep.reidx _ q34 _ L _
              (@Rep.reidx _ q34 _ L q43 q44 q58) q71) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q52 _ q70 _ q72 q90 q73 :); have q92 := (@Transfer.Prog.models_empty q71.stage :);
              have q93 := (Transfer.Prog.rep_read _ _ _ _ _ q76 _ q91 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q77 _ (fun i => Atlas.len (q32 (q42.run (q58.run (q71.run i)))) (q43 (q58.run (q71.run i)))
              (q72 i)) q92 q93 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@Cell.freq._proof_1 qi1 z p q70) _ (@Transfer.Prog.models_push _ _ _ q52 _ q70 _ q72 q86 q73) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _
              (Cell.freq q70) _ (fun i => (Atlas.Chip.cell (q72 i)).b) q94 q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q78 _ (fun i => Atlas.len (q32 (q42.run (q58.run (q71.run i)))) (q43 (q58.run (q71.run i)))
              (q72 i) / (Atlas.Chip.cell (q72 i)).b) (@Transfer.Prog.models_empty q71.stage) (Transfer.Prog.rep_read _ _ _ _ _ q80 _ q96) :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.dg._proof_1 q5) _ (@Transfer.Prog.models_push _
              (PUnit.{1}) _ q4 _ q5 _ _ q92 (@Rep.reidx _ q4 _ _ _ q63 q71)) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (NF.dg q5) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run (q58.run
              (q71.run i)))))).K)) q92 q103 :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q23) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q23 _ _ q92 (Rep.reidx q87 q71)) :);
              have q106 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q99 _ (fun i => Nat.card (q21 (q31.run (q42.run (q58.run (q71.run i)))))) q92 q105 :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _
              (@hnatCast._proof_1 ℝ Real.instNatCast q99) _ q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q100 _ (fun i => Nat.cast (Nat.card (q21 (q31.run (q42.run (q58.run (q71.run i))))))) q104 q107 :);
              have q109 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q101 _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run (q58.run
              (q71.run i))))))) q92 (Transfer.Prog.rep_read _ _ _ _ _ q102 _ q108) :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q92
              (Rep.reidx q61 q71)) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q98 _ (fun i => Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run (q71.run i))))))) q109 q110 :);
              have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q101 q98) _ q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (ent z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run
              (q31.run (q42.run (q58.run (q71.run i)))))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run (q58.run (q71.run i)))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run (q71.run i))))))) q92 q112 :);
              have q114 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q98 _ (fun i => Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run (q71.run i))))))) q113 q110 :); have q115 := (Transfer.Prog.rep_read _ _ _ _ _
              (@instMulHy._proof_1 ℝ Real.instMul (ent z) q98) _ q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (area z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run (q58.run
              (q71.run i)))))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run (q58.run (q71.run i)))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run
              (q71.run i))))))) q97 q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (density z K L q70) _ (fun i => Atlas.len (q32 (q42.run (q58.run (q71.run i)))) (q43 (q58.run (q71.run i))) (q72 i) / (Atlas.Chip.cell
              (q72 i)).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run (q58.run (q71.run i)))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run
              (q71.run i)))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))))) (@Transfer.Prog.models_empty q71.stage) (Transfer.Prog.rep_read _ _ _ _ _ q79 _ q116) :);
              have q118 := (@density._proof_1 qi1 z p q23 L K q70 :); let q119 := (Transfer.Prog.read
              ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
              (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
              ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
              (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q52 (Transfer.Prog.push
              ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
              (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
              (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 q75 L) K) q70) q12 q118 :); let q120 := (q119 / Cell.freq q70 :); have q121 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q120 (area z) :);
              have q122 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q119 (Cell.freq q70) :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 _ L _ (fun i => q43 (q58.run
              (q71.run i))) q88 (@Rep.reidx _ q34 _ L _ (@Rep.reidx _ q34 _ L q43 q44 q58) q71) :); have q124 := (Rep.reidx (@Rep.reidx _ q34 _ K _ (@Rep.reidx _ q34 _ K q32 q33 q42) q58) q71 :); have q125 := (Transfer.Prog.models_push _
              (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 _ K _ (fun i => q32 (q42.run (q58.run (q71.run i)))) q123 q124 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip
              (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q52 _ q70 _ q72 q125 q73 :); have q127 := (Transfer.Prog.rep_read _ _ _ _ _ q118 _ q126 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q119 _ (fun i => Atlas.len (q43 (q58.run
              (q71.run i))) (q32 (q42.run (q58.run (q71.run i)))) (q72 i)) q92 q127 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (Cell.freq q70) _ (fun i => (Atlas.Chip.cell (q72 i)).b) q128 q95 :);
              have q130 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q120 _ (fun i => Atlas.len (q43 (q58.run (q71.run i))) (q32 (q42.run (q58.run (q71.run i)))) (q72 i) / (Atlas.Chip.cell (q72 i)).b) q92
              (Transfer.Prog.rep_read _ _ _ _ _ q122 _ q129) :); have q131 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (area z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run (q58.run
              (q71.run i)))))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run (q58.run (q71.run i)))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run
              (q71.run i))))))) q130 q115 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (density z L K q70) _ (fun i => Atlas.len (q43 (q58.run (q71.run i))) (q32 (q42.run (q58.run (q71.run i))))
              (q72 i) / (Atlas.Chip.cell (q72 i)).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run (q58.run (q71.run i)))))) * Nat.cast (q8 (q17.run
              (q31.run (q42.run (q58.run (q71.run i)))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))))) q117 (Transfer.Prog.rep_read _ _ _ _ _ q121 _ q131) :); have q133 := (Transfer.Prog.models_push _ (fun ρ =>
              Type) (GermKit.U.standard Type) _ q52 _ (fun i => Atlas.Chip (q18 (q31.run (q42.run (q58.run (q71.run i)))) (q6 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))))) q92 (@Transfer.Prog.rep_readType _ _ _ _ _ q86) :);
              have q134 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q12 _ (fun i => ℝ) q133 (@Transfer.tr_std q71.stage Type ℝ) :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q57 _ q56 _
              (fun i => q59 (q71.run i)) q134 (Rep.reidx q60 q71) :); have q136 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q52 _ q70 _ q72 q135 q73 :); have q137 := (Transfer.Prog.rep_read _ _ _ _ _
              (@ieval._proof_1 q52 q12 q56 q70) _ q136 :); (Transfer.tr_eq _ _ (delta z K L q70) (ieval q56 q70) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q74 _ q132) q137 :) :); (@Transfer.tr_all q58.stage q52 (fun i => Atlas.Chip (q18
              (q31.run (q42.run (q58.run i))) (q6 (q17.run (q31.run (q42.run (q58.run i))))))) (fun i => delta z K L i = ieval q56 i) (fun i i_1 => Atlas.len (q32 (q42.run (q58.run i))) (q43
              (q58.run i)) i_1 / (Atlas.Chip.cell i_1).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run (q58.run i))))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run (q58.run i))))) * Nat.cast (q8 (q17.run (q31.run (q42.run
              (q58.run i))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run i)))))) - Atlas.len (q43 (q58.run i)) (q32 (q42.run (q58.run i))) i_1 / (Atlas.Chip.cell i_1).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run
              (q58.run i))))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run (q58.run i))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run i))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run i)))))) = q59 i i_1) q69 q139 :) :);
              have q142 := (@Transfer.tr_ex q42.stage q57 (fun i => Atlas.Chip (q18 (q31.run (q42.run i)) (q6 (q17.run (q31.run (q42.run i))))) → ℝ) (fun f' => ∀ (i : Obj.El q52), delta z K L i = ieval f' i) (fun i f' => ∀ (i_1 : Atlas.Chip
              (q18 (q31.run (q42.run i)) (q6 (q17.run (q31.run (q42.run i)))))), Atlas.len (q32 (q42.run i)) (q43 i) i_1 / (Atlas.Chip.cell i_1).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run i)))).K) * Nat.cast (Nat.card
              (q21 (q31.run (q42.run i)))) * Nat.cast (q8 (q17.run (q31.run (q42.run i)))) * Nat.cast (q8 (q17.run (q31.run (q42.run i))))) - Atlas.len (q43 i) (q32 (q42.run i)) i_1 / (Atlas.Chip.cell i_1).b / (Nat.cast (Module.finrank ℚ
              (q2 (q17.run (q31.run (q42.run i)))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run i)))) * Nat.cast (q8 (q17.run (q31.run (q42.run i)))) * Nat.cast (q8 (q17.run (q31.run (q42.run i))))) = f' i_1) q55 q141 :);
              have q146 : (∀ (q143 : ShelfModel.Sample), ∃ (f' : Atlas.Chip (q18 (q31.run (q42.run q143)) (q6 (q17.run (q31.run (q42.run q143))))) → ℝ), ∀ (i : Atlas.Chip (q18 (q31.run (q42.run q143)) (q6 (q17.run (q31.run
                (q42.run q143)))))), Atlas.len (q32 (q42.run q143)) (q43 q143) i / (Atlas.Chip.cell i).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run q143)))).K) * Nat.cast (Nat.card (q21 (q31.run
                (q42.run q143)))) * Nat.cast (q8 (q17.run (q31.run (q42.run q143)))) * Nat.cast (q8 (q17.run (q31.run (q42.run q143))))) - Atlas.len (q43 q143) (q32 (q42.run q143)) i / (Atlas.Chip.cell i).b / (Nat.cast (Module.finrank ℚ (q2
                (q17.run (q31.run (q42.run q143)))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run q143)))) * Nat.cast (q8 (q17.run (q31.run (q42.run q143)))) * Nat.cast (q8 (q17.run (q31.run (q42.run q143))))) = f' i) := (fun
              (q143 : ShelfModel.Sample) => let q144 := (q17.run (q31.run (q42.run q143)) :); (@q0 (q2 q144) (q6 q144) (q8 q144) (q10 q144) (q18 (q31.run (q42.run q143))) (q21 (q31.run (q42.run q143))) (q32 (q42.run q143)) (q43 q143) :) :);
              have q147 := (Transfer.finish (Native (delta z K L)) _ q142 q146 :); (Transfer.doneBase q42.stage _ q147 :) :); (Transfer.discharge _ _ q34 _ _ q41 q148 :) :); (Transfer.discharge _ _ q34 _ _ q30 q149 :) :);
              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17.stage (Type 1) Type) q150 :) :); (Transfer.discharge _ _ q20 _ _ q16 q152 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q153 :) :);
              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q155 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q157 :) :);
              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q159 :)
            exact Transfer.doneClose _ _ q161); clear p K L M debt_add h k; intro capture p capture capture capture capture K L); exact ⟨_,fun _ => rfl⟩) (by 
                                                 (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2)
                                                    (capture_4 : Type) {L M : Atlas.Land (capture_3 p) capture_4}, ∃ (f' : Atlas.Chip (capture_3 p) → ℝ), ∀ (i : Atlas.Chip (capture_3 p)), Atlas.len L M i / (Atlas.Chip.cell i).b / (Nat.cast
                                                    (Module.finrank ℚ capture.K) * Nat.cast (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1) - Atlas.len M L i / (Atlas.Chip.cell i).b / (Nat.cast
                                                    (Module.finrank ℚ capture.K) * Nat.cast (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1) = f' i from (by
                                                     set_option backward.isDefEq.respectTransparency false in
                                                     rename_i qi1
                                                     let q4 := fixed StationField
                                                     let q5 := z.k
                                                     let q12 := fixed ℝ
                                                     let q20 := atlases z
                                                     let q23 := z.L
                                                     let q34 := parcel z p q23
                                                     let q52 := chip z p
                                                     let q57 := Arr q52 q12
                                                     let q75 := Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type)
                                                       (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20
                                                       (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q12 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ)
                                                       (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                       StationField) q4 Transfer.Prog.empty q5) p) z.n) z.bar) (maps z)) q23
                                                     let q98 : (Hy ℝ) := hnatCast z.n
                                                     let q99 := hcard q23
                                                     let q100 : (Hy ℝ) := hnatCast q99
                                                     let q101 := NF.dg q5 * q100
                                                     have q102 := @instMulHy._proof_1 ℝ Real.instMul (NF.dg q5) q100
                                                     have q161 := fun (q1 : ShelfModel.Stage) => have q159 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                                       StationField) q4 _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q157 := (fun (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q1 p q6) => have q155 := (fun
                                                       (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 z.n q8) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q8 q13 q9 :); have q153 := (fun
                                                       (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q1 z.bar q10) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ q10 q14 q11 :); have q16 := (Transfer.Prog.rep_readType _
                                                       (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q15 :); have q152 := (fun (q17 : Reidx q1) (q18 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q17.run i)) p (q8
                                                       (q17.run i)) (q10 (q17.run i))) (q19 : Rep q17.stage (maps z) q18) => have q24 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run i))
                                                       (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q3 q17) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run i)) q24
                                                       (Rep.reidx q7 q17) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run i)) q25 (Rep.reidx q9 q17) :);
                                                       have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run i)) q26 (Rep.reidx q11 q17) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
                                                       (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ q18 q27 q19 :); have q150 := (fun (q21 : ShelfModel.Sample → Type) (q22 : Rep q17.stage q23 q21) =>
                                                       have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q23 _ q21 q28 q22 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land
                                                       (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q29 :); have q149 := (fun (q31 : Reidx q17.stage) (q32 : (i : ShelfModel.Sample) → Atlas.Land (q18 (q31.run i) (q6 (q17.run (q31.run i)))) (q21
                                                       (q31.run i))) (q33 : Rep q31.stage L q32) => have q35 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q31.run i)))
                                                       (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q3 q17) q31) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run
                                                       (q31.run i))) q35 (Rep.reidx (Rep.reidx q7 q17) q31) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q31.run i))) q36 (Rep.reidx
                                                       (Rep.reidx q9 q17) q31) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q31.run i))) q37 (Rep.reidx (Rep.reidx q11 q17) q31) :);
                                                       have q39 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q31.run i)) q38 (@Rep.reidx _ q20 _ _ q18 q19 q31) :);
                                                       have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q23 _ (fun i => q21 (q31.run i)) q39 (Rep.reidx q22 q31) :);
                                                       have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q40 :); have q148 := (fun (q42 : Reidx q31.stage) (q43 : (i : ShelfModel.Sample) → Atlas.Land
                                                       (q18 (q31.run (q42.run i)) (q6 (q17.run (q31.run (q42.run i))))) (q21 (q31.run (q42.run i)))) (q44 : Rep q42.stage M q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ =>
                                                       StationField) q4 _ z.k _ (fun i => q2 (q17.run (q31.run (q42.run i)))) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q31) q42) :);
                                                       have q46 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q31.run (q42.run i)))) q45 (Rep.reidx (Rep.reidx (Rep.reidx q7 q17) q31) q42) :);
                                                       have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q31.run (q42.run i)))) q46 (Rep.reidx (Rep.reidx (Rep.reidx q9 q17) q31) q42) :);
                                                       have q48 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q17) q31) q42 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q31.run
                                                       (q42.run i)))) q47 q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q31.run (q42.run i))) q49
                                                       (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ q18 q19 q31) q42) :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q50 :);
                                                       have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q52 _ (fun i => Atlas.Chip (q18 (q31.run (q42.run i)) (q6 (q17.run (q31.run (q42.run i))))))
                                                       (@Transfer.Prog.models_empty q42.stage) q51 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q12 _ (fun i => ℝ) q53
                                                       (@Transfer.tr_std q42.stage Type ℝ) :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q54 :); have q141 := (fun (q56 : Obj.El q57) (q58 : Reidx q42.stage)
                                                       (q59 : (i : ShelfModel.Sample) → Atlas.Chip (q18 (q31.run (q42.run (q58.run i))) (q6 (q17.run (q31.run (q42.run (q58.run i)))))) → ℝ) (q60 : Rep q58.stage q56 q59) =>
                                                       have q61 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q17) q31) q42) q58 :); have q62 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q17) q31) q42) q58 :);
                                                       have q63 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q31) q42) q58 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run
                                                       (q31.run (q42.run (q58.run i))))) (@Transfer.Prog.models_empty q58.stage) q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run
                                                       (q31.run (q42.run (q58.run i))))) q64 q62 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q31.run (q42.run (q58.run i))))) q65 q61 :);
                                                       have q67 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q31.run (q42.run (q58.run i))))) q66 (Rep.reidx q48 q58) :);
                                                       have q68 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q31.run (q42.run (q58.run i)))) q67
                                                       (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ q18 q19 q31) q42) q58) :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip
                                                       (ρ.2 ρ.1.1.1.2)) _ _ q68 :); have q87 := (Rep.reidx (Rep.reidx (Rep.reidx q22 q31) q42) q58 :);
                                                       have q139 : (∀ (q70 : Obj.El q52) (q71 : Reidx q58.stage) (q72 : (i : ShelfModel.Sample) → Atlas.Chip (k₀ := q2 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) (p := q6 (q17.run
                                                         (q31.run (q42.run (q58.run (q71.run i)))))) (q18 (q31.run (q42.run (q58.run (q71.run i)))) (q6 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))))), Rep q71.stage (α := fun
                                                         (i : ShelfModel.Sample) => Atlas.Chip (k₀ := q2 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) (p := q6 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) (q18 (q31.run
                                                         (q42.run (q58.run (q71.run i)))) (q6 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))))) q70 q72 → Transfer.Tr q71.stage (delta z L M q70 = ieval q56 q70) fun
                                                         (i : ShelfModel.Sample) => HSub.hSub (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (Atlas.len (q32 (q42.run (q58.run (q71.run i))))
                                                         (q43 (q58.run (q71.run i))) (q72 i) / (Atlas.Chip.cell (q72 i)).b / (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))).K))
                                                         (Nat.cast (Nat.card (q21 (q31.run (q42.run (q58.run (q71.run i))))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) * Nat.cast (q8 (q17.run (q31.run (q42.run
                                                         (q58.run (q71.run i))))))))) (Atlas.len (q43 (q58.run (q71.run i))) (q32 (q42.run (q58.run (q71.run i)))) (q72 i) / (Atlas.Chip.cell (q72 i)).b / (HMul.hMul (α := ℝ) (Nat.cast
                                                         (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))).K)) (Nat.cast (Nat.card (q21 (q31.run (q42.run (q58.run (q71.run i))))))) * Nat.cast (q8 (q17.run (q31.run
                                                         (q42.run (q58.run (q71.run i)))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run (q71.run i))))))))).1.2 (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun
                                                         (ρ : Unit) => ℝ) () (Atlas.len (q32 (q42.run (q58.run (q71.run i)))) (q43 (q58.run (q71.run i))) (q72 i) / (Atlas.Chip.cell (q72 i)).b / (HMul.hMul (α := ℝ) (Nat.cast
                                                         (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))).K)) (Nat.cast (Nat.card (q21 (q31.run (q42.run (q58.run (q71.run i))))))) * Nat.cast (q8 (q17.run (q31.run
                                                         (q42.run (q58.run (q71.run i)))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run (q71.run i))))))))) (Atlas.len (q43 (q58.run (q71.run i))) (q32 (q42.run (q58.run (q71.run i))))
                                                         (q72 i) / (Atlas.Chip.cell (q72 i)).b / (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))).K)) (Nat.cast (Nat.card (q21 (q31.run
                                                         (q42.run (q58.run (q71.run i))))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run
                                                         (q71.run i))))))))).2 = (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd
                                                         (β := fun (ρ : (_ : Unit) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) =>
                                                         Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type)).fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun
                                                         (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type))
                                                         (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Type) (Sigma.mk (β := fun (ρ : Unit) => Type) () (Atlas.Chip (k₀ := q2 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) (p := q6
                                                         (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) (q18 (q31.run (q42.run (q58.run (q71.run i)))) (q6 (q17.run (q31.run (q42.run (q58.run (q71.run i))))))))) ℝ) (q59 (q71.run i)))
                                                         (q72 i) : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) =>
                                                         Type))) × ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun
                                                         (ρ : (_ : Unit) × Type) => Type)).fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type)).1.2 (Sigma.mk (β := fun
                                                         (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type))) =>
                                                         ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) =>
                                                         Type)).fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun
                                                         (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Type) (Sigma.mk
                                                         (β := fun (ρ : Unit) => Type) () (Atlas.Chip (k₀ := q2 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) (p := q6 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) (q18 (q31.run
                                                         (q42.run (q58.run (q71.run i)))) (q6 (q17.run (q31.run (q42.run (q58.run (q71.run i))))))))) ℝ) (q59 (q71.run i))) (q72 i)).2) := (fun (q70 : Obj.El q52) (q71 : Reidx q58.stage)
                                                       (q72 : (i : ShelfModel.Sample) → Atlas.Chip (q18 (q31.run (q42.run (q58.run (q71.run i)))) (q6 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))))) (q73 : Rep q71.stage q70 q72) =>
                                                       have q74 := (@instSubHy._proof_1 ℝ Real.instSub (density z L M q70) (density z M L q70) :); have q76 := (@density._proof_1 qi1 z p q23 L M q70 :); let q77 := (Transfer.Prog.read
                                                       ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                       (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
                                                       ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                       (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q52 (Transfer.Prog.push
                                                       ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2)
                                                       (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 (Transfer.Prog.push
                                                       ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
                                                       (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 q75 L) M) q70) q12 q76 :); let q78 := (q77 / Cell.freq q70 :); have q79 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q78 (area z) :);
                                                       have q80 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q77 (Cell.freq q70) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run
                                                       (q31.run (q42.run (q58.run (q71.run i)))))) (@Transfer.Prog.models_empty q71.stage) (@Rep.reidx _ q4 _ _ _ q63 q71) :); have q82 := (Transfer.Prog.models_push _ (fun ρ =>
                                                       Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) q81 (Rep.reidx q62 q71) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                       (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) q82 (Rep.reidx q61 q71) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _
                                                       (fun i => q10 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) q83 (@Rep.reidx _ q12 _ _ _ (Rep.reidx q48 q58) q71) :); have q85 := (Rep.reidx (@Rep.reidx _ q20 _ _ _
                                                       (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ q18 q19 q31) q42) q58) q71 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _
                                                       (maps z) _ (fun i => q18 (q31.run (q42.run (q58.run (q71.run i))))) q84 q85 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q23 _ (fun i => q21
                                                       (q31.run (q42.run (q58.run (q71.run i))))) q86 (Rep.reidx q87 q71) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 _ L _ (fun i => q32
                                                       (q42.run (q58.run (q71.run i)))) q88 (@Rep.reidx _ q34 _ L _ (@Rep.reidx _ q34 _ L _ (@Rep.reidx _ q34 _ L q32 q33 q42) q58) q71) :); have q90 := (Transfer.Prog.models_push _ (fun ρ =>
                                                       Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 _ M _ (fun i => q43 (q58.run (q71.run i))) q89 (@Rep.reidx _ q34 _ M _ (@Rep.reidx _ q34 _ M q43 q44 q58) q71) :);
                                                       have q91 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q52 _ q70 _ q72 q90 q73 :); have q92 := (@Transfer.Prog.models_empty q71.stage :);
                                                       have q93 := (Transfer.Prog.rep_read _ _ _ _ _ q76 _ q91 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q77 _ (fun i => Atlas.len (q32 (q42.run (q58.run (q71.run i))))
                                                       (q43 (q58.run (q71.run i))) (q72 i)) q92 q93 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@Cell.freq._proof_1 qi1 z p q70) _
                                                       (@Transfer.Prog.models_push _ _ _ q52 _ q70 _ q72 q86 q73) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (Cell.freq q70) _ (fun i => (Atlas.Chip.cell
                                                       (q72 i)).b) q94 q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q78 _ (fun i => Atlas.len (q32 (q42.run (q58.run (q71.run i)))) (q43 (q58.run (q71.run i)))
                                                       (q72 i) / (Atlas.Chip.cell (q72 i)).b) (@Transfer.Prog.models_empty q71.stage) (Transfer.Prog.rep_read _ _ _ _ _ q80 _ q96) :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _
                                                       (NF.dg._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ q92 (@Rep.reidx _ q4 _ _ _ q63 q71)) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _
                                                       (NF.dg q5) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))).K)) q92 q103 :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _
                                                       (hcard._proof_1 q23) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q23 _ _ q92 (Rep.reidx q87 q71)) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q99 _
                                                       (fun i => Nat.card (q21 (q31.run (q42.run (q58.run (q71.run i)))))) q92 q105 :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q99) _ q106 :);
                                                       have q108 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q100 _ (fun i => Nat.cast (Nat.card (q21 (q31.run (q42.run (q58.run (q71.run i))))))) q104 q107 :);
                                                       have q109 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q101 _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))).K) * Nat.cast (Nat.card
                                                       (q21 (q31.run (q42.run (q58.run (q71.run i))))))) q92 (Transfer.Prog.rep_read _ _ _ _ _ q102 _ q108) :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _
                                                       (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q92 (Rep.reidx q61 q71)) :); have q111 := (Transfer.Prog.models_push _ (fun ρ =>
                                                       ℝ) q12 _ q98 _ (fun i => Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run (q71.run i))))))) q109 q110 :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _
                                                       (@instMulHy._proof_1 ℝ Real.instMul q101 q98) _ q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (ent z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run
                                                       (q31.run (q42.run (q58.run (q71.run i)))))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run (q58.run (q71.run i)))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run
                                                       (q71.run i))))))) q92 q112 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q98 _ (fun i => Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run
                                                       (q71.run i))))))) q113 q110 :); have q115 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul (ent z) q98) _ q114 :); have q116 := (Transfer.Prog.models_push _
                                                       (fun ρ => ℝ) q12 _ (area z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run (q58.run
                                                       (q71.run i)))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run (q71.run i))))))) q97 q115 :);
                                                       have q117 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (density z L M q70) _ (fun i => Atlas.len (q32 (q42.run (q58.run (q71.run i)))) (q43 (q58.run (q71.run i)))
                                                       (q72 i) / (Atlas.Chip.cell (q72 i)).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run (q58.run
                                                       (q71.run i)))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run (q71.run i))))))))
                                                       (@Transfer.Prog.models_empty q71.stage) (Transfer.Prog.rep_read _ _ _ _ _ q79 _ q116) :); have q118 := (@density._proof_1 qi1 z p q23 M L q70 :); let q119 := (Transfer.Prog.read
                                                       ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                       (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
                                                       ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                       (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q52 (Transfer.Prog.push
                                                       ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2)
                                                       (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 (Transfer.Prog.push
                                                       ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
                                                       (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 q75 M) L) q70) q12 q118 :); let q120 := (q119 / Cell.freq q70 :); have q121 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q120 (area z) :);
                                                       have q122 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q119 (Cell.freq q70) :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land
                                                       (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 _ M _ (fun i => q43 (q58.run (q71.run i))) q88 (@Rep.reidx _ q34 _ M _ (@Rep.reidx _ q34 _ M q43 q44 q58) q71) :); have q124 := (Rep.reidx
                                                       (@Rep.reidx _ q34 _ L _ (@Rep.reidx _ q34 _ L q32 q33 q42) q58) q71 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 _ L _ (fun i =>
                                                       q32 (q42.run (q58.run (q71.run i)))) q123 q124 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q52 _ q70 _ q72 q125 q73 :);
                                                       have q127 := (Transfer.Prog.rep_read _ _ _ _ _ q118 _ q126 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q119 _ (fun i => Atlas.len (q43 (q58.run (q71.run i))) (q32
                                                       (q42.run (q58.run (q71.run i)))) (q72 i)) q92 q127 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (Cell.freq q70) _ (fun i => (Atlas.Chip.cell (q72 i)).b) q128 q95 :);
                                                       have q130 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q120 _ (fun i => Atlas.len (q43 (q58.run (q71.run i))) (q32 (q42.run (q58.run (q71.run i)))) (q72 i) / (Atlas.Chip.cell
                                                       (q72 i)).b) q92 (Transfer.Prog.rep_read _ _ _ _ _ q122 _ q129) :); have q131 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (area z) _ (fun i => Nat.cast (Module.finrank ℚ (q2
                                                       (q17.run (q31.run (q42.run (q58.run (q71.run i)))))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run (q58.run (q71.run i)))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run
                                                       (q71.run i)))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run (q71.run i))))))) q130 q115 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (density z M L q70) _
                                                       (fun i => Atlas.len (q43 (q58.run (q71.run i))) (q32 (q42.run (q58.run (q71.run i)))) (q72 i) / (Atlas.Chip.cell (q72 i)).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run
                                                       (q58.run (q71.run i)))))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run (q58.run (q71.run i)))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))) * Nat.cast (q8
                                                       (q17.run (q31.run (q42.run (q58.run (q71.run i)))))))) q117 (Transfer.Prog.rep_read _ _ _ _ _ q121 _ q131) :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                       (GermKit.U.standard Type) _ q52 _ (fun i => Atlas.Chip (q18 (q31.run (q42.run (q58.run (q71.run i)))) (q6 (q17.run (q31.run (q42.run (q58.run (q71.run i)))))))) q92
                                                       (@Transfer.Prog.rep_readType _ _ _ _ _ q86) :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q12 _ (fun i => ℝ) q133
                                                       (@Transfer.tr_std q71.stage Type ℝ) :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q57 _ q56 _ (fun i => q59 (q71.run i)) q134 (Rep.reidx q60 q71) :);
                                                       have q136 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q52 _ q70 _ q72 q135 q73 :); have q137 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q52 q12 q56 q70) _ q136 :);
                                                       (Transfer.tr_eq _ _ (delta z L M q70) (ieval q56 q70) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q74 _ q132) q137 :) :); (@Transfer.tr_all q58.stage q52 (fun i => Atlas.Chip (q18 (q31.run
                                                       (q42.run (q58.run i))) (q6 (q17.run (q31.run (q42.run (q58.run i))))))) (fun i => delta z L M i = ieval q56 i) (fun i i_1 => Atlas.len (q32 (q42.run (q58.run i))) (q43
                                                       (q58.run i)) i_1 / (Atlas.Chip.cell i_1).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run (q58.run i))))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run
                                                       (q58.run i))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run i))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run i)))))) - Atlas.len (q43 (q58.run i)) (q32 (q42.run
                                                       (q58.run i))) i_1 / (Atlas.Chip.cell i_1).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run (q58.run i))))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run
                                                       (q58.run i))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run i))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q58.run i)))))) = q59 i i_1) q69 q139 :) :);
                                                       have q142 := (@Transfer.tr_ex q42.stage q57 (fun i => Atlas.Chip (q18 (q31.run (q42.run i)) (q6 (q17.run (q31.run (q42.run i))))) → ℝ) (fun f' =>
                                                       ∀ (i : Obj.El q52), delta z L M i = ieval f' i) (fun i f' => ∀ (i_1 : Atlas.Chip (q18 (q31.run (q42.run i)) (q6 (q17.run (q31.run (q42.run i)))))), Atlas.len (q32 (q42.run i))
                                                       (q43 i) i_1 / (Atlas.Chip.cell i_1).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run i)))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run i)))) * Nat.cast (q8 (q17.run
                                                       (q31.run (q42.run i)))) * Nat.cast (q8 (q17.run (q31.run (q42.run i))))) - Atlas.len (q43 i) (q32 (q42.run i)) i_1 / (Atlas.Chip.cell i_1).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run
                                                       (q31.run (q42.run i)))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run i)))) * Nat.cast (q8 (q17.run (q31.run (q42.run i)))) * Nat.cast (q8 (q17.run (q31.run
                                                       (q42.run i))))) = f' i_1) q55 q141 :); have q146 : (∀ (q143 : ShelfModel.Sample), ∃ (f' : Atlas.Chip (q18 (q31.run (q42.run q143)) (q6 (q17.run (q31.run
                                                                                                (q42.run q143))))) → ℝ), ∀ (i : Atlas.Chip (q18 (q31.run (q42.run q143)) (q6 (q17.run (q31.run (q42.run q143)))))), Atlas.len (q32
                                                                                                (q42.run q143)) (q43 q143) i / (Atlas.Chip.cell i).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run q143)))).K) * Nat.cast
                                                                                                (Nat.card (q21 (q31.run (q42.run q143)))) * Nat.cast (q8 (q17.run (q31.run (q42.run q143)))) * Nat.cast (q8 (q17.run (q31.run
                                                                                                (q42.run q143))))) - Atlas.len (q43 q143) (q32 (q42.run q143)) i / (Atlas.Chip.cell i).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run
                                                                                                (q42.run q143)))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run q143)))) * Nat.cast (q8 (q17.run (q31.run (q42.run q143)))) * Nat.cast (q8
                                                                                                (q17.run (q31.run (q42.run q143))))) = f' i) := (fun (q143 : ShelfModel.Sample) => let q144 := (q17.run (q31.run (q42.run q143)) :); (@q0
                                                       (q2 q144) (q6 q144) (q8 q144) (q10 q144) (q18 (q31.run (q42.run q143))) (q21 (q31.run (q42.run q143))) (q32 (q42.run q143)) (q43 q143) :) :); have q147 := (Transfer.finish (Native
                                                       (delta z L M)) _ q142 q146 :); (Transfer.doneBase q42.stage _ q147 :) :); (Transfer.discharge _ _ q34 _ _ q41 q148 :) :); (Transfer.discharge _ _ q34 _ _ q30 q149 :) :);
                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17.stage (Type 1) Type) q150 :) :); (Transfer.discharge _ _ q20 _ _ q16 q152 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                       (@Transfer.tr_std q1 Type ℝ) q153 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q155 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                       (@Transfer.tr_std q1 Type Nat.Primes) q157 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q159 :)
                                                     exact Transfer.doneClose _ _ q161); clear p K L M debt_add h k; intro capture p capture capture capture capture L M); exact ⟨_,fun _ => rfl⟩)]
  congr 1; funext c
  unfold delta density
  simp only [←sub_div,←add_div]
  congr 2
  (suffices q0 : ∀ (capture : StationField), ∀ {x11 : Nat.Primes}, ∀ (x12 : ℕ), ∀ (x13 : ℝ), ∀ (x14 : (p : Nat.Primes) → Atlas capture p x12 x13), ∀ (x15 : Type), ∀ {x16 : Atlas.Land (x14 x11) x15}, ∀ {x17 : Atlas.Land (x14 x11) x15}, (Atlas.Link x16 x17) → ∀ {x19 : Atlas.Land (x14 x11) x15}, (Atlas.Link x17 x19) → ∀ (x21 : Atlas.Chip
     (x14 x11)), @Eq ℝ (@HAdd.hAdd ℝ ℝ ℝ (@instHAdd ℝ Real.instField.toDivisionRing.toAdd) (@HSub.hSub ℝ ℝ ℝ (@instHSub ℝ Real.instDivisionRing.toAddGroupWithOne.toAddGroup.toSub) (Atlas.len x16 x17 x21) (Atlas.len x17 x16 x21))
     (@HSub.hSub ℝ ℝ ℝ (@instHSub ℝ Real.instDivisionRing.toAddGroupWithOne.toAddGroup.toSub) (Atlas.len x17 x19 x21) (Atlas.len x19 x17 x21))) (@HSub.hSub ℝ ℝ ℝ (@instHSub ℝ Real.instDivisionRing.toAddGroupWithOne.toAddGroup.toSub)
     (Atlas.len x16 x19 x21) (Atlas.len x19 x16 x21)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fixed StationField
      let q11 := fixed ℝ
      let q19 := atlases z
      let q20 := maps z
      let q23 := z.L
      let q34 := parcel z p q23
      let q92 := chip z p
      let q93 := Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q11
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q20) q23
      let q94 := Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 q93 K
      have q95 := @density._proof_1 qi1 z p q23 K L c
      let q96 := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q92 (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 q94 L) c) q11 q95
      let q97 := Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 q93 L
      have q98 := @density._proof_1 qi1 z p q23 L K c
      let q99 := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q92 (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 q97 K) c) q11 q98
      let q100 := q96 - q99
      have q101 := @density._proof_1 qi1 z p q23 L M c
      let q102 := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q92 (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 q97 M) c) q11 q101
      let q103 := Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 q93 M
      have q104 := @density._proof_1 qi1 z p q23 M L c
      let q105 := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q92 (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 q103 L) c) q11 q104
      let q106 := q102 - q105
      have q107 := @instAddHy._proof_1 ℝ Real.instField.toDivisionRing.toAdd q100 q106
      have q108 := @instSubHy._proof_1 ℝ Real.instDivisionRing.toAddGroupWithOne.toAddGroup.toSub q96 q99
      have q126 := @instSubHy._proof_1 ℝ Real.instDivisionRing.toAddGroupWithOne.toAddGroup.toSub q102 q105
      have q135 := @density._proof_1 qi1 z p q23 K M c
      let q136 := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q92 (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 q94 M) c) q11 q135
      have q137 := @density._proof_1 qi1 z p q23 M K c
      let q138 := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q92 (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 q103 K) c) q11 q137
      have q139 := @instSubHy._proof_1 ℝ Real.instDivisionRing.toAddGroupWithOne.toAddGroup.toSub q136 q138
      have q166 := fun (q1 : ShelfModel.Stage) => have q164 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q162 := (fun (q5 : ShelfModel.Sample → Nat.Primes) (q6 : Rep q1 p q5) => have q160 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 z.n q7) => have q13 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q7 q12 q8 :); have q158 := (fun (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q1 z.bar q9) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ q9 q13 q10 :);
        have q15 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q14 :); have q157 := (fun (q16 : Reidx q1) (q17 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q16.run i)) p (q7
        (q16.run i)) (q9 (q16.run i))) (q18 : Rep q16.stage q20 q17) => have q24 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16) :);
        have q25 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run i)) q24 (Rep.reidx q6 q16) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run i)) q25
        (Rep.reidx q8 q16) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run i)) q26 (Rep.reidx q10 q16) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ q17 q27 q18 :); have q155 := (fun (q21 : ShelfModel.Sample → Type) (q22 : Rep q16.stage q23 q21) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q23 _ q21 q28 q22 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q29 :); have q154 := (fun (q31 : Reidx q16.stage)
        (q32 : (i : ShelfModel.Sample) → Atlas.Land (q17 (q31.run i) (q5 (q16.run (q31.run i)))) (q21 (q31.run i))) (q33 : Rep q31.stage K q32) => have q35 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2
        (q16.run (q31.run i))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q3 q16) q31) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q31.run i))) q35 (Rep.reidx
        (Rep.reidx q6 q16) q31) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q31.run i))) q36 (Rep.reidx (Rep.reidx q8 q16) q31) :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q31.run i))) q37 (Rep.reidx (Rep.reidx q10 q16) q31) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q17
        (q31.run i)) q38 (@Rep.reidx _ q19 _ q20 q17 q18 q31) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q23 _ (fun i => q21 (q31.run i)) q39 (Rep.reidx q22 q31) :);
        have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q40 :); have q153 := (fun (q42 : Reidx q31.stage) (q43 : (i : ShelfModel.Sample) → Atlas.Land (q17 (q31.run (q42.run i)) (q5 (q16.run
        (q31.run (q42.run i))))) (q21 (q31.run (q42.run i)))) (q44 : Rep q42.stage L q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run (q31.run (q42.run i))))
        (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q16) q31) q42) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q31.run (q42.run i)))) q45 (Rep.reidx
        (Rep.reidx (Rep.reidx q6 q16) q31) q42) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q31.run (q42.run i)))) q46 (Rep.reidx (Rep.reidx (Rep.reidx q8 q16) q31) q42) :);
        have q48 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q16) q31) q42 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q31.run (q42.run i)))) q47 q48 :);
        have q50 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q17 (q31.run (q42.run i))) q49 (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 q17 q18 q31) q42) :);
        have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q23 _ (fun i => q21 (q31.run (q42.run i))) q50 (Rep.reidx (Rep.reidx q22 q31) q42) :); have q52 := (Transfer.Prog.models_push _ (fun ρ =>
        Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 _ K _ (fun i => q32 (q42.run i)) q51 (@Rep.reidx _ q34 _ K q32 q33 q42) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 _ L _ q43 q52 q44 :); have q54 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.Link ρ.1.2 ρ.2) _ _ q53 :); have q152 := (fun (q55 : Reidx q42.stage) (q56 : ∀ (i : ShelfModel.Sample), Atlas.Link
        (q32 (q42.run (q55.run i))) (q43 (q55.run i))) => have q57 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q8 q16) q31) q42) q55 :); have q58 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q16) q31) q42) q55 :);
        have q59 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q16) q31) q42) q55 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run (q31.run (q42.run (q55.run i)))))
        (@Transfer.Prog.models_empty q55.stage) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q31.run (q42.run (q55.run i))))) q60 q58 :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q31.run (q42.run (q55.run i))))) q61 q57 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run
        (q31.run (q42.run (q55.run i))))) q62 (Rep.reidx q48 q55) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q17 (q31.run (q42.run (q55.run i)))) q63
        (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 q17 q18 q31) q42) q55) :); have q65 := (Rep.reidx (Rep.reidx (Rep.reidx q22 q31) q42) q55 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q23 _ (fun i => q21 (q31.run (q42.run (q55.run i)))) q64 q65 :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q66 :); have q151 := (fun
        (q68 : Reidx q55.stage) (q69 : (i : ShelfModel.Sample) → Atlas.Land (q17 (q31.run (q42.run (q55.run (q68.run i)))) (q5 (q16.run (q31.run (q42.run (q55.run (q68.run i))))))) (q21 (q31.run (q42.run (q55.run (q68.run i))))))
        (q70 : Rep q68.stage M q69) => have q71 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run (q31.run (q42.run (q55.run (q68.run i)))))) (@Transfer.Prog.models_empty q68.stage)
        (@Rep.reidx _ q4 _ _ _ q59 q68) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q31.run (q42.run (q55.run (q68.run i)))))) q71 (Rep.reidx q58 q68) :);
        have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q31.run (q42.run (q55.run (q68.run i)))))) q72 (Rep.reidx q57 q68) :); have q74 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q31.run (q42.run (q55.run (q68.run i)))))) q73 (@Rep.reidx _ q11 _ _ _ (Rep.reidx q48 q55) q68) :); have q75 := (Rep.reidx (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 _
        (@Rep.reidx _ q19 _ q20 q17 q18 q31) q42) q55) q68 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q17 (q31.run (q42.run (q55.run
        (q68.run i))))) q74 q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q23 _ (fun i => q21 (q31.run (q42.run (q55.run (q68.run i))))) q76 (Rep.reidx q65 q68) :);
        have q78 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 _ L _ (fun i => q43 (q55.run (q68.run i))) q77 (@Rep.reidx _ q34 _ L _ (@Rep.reidx _ q34 _ L q43 q44 q55) q68) :);
        have q79 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 _ M _ q69 q78 q70 :); have q80 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.Link ρ.1.2 ρ.2) _ _ q79 :); have q150 := (fun
        (q81 : Reidx q68.stage) (q82 : ∀ (i : ShelfModel.Sample), Atlas.Link (q43 (q55.run (q68.run (q81.run i)))) (q69 (q81.run i))) => have q83 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run
        (q31.run (q42.run (q55.run (q68.run (q81.run i))))))) (@Transfer.Prog.models_empty q81.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q59 q68) q81) :); have q84 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q31.run (q42.run (q55.run (q68.run (q81.run i))))))) q83 (Rep.reidx (Rep.reidx q58 q68) q81) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7
        (q16.run (q31.run (q42.run (q55.run (q68.run (q81.run i))))))) q84 (@Rep.reidx _ _ _ _ _ (Rep.reidx q57 q68) q81) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q31.run (q42.run
        (q55.run (q68.run (q81.run i))))))) q85 (@Rep.reidx _ q11 _ _ _ (@Rep.reidx _ q11 _ _ _ (Rep.reidx q48 q55) q68) q81) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _
        (fun i => q17 (q31.run (q42.run (q55.run (q68.run (q81.run i)))))) q86 (@Rep.reidx _ q19 _ q20 _ q75 q81) :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q87 :); have q115 := (Rep.reidx
        (@Rep.reidx _ q34 _ K _ (@Rep.reidx _ q34 _ K _ (@Rep.reidx _ q34 _ K q32 q33 q42) q55) q68) q81 :); have q149 := (fun (q89 : Reidx q81.stage) (q90 : (i : ShelfModel.Sample) → Atlas.Chip (q17 (q31.run (q42.run (q55.run (q68.run
        (q81.run (q89.run i)))))) (q5 (q16.run (q31.run (q42.run (q55.run (q68.run (q81.run (q89.run i)))))))))) (q91 : Rep q89.stage c q90) => have q109 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2
        (q16.run (q31.run (q42.run (q55.run (q68.run (q81.run (q89.run i)))))))) (@Transfer.Prog.models_empty q89.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q59 q68) q81) q89) :);
        have q110 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q31.run (q42.run (q55.run (q68.run (q81.run (q89.run i)))))))) q109 (@Rep.reidx _ _ _ p _ (Rep.reidx
        (Rep.reidx q58 q68) q81) q89) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q31.run (q42.run (q55.run (q68.run (q81.run (q89.run i)))))))) q110 (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ (Rep.reidx q57 q68) q81) q89) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q31.run (q42.run (q55.run (q68.run (q81.run (q89.run i)))))))) q111
        (@Rep.reidx _ q11 _ _ _ (@Rep.reidx _ q11 _ _ _ (@Rep.reidx _ q11 _ _ _ (Rep.reidx q48 q55) q68) q81) q89) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i =>
        q17 (q31.run (q42.run (q55.run (q68.run (q81.run (q89.run i))))))) q112 (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 _ q75 q81) q89) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q23 _ (fun i => q21 (q31.run (q42.run (q55.run (q68.run (q81.run (q89.run i))))))) q113 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q65 q68) q81) q89) :);
        have q116 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 _ K _ (fun i => q32 (q42.run (q55.run (q68.run (q81.run (q89.run i)))))) q114 (Rep.reidx q115 q89) :); have q117 := (Rep.reidx
        (@Rep.reidx _ q34 _ L _ (@Rep.reidx _ q34 _ L _ (@Rep.reidx _ q34 _ L q43 q44 q55) q68) q81) q89 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 _ L _ (fun i => q43 (q55.run
        (q68.run (q81.run (q89.run i))))) q116 q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q92 _ c _ q90 q118 q91 :); have q120 := (@Transfer.Prog.models_empty q89.stage :);
        have q121 := (Transfer.Prog.rep_read _ _ _ _ _ q95 _ q119 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q96 _ (fun i => Atlas.len (q32 (q42.run (q55.run (q68.run (q81.run (q89.run i)))))) (q43 (q55.run (q68.run
        (q81.run (q89.run i))))) (q90 i)) q120 q121 :); have q123 := (Transfer.Prog.rep_read _ _ _ _ _ q98 _ (@Transfer.Prog.models_push _ _ _ q92 _ c _ q90 (@Transfer.Prog.models_push _ _ _ q34 q97 K _ _
        (@Transfer.Prog.models_push _ _ _ q34 q93 L _ _ q114 q117) (Rep.reidx q115 q89)) q91) :); have q124 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q99 _ (fun i => Atlas.len (q43 (q55.run (q68.run (q81.run (q89.run i))))) (q32
        (q42.run (q55.run (q68.run (q81.run (q89.run i)))))) (q90 i)) q122 q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q100 _ (fun i => Atlas.len (q32 (q42.run (q55.run (q68.run (q81.run (q89.run i)))))) (q43
        (q55.run (q68.run (q81.run (q89.run i))))) (q90 i) - Atlas.len (q43 (q55.run (q68.run (q81.run (q89.run i))))) (q32 (q42.run (q55.run (q68.run (q81.run (q89.run i)))))) (q90 i)) (@Transfer.Prog.models_empty q89.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q108 _ q124) :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 _ L _ (fun i => q43 (q55.run (q68.run (q81.run (q89.run i))))) q114 q117 :);
        have q128 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 _ M _ (fun i => q69 (q81.run (q89.run i))) q127 (Rep.reidx (@Rep.reidx _ q34 _ M q69 q70 q81) q89) :);
        have q129 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q92 _ c _ q90 q128 q91 :); have q130 := (Transfer.Prog.rep_read _ _ _ _ _ q101 _ q129 :); have q131 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q11 _ q102 _ (fun i => Atlas.len (q43 (q55.run (q68.run (q81.run (q89.run i))))) (q69 (q81.run (q89.run i))) (q90 i)) q120 q130 :); have q132 := (Transfer.Prog.rep_read _ _ _ _ _ q104 _
        (@Transfer.Prog.models_push _ _ _ q92 _ c _ q90 (@Transfer.Prog.models_push _ _ _ q34 q103 L _ _ (@Transfer.Prog.models_push _ _ _ q34 q93 M _ _ q114 (Rep.reidx (@Rep.reidx _ q34 _ M q69 q70 q81) q89)) q117) q91) :);
        have q133 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q105 _ (fun i => Atlas.len (q69 (q81.run (q89.run i))) (q43 (q55.run (q68.run (q81.run (q89.run i))))) (q90 i)) q131 q132 :); have q134 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q11 _ q106 _ (fun i => Atlas.len (q43 (q55.run (q68.run (q81.run (q89.run i))))) (q69 (q81.run (q89.run i))) (q90 i) - Atlas.len (q69 (q81.run (q89.run i))) (q43 (q55.run (q68.run (q81.run (q89.run i))))) (q90 i)) q125
        (Transfer.Prog.rep_read _ _ _ _ _ q126 _ q133) :); have q140 := (Transfer.Prog.rep_read _ _ _ _ _ q135 _ (@Transfer.Prog.models_push _ _ _ q92 _ c _ q90 (@Transfer.Prog.models_push _ _ _ q34 q94 M _ _ q116 (Rep.reidx
        (@Rep.reidx _ q34 _ M q69 q70 q81) q89)) q91) :); have q141 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q136 _ (fun i => Atlas.len (q32 (q42.run (q55.run (q68.run (q81.run (q89.run i)))))) (q69 (q81.run (q89.run i)))
        (q90 i)) q120 q140 :); have q142 := (Transfer.Prog.rep_read _ _ _ _ _ q137 _ (@Transfer.Prog.models_push _ _ _ q92 _ c _ q90 (@Transfer.Prog.models_push _ _ _ q34 q103 K _ _ (@Transfer.Prog.models_push _ _ _ q34 q93 M _ _ q114
        (Rep.reidx (@Rep.reidx _ q34 _ M q69 q70 q81) q89)) (Rep.reidx q115 q89)) q91) :); have q143 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q138 _ (fun i => Atlas.len (q69 (q81.run (q89.run i))) (q32 (q42.run (q55.run (q68.run
        (q81.run (q89.run i)))))) (q90 i)) q141 q142 :); have q144 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q107 _ q134) (Transfer.Prog.rep_read _ _ _ _ _ q139 _ q143) :); have q147 := (fun
        (q145 : ShelfModel.Sample) => q0 _ _ _ _ _ (q56 (q68.run (q81.run (q89.run q145)))) (q82 (q89.run q145)) (q90 q145) :); (Transfer.doneBase q89.stage _ (Transfer.finish _ _ q144 q147) :) :);
        (Transfer.discharge _ _ q92 _ _ q88 q149 :) :); (Transfer.dischargeProof _ _ _ k _ q80 q150 :) :); (Transfer.discharge _ _ q34 _ _ q67 q151 :) :); (Transfer.dischargeProof _ _ _ h _ q54 q152 :) :);
        (Transfer.discharge _ _ q34 _ _ q41 q153 :) :); (Transfer.discharge _ _ q34 _ _ q30 q154 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16.stage (Type 1) Type) q155 :) :);
        (Transfer.discharge _ _ q19 _ _ q15 q157 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q158 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q160 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q162 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q164 :)
      exact Transfer.doneClose _ _ q166); clear p K L M debt_add h k c; intro capture p capture capture capture capture K L h M k c)
  exact c.P.gap_add (h c) (k c)

lemma debt_wind (u : z.Wind p) (K L) : z.debt (u ◃ K) (u ◃ L) = z.debt K L := by
  rw [debt, u.vol,u.vol]; rfl

end Params
end OAI.NumberTheory.RankCircuits.Square
