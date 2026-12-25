-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Shield.Return

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas
set_option synthInstance.maxSize 4096

namespace Deck
variable {plain : Bool} {z : Plates plain} [HIdx z.L] (t : Deck z)

abbrev negative : z.L ⟶ᵢ fixed ℤ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ℤ)) (fun ρ => (delta% (delta% ρ.1).2) → ℤ) (fun ρ i => -(delta% ρ.2) i) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
  (delta% ρ.2) → ℤ) (Arr z.L (fixed ℤ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (delta% z.toSettings.12)) (delta% t.22)) (Arr z.L (fixed ℤ)) (by
                                        (set_option backward.isDefEq.respectTransparency false in
                                         let q10 := Arr z.L (fixed ℤ)
                                         have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 z.L q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                           (GermKit.U.standard Type) _ z.L _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q4
                                           (@Transfer.tr_std q1 Type ℤ) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q17 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → ℤ)
                                           (q9 : Rep q7.stage t.k q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage)
                                           (@Rep.reidx q1 _ _ _ q2 q3 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q11 (@Transfer.tr_std q7.stage Type ℤ) :);
                                           have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q2 (q7.run i))
                                           (@Transfer.Prog.models_empty q7.stage) (@Rep.reidx q1 _ _ _ q2 q3 q7) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℤ) q10 _ t.k _ q8 q14 q9 :);
                                           have q16 := (@Transfer.Prog.fits q7.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℤ)) (fun ρ => ρ.1.2 → ℤ) (fun ρ i => -ρ.2 i) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℤ) q10
                                           (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty z.L) t.k) q10 (fun i => ⟨⟨PUnit.unit, q2 (q7.run i)⟩, q8 i⟩) q15 q13 :);
                                           (Transfer.doneBase q7.stage _ q16 :) :); (Transfer.discharge _ _ q10 _ _ q6 q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q18 :)
                                         exact Transfer.doneClose _ _ q20))
abbrev back := z.spin t.f t.label t.negative

abbrev gw (s) : (t.sep s).End := z.brY s t.p .sep .sep t.spin
abbrev hw (s) : (t.sep s).End := z.brY s t.p .sep .sep t.back

lemma legal_hw : Legal t.hw := by unfold hw; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plates.legal_brY z J) ‹Plot x›) (legal_auto t.p J)) (legal_auto Mode.sep J)) (legal_auto Mode.sep J))
                                    (legal_auto (back t) J)

open Classical

variable [Pages z]

-- Cf. Torque.Probe.Correct
lemma flies_spin (s k) :
    z.FliesB s t.p .sep .sep (z.spin t.f t.label k) := by
  apply z.flies_sep _ le_rfl _ le_rfl
  · rw [z.okLocal_atPrime]
    have h := t.tensor
    (suffices q0 : ∀ (capture : Type) (capture_1 : StationField) (capture_2 : Nat.Primes) (capture_3 : capture → Gal(capture_1.K/ℚ) → capture_1.K), (∀ (j : capture), TensorUnit capture_2 (capture_3 j)) → ∀ (capture_4 : Type)
       (capture_5 : capture_4 → capture) (k : capture_4 → ℤ) (σ : Gal(capture_1.K/ℚ)) (v : FinEmb capture_1.K capture_2) (i j : capture_4), ‖DFunLike.coe v ((fun σ => Matrix.diagonal fun l => capture_3
       (capture_5 l) σ ^ k l) σ i j)‖ ≤ 1 from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 _
        let q4 := GermKit.U.standard Type
        let q7 := z.toParams
        let q8 := q7.k
        let q12 := NF.K q8
        let q13 := NF.Gal q8
        let q20 := Arr q13 q12
        let q38 := Arr t.J q20
        let q50 := q7.L
        let q63 := Arr q50 (fixed ℤ)
        let q76 := Params.mat q7
        let q77 := Params.spin q7 t.f t.label k
        have q118 := fun (q1 : ShelfModel.Stage) => have q116 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 t.J q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ t.J _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q114 := (fun (q5 : ShelfModel.Sample → StationField) (q6 : Rep q1 q8 q5) => have q14 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q8 _ q5 (@Transfer.Prog.models_empty q1) q6 :);
          have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Gal((q5 i).K/ℚ)) (@Transfer.Prog.models_empty q1) q15 :);
          have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K) _ _ q14 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => (q5 i).K) q16 q17 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q18 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => Gal((q5 i).K/ℚ) → (q5 i).K) q11 q19 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :);
          have q112 := (fun (q9 : ShelfModel.Sample → Nat.Primes) (q10 : Rep q1 t.p q9) => have q110 := (fun (q23 : Reidx q1) (q24 : (i : ShelfModel.Sample) → q2 (q23.run i) → Gal((q5 (q23.run i)).K/ℚ) → (q5 (q23.run i)).K)
          (q25 : Rep q23.stage t.f q24) => have q44 := (fun (q26 : NSA.Obj.El t.J) (q27 : Reidx q23.stage) (q28 : (i : ShelfModel.Sample) → q2 (q23.run (q27.run i))) (q29 : Rep q27.stage q26 q28) => have q30 := (Transfer.Prog.models_push _
          (fun ρ => StationField) (fixed StationField) _ q8 _ (fun i => q5 (q23.run (q27.run i))) (@Transfer.Prog.models_empty q27.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q5 q6 q23) q27) :);
          have q31 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ t.p _ (fun i => q9 (q23.run (q27.run i))) q30 (Rep.reidx (Rep.reidx q10 q23) q27) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ t.J _
          (fun i => q2 (q23.run (q27.run i))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx q3 q23) q27) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Gal((q5 (q23.run (q27.run i))).K/ℚ))
          (@Transfer.Prog.models_empty q27.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q30) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K) _ _ q30 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _
          (fun i => (q5 (q23.run (q27.run i))).K) q33 q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => Gal((q5 (q23.run
          (q27.run i))).K/ℚ) → (q5 (q23.run (q27.run i))).K) q32 q36 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q38 _ t.f _ (fun i => q24 (q27.run i)) q37 (@Rep.reidx _ _ _ t.f q24 q25 q27) :);
          have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) t.J _ q26 _ q28 q39 q29 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 t.J q20 t.f q26) _ q40 :); have q42 := (@Transfer.Prog.models_push q27.stage
          ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => Gal(ρ.1.2.K/ℚ) → ρ.1.2.K) q20 (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
          (fixed StationField) Transfer.Prog.empty q8) t.p) (ieval t.f q26) (fun i => ⟨⟨PUnit.unit, q5 (q23.run (q27.run i))⟩, q9 (q23.run (q27.run i))⟩) (fun i => q24 (q27.run i) (q28 i)) q31 q41 :); (Transfer.Prog.tr_readProp _ (fun ρ =>
          TensorUnit ρ.1.2 ρ.2) _ _ q42 :) :); have q45 := (@Transfer.tr_all q23.stage t.J (fun i => q2 (q23.run i)) (fun j => NF.TensorUnit q8 t.p (ieval t.f j)) (fun i j => TensorUnit (q9 (q23.run i)) (q24 i j)) (Rep.reidx q3 q23) q44 :);
          have q109 := (fun (q46 : Reidx q23.stage) (q47 : ∀ (i : ShelfModel.Sample) (j : q2 (q23.run (q46.run i))), TensorUnit (q9 (q23.run (q46.run i))) (q24 (q46.run i) j)) => have q107 := (fun (q48 : ShelfModel.Sample → Type)
          (q49 : Rep q46.stage q50 q48) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q50 _ q48 (@Transfer.Prog.models_empty q46.stage) q49 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ t.J _ (fun i =>
          q2 (q23.run (q46.run i))) q51 (Rep.reidx (Rep.reidx q3 q23) q46) :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q52 :); have q105 := (fun (q54 : Reidx q46.stage) (q55 : (i : ShelfModel.Sample) → q48
          (q54.run i) → q2 (q23.run (q46.run (q54.run i)))) (q56 : Rep q54.stage t.label q55) => have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q50 _ (fun i => q48 (q54.run i)) (@Transfer.Prog.models_empty q54.stage)
          (@Rep.reidx _ q4 _ _ q48 q49 q54) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q57 (@Transfer.tr_std q54.stage Type ℤ) :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q58 :); have q71 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q23) q46) q54 :); have q104 := (fun (q60 : Reidx q54.stage) (q61 : (i : ShelfModel.Sample) → q48 (q54.run (q60.run i)) → ℤ) (q62 : Rep q60.stage k q61) =>
          have q64 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q5 q6 q23) q46) q54) q60 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q8 _ (fun i => q5
          (q23.run (q46.run (q54.run (q60.run i))))) (@Transfer.Prog.models_empty q60.stage) q64 :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q65 :); have q98 := (fun (q67 : NSA.Obj.El q13)
          (q68 : Reidx q60.stage) (q69 : (i : ShelfModel.Sample) → Gal((q5 (q23.run (q46.run (q54.run (q60.run (q68.run i)))))).K/ℚ)) (q70 : Rep q68.stage q67 q69) => have q72 := (Transfer.Prog.models_push _ (fun ρ => StationField)
          (fixed StationField) _ q8 _ (fun i => q5 (q23.run (q46.run (q54.run (q60.run (q68.run i)))))) (@Transfer.Prog.models_empty q68.stage) (@Rep.reidx _ _ _ _ _ q64 q68) :); have q73 := (Transfer.Prog.models_push _ (fun ρ =>
          Nat.Primes) hPrimes _ t.p _ (fun i => q9 (q23.run (q46.run (q54.run (q60.run (q68.run i)))))) q72 (Rep.reidx (Rep.reidx q71 q60) q68) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q50 _ (fun i => q48 (q54.run
          (q60.run (q68.run i)))) q73 (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ q48 q49 q54) q60) q68) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q50 _ (fun i => q48 (q54.run (q60.run
          (q68.run i)))) q74 (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ q48 q49 q54) q60) q68) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q50 _ (fun i => q48 (q54.run (q60.run (q68.run i))))
          (@Transfer.Prog.models_empty q68.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ q48 q49 q54) q60) q68) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q50 _ (fun i => q48 (q54.run
          (q60.run (q68.run i)))) q78 (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ q48 q49 q54) q60) q68) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q8 _ (fun i => q5
          (q23.run (q46.run (q54.run (q60.run (q68.run i)))))) q79 (@Rep.reidx _ _ _ _ _ q64 q68) :); have q81 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q80 :); have q82 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ q13 _ (fun i => Gal((q5 (q23.run (q46.run (q54.run (q60.run (q68.run i)))))).K/ℚ)) (@Transfer.Prog.models_empty q68.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q72) :);
          have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q76 _ (fun i => Matrix (q48 (q54.run (q60.run (q68.run i)))) (q48 (q54.run (q60.run (q68.run i)))) (q5 (q23.run (q46.run (q54.run (q60.run
          (q68.run i)))))).K) q82 q81 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q7.k _ (fun i => q5 (q23.run (q46.run (q54.run (q60.run (q68.run i))))))
          (@Transfer.Prog.models_empty q68.stage) (@Rep.reidx _ _ _ _ _ q64 q68) :); have q85 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ q48 q49 q54) q60) q68 :); have q86 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ q7.L _ (fun i => q48 (q54.run (q60.run (q68.run i)))) q84 q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ t.J _ (fun i => q2 (q23.run (q46.run (q54.run (q60.run (q68.run i)))))) q86
          (@Rep.reidx _ q4 _ t.J _ (@Rep.reidx _ q4 _ t.J _ (@Rep.reidx _ q4 _ t.J _ (Rep.reidx (Rep.reidx q3 q23) q46) q54) q60) q68) :); have q88 := (Rep.reidx (@Rep.reidx _ _ _ t.f _ (@Rep.reidx _ _ _ t.f _
          (@Rep.reidx _ _ _ t.f q24 q25 q46) q54) q60) q68 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Gal(ρ.1.1.2.K/ℚ) → ρ.1.1.2.K) q38 _ t.f _ (fun i => q24 (q46.run (q54.run (q60.run (q68.run i))))) q87 q88 :);
          have q90 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr q50 t.J) _ t.label _ (fun i => q55 (q60.run (q68.run i))) q89 (@Rep.reidx _ _ _ t.label _ (@Rep.reidx _ _ _ t.label q55 q56 q60) q68) :);
          have q91 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ℤ) q63 _ k _ (fun i => q61 (q68.run i)) q90 (Rep.reidx q62 q68) :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _
          (@Params.spin._proof_1 q7 t.J t.f t.label k) _ q91 :); have q93 := (@Transfer.Prog.models_push q68.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q13 q76) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
          (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q13) q76) q77 (fun i => ⟨⟨PUnit.unit, Gal((q5 (q23.run (q46.run (q54.run (q60.run (q68.run i)))))).K/ℚ)⟩, Matrix (q48 (q54.run (q60.run
          (q68.run i)))) (q48 (q54.run (q60.run (q68.run i)))) (q5 (q23.run (q46.run (q54.run (q60.run (q68.run i)))))).K⟩) (fun i σ => Matrix.diagonal fun l => q24 (q46.run (q54.run (q60.run (q68.run i)))) (q55 (q60.run
          (q68.run i)) l) σ ^ q61 (q68.run i) l :) q83 q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q13 _ q67 _ q69 q93 q70 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q13 q76 q77 q67) _ q94 :);
          have q96 := (@Transfer.Prog.models_push q68.stage ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.1.2.K) (NF.mat q8 q50 q50) (Transfer.Prog.push
          ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
          (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty q8) t.p) q50) q50) (ieval q77 q67) (fun i => ⟨⟨⟨⟨PUnit.unit, q5 (q23.run (q46.run (q54.run (q60.run
          (q68.run i)))))⟩, q9 (q23.run (q46.run (q54.run (q60.run (q68.run i)))))⟩, q48 (q54.run (q60.run (q68.run i)))⟩, q48 (q54.run (q60.run (q68.run i)))⟩) (fun i => Matrix.diagonal fun l => q24 (q46.run (q54.run (q60.run
          (q68.run i)))) (q55 (q60.run (q68.run i)) l) (q69 i) ^ q61 (q68.run i) l :) q75 q95 :); (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (v : FinEmb ρ.1.1.1.1.2.K ρ.1.1.1.2) (i : ρ.1.1.2) (j : ρ.1.2), ‖DFunLike.coe v
          (ρ.2 i j)‖ ≤ 1) _ _ q96 :) :); have q99 := (@Transfer.tr_all q60.stage q13 (fun i => Gal((q5 (q23.run (q46.run (q54.run (q60.run i))))).K/ℚ)) (fun σ => NF.IntegralAt q8 t.p (ieval q77 σ)) (fun i σ => ∀ (v : FinEmb (q5 (q23.run
          (q46.run (q54.run (q60.run i))))).K (q9 (q23.run (q46.run (q54.run (q60.run i)))))) (i_1 j : q48 (q54.run (q60.run i))), ‖DFunLike.coe v (Matrix.diagonal (fun l => q24 (q46.run (q54.run (q60.run i))) (q55
          (q60.run i) l) σ ^ q61 i l) i_1 j)‖ ≤ 1 :) q66 q98 :); have q102 := (fun (q100 : ShelfModel.Sample) => q0 _ _ _ _ (q47 (q54.run (q60.run q100))) (q48 (q54.run (q60.run q100))) (q55 (q60.run q100)) (q61 q100) :);
          (Transfer.doneBase q60.stage _ (Transfer.finish _ _ q99 q102) :) :); (Transfer.discharge _ _ q63 _ _ q59 q104 :) :); (Transfer.discharge _ _ (Arr q50 t.J) _ _ q53 q105 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q46.stage (Type 1) Type) q107 :) :); (Transfer.dischargeProof _ _ _ h _ q45 q109 :) :); (Transfer.discharge _ _ (Arr t.J q20) _ _ q22 q110 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q1 Type Nat.Primes) q112 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q114 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q116 :)
        exact Transfer.doneClose _ _ q118); clear k h; intro capture capture capture capture h capture capture k)
    intro σ v i j
    beta_reduce
    rw [Matrix.diagonal_apply]
    split
    · rw [map_zpow₀, norm_zpow, (h _).2, one_zpow]
    · simp
  · exact le_rfl

section
variable {s : Slot} (hs : z.Live s)
include hs

lemma hw_gw : (t.hw s).comp (t.gw s) = Hom.id _ := by
  unfold hw gw Plates.brY spin back
  rw [← z.fly_mul hs t.has z.valid_sep z.valid_sep z.valid_sep (t.flies_spin ..) (t.flies_spin ..),
    ← z.fly_one hs t.has z.valid_sep]
  congr 1
  have h := t.tensor
  have fin := z.finite
  (suffices q0 : ∀ (capture : Type), ∀ (x11 : StationField), ∀ (x12 : Nat.Primes), ∀ (x13 : capture → (@AlgEquiv ℚ x11.K x11.K _ _ _ (@DivisionRing.toRatAlgebra x11.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x11⟩))
     (@DivisionRing.toRatAlgebra x11.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x11⟩))) → x11.K), (∀ (j : capture), @TensorUnit x11.K _ (NF.TensorUnit._proof_2 ⟨⟨⟨PUnit.unit, x11⟩, x12⟩, x13 j⟩) x12
     (x13 j)) → ∀ (x15 : Type), (Finite x15) → ∀ (x17 : Finite x15), ∀ (x18 : x15 → capture), ∀ (x19 : x15 → ℤ), @Eq ((FinEmb x11.K x12) → (@AlgEquiv ℚ x11.K x11.K _ _ _ (@DivisionRing.toRatAlgebra x11.K _ (NF.Gal._proof_1
     ⟨PUnit.unit, x11⟩)) (@DivisionRing.toRatAlgebra x11.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x11⟩))) → Matrix x15 x15 x11.K) (@HMul.hMul ((FinEmb x11.K x12) → (@AlgEquiv ℚ x11.K x11.K _ _ _ (@DivisionRing.toRatAlgebra x11.K _ (NF.Gal._proof_1
     ⟨PUnit.unit, x11⟩)) (@DivisionRing.toRatAlgebra x11.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x11⟩))) → Matrix x15 x15 x11.K) ((FinEmb x11.K x12) → (@AlgEquiv ℚ x11.K x11.K _ _ _ (@DivisionRing.toRatAlgebra x11.K _ (NF.Gal._proof_1
     ⟨PUnit.unit, x11⟩)) (@DivisionRing.toRatAlgebra x11.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x11⟩))) → Matrix x15 x15 x11.K) ((FinEmb x11.K x12) → (@AlgEquiv ℚ x11.K x11.K _ _ _ (@DivisionRing.toRatAlgebra x11.K _ (NF.Gal._proof_1
     ⟨PUnit.unit, x11⟩)) (@DivisionRing.toRatAlgebra x11.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x11⟩))) → Matrix x15 x15 x11.K) (@instHMul ((FinEmb x11.K x12) → (@AlgEquiv ℚ x11.K x11.K _ _ _ (@DivisionRing.toRatAlgebra x11.K _ (NF.Gal._proof_1
     ⟨PUnit.unit, x11⟩)) (@DivisionRing.toRatAlgebra x11.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x11⟩))) → Matrix x15 x15 x11.K) (@Pi.instMul (FinEmb x11.K x12) (fun (x20 : FinEmb x11.K x12) => (@AlgEquiv ℚ x11.K x11.K _ _ _
     (@DivisionRing.toRatAlgebra x11.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x11⟩)) (@DivisionRing.toRatAlgebra x11.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x11⟩))) → Matrix x15 x15 x11.K) (fun (i : FinEmb x11.K x12) => @Pi.instMul
     (@AlgEquiv ℚ x11.K x11.K _ _ _ (@DivisionRing.toRatAlgebra x11.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x11⟩)) (@DivisionRing.toRatAlgebra x11.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x11⟩))) (fun a => Matrix x15 x15 x11.K) (fun
     (x21 : @AlgEquiv ℚ x11.K x11.K _ _ _ (@DivisionRing.toRatAlgebra x11.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x11⟩)) (@DivisionRing.toRatAlgebra x11.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x11⟩))) =>
     @Matrix.instMulOfFintypeOfAddCommMonoid x15 x11.K (@Fintype.ofFinite x15 (@NF.instMulElArrMatOfHFinite_1._proof_1 (@Sigma.mk
     ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ =>
     ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (@Sigma.mk ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ =>
     ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (@Subtype.mk ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) (@Sigma.mk ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type)
     (fun ρ => StationField) (@Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Type) (⟨PUnit.unit, FinEmb x11.K x12⟩) (@AlgEquiv ℚ x11.K x11.K _ _ _
     (@DivisionRing.toRatAlgebra x11.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x11⟩)) (@DivisionRing.toRatAlgebra x11.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x11⟩)))) x15) x11) x17) (fun x σ => Matrix.diagonal fun l => x13 (x18 l) σ ^ (fun i =>
     -x19 i) l)) (fun x σ => Matrix.diagonal fun l => x13 (x18 l) σ ^ x19 l)))) _ _)))) (fun x σ => Matrix.diagonal fun l => x13 (x18 l) σ ^ (fun i => -x19 i) l) (fun x σ => Matrix.diagonal fun l => x13 (x18 l) σ ^ x19 l)) 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _
      let q4 := GermKit.U.standard Type
      let q7 := z.toParams
      let q8 := q7.k
      let q12 := NF.K q8
      let q13 := NF.Gal q8
      let q20 := Arr q13 q12
      let q38 := Arr t.J q20
      let q50 := q7.L
      let q70 := Arr q50 (fixed ℤ)
      let q71 := NF.fin q8 t.p
      let q72 := Params.spin q7 t.f t.label (negative t)
      let q73 := Params.atPrime q7 t.p q72
      let q74 := Params.spin q7 t.f t.label t.k
      let q75 := Params.atPrime q7 t.p q74
      have q76 := @NF.instMulElArrMatOfHFinite_1._proof_2 q8 q71 q13 _ (Settings.finite q7.toSettings) q73 q75
      have q91 := @Params.spin._proof_1 q7 t.J t.f t.label (negative t)
      have q116 := fun (q98 : ShelfModel.Stage) => have q114 := (fun (q99 : ShelfModel.Sample → Type) (q100 : Rep q98 q50 q99) => have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q50 _ q99
        (@Transfer.Prog.models_empty q98) q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q101 (@Transfer.tr_std q98 Type ℤ) :); have q103 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q102 :); have q113 := (fun (q104 : Reidx q98) (q105 : (i : ShelfModel.Sample) → q99 (q104.run i) → ℤ) (q106 : Rep q104.stage t.k q105) => have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q50 _
        (fun i => q99 (q104.run i)) (@Transfer.Prog.models_empty q104.stage) (@Rep.reidx q98 q4 _ _ q99 q100 q104) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q107
        (@Transfer.tr_std q104.stage Type ℤ) :); have q109 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q108 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7.L _ (fun i => q99 (q104.run i))
        (@Transfer.Prog.models_empty q104.stage) (@Rep.reidx q98 q4 _ _ q99 q100 q104) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℤ) q70 _ t.k _ q105 q110 q106 :); have q112 := (@Transfer.Prog.fits q104.stage
        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℤ)) (fun ρ => ρ.1.2 → ℤ) (fun ρ i => -ρ.2 i) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℤ) q70 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q50) t.k) q70 (fun i => ⟨⟨PUnit.unit, q99 (q104.run i)⟩, q105 i⟩) q111 q109 :); (Transfer.doneBase q104.stage _ q112 :) :); (Transfer.discharge _ _ q70 _ _ q103 q113 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q98 (Type 1) Type) q114 :)
      let q123 := Arr q71 (Arr q13 (NF.mat q8 q50 q50))
      have q124 := Settings.finite q7.toSettings
      have q153 := fun (q1 : ShelfModel.Stage) => have q151 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 t.J q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ t.J _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q149 := (fun (q5 : ShelfModel.Sample → StationField) (q6 : Rep q1 q8 q5) => have q14 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q8 _ q5 (@Transfer.Prog.models_empty q1) q6 :);
        have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Gal((q5 i).K/ℚ)) (@Transfer.Prog.models_empty q1) q15 :);
        have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K) _ _ q14 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => (q5 i).K) q16 q17 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q18 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => Gal((q5 i).K/ℚ) → (q5 i).K) q11 q19 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :);
        have q147 := (fun (q9 : ShelfModel.Sample → Nat.Primes) (q10 : Rep q1 t.p q9) => have q145 := (fun (q23 : Reidx q1) (q24 : (i : ShelfModel.Sample) → q2 (q23.run i) → Gal((q5 (q23.run i)).K/ℚ) → (q5 (q23.run i)).K)
        (q25 : Rep q23.stage t.f q24) => have q44 := (fun (q26 : NSA.Obj.El t.J) (q27 : Reidx q23.stage) (q28 : (i : ShelfModel.Sample) → q2 (q23.run (q27.run i))) (q29 : Rep q27.stage q26 q28) => have q30 := (Transfer.Prog.models_push _
        (fun ρ => StationField) (fixed StationField) _ q8 _ (fun i => q5 (q23.run (q27.run i))) (@Transfer.Prog.models_empty q27.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q5 q6 q23) q27) :); have q31 := (Transfer.Prog.models_push _
        (fun ρ => Nat.Primes) hPrimes _ t.p _ (fun i => q9 (q23.run (q27.run i))) q30 (Rep.reidx (Rep.reidx q10 q23) q27) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ t.J _ (fun i => q2 (q23.run (q27.run i)))
        (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx q3 q23) q27) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Gal((q5 (q23.run (q27.run i))).K/ℚ))
        (@Transfer.Prog.models_empty q27.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q30) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K) _ _ q30 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _
        (fun i => (q5 (q23.run (q27.run i))).K) q33 q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => Gal((q5 (q23.run
        (q27.run i))).K/ℚ) → (q5 (q23.run (q27.run i))).K) q32 q36 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q38 _ t.f _ (fun i => q24 (q27.run i)) q37 (@Rep.reidx _ _ _ t.f q24 q25 q27) :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) t.J _ q26 _ q28 q39 q29 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 t.J q20 t.f q26) _ q40 :); have q42 := (@Transfer.Prog.models_push q27.stage
        ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => Gal(ρ.1.2.K/ℚ) → ρ.1.2.K) q20 (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
        (fixed StationField) Transfer.Prog.empty q8) t.p) (ieval t.f q26) (fun i => ⟨⟨PUnit.unit, q5 (q23.run (q27.run i))⟩, q9 (q23.run (q27.run i))⟩) (fun i => q24 (q27.run i) (q28 i)) q31 q41 :); (Transfer.Prog.tr_readProp _ (fun ρ =>
        TensorUnit ρ.1.2 ρ.2) _ _ q42 :) :); have q45 := (@Transfer.tr_all q23.stage t.J (fun i => q2 (q23.run i)) (fun j => NF.TensorUnit q8 t.p (ieval t.f j)) (fun i j => TensorUnit (q9 (q23.run i)) (q24 i j)) (Rep.reidx q3 q23) q44 :);
        have q144 := (fun (q46 : Reidx q23.stage) (q47 : ∀ (i : ShelfModel.Sample) (j : q2 (q23.run (q46.run i))), TensorUnit (q9 (q23.run (q46.run i))) (q24 (q46.run i) j)) => have q142 := (fun (q48 : ShelfModel.Sample → Type)
        (q49 : Rep q46.stage q50 q48) => have q51 := (Transfer.tr_fact (IsHFinite q50) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q50 _ q48 (@Transfer.Prog.models_empty _) q49)) :);
        have q141 := (fun (q52 : Reidx q46.stage) (q53 : ∀ (i : ShelfModel.Sample), Finite (q48 (q52.run i))) => have q54 := (Transfer.tr_fact (IsHFinite q50) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ q50 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ _ q48 q49 q52))) :); have q81 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q23) q46) q52 :); have q139 := (fun (q55 : Reidx q52.stage)
        (q56 : ∀ (i : ShelfModel.Sample), Finite (q48 (q52.run (q55.run i)))) => have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q50 _ (fun i => q48 (q52.run (q55.run i))) (@Transfer.Prog.models_empty q55.stage)
        (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ q48 q49 q52) q55) :); have q58 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q23) q46) q52) q55 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ t.J _ (fun i => q2
        (q23.run (q46.run (q52.run (q55.run i))))) q57 q58 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q59 :); have q79 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx q1 _ _ _ q5 q6 q23) q46) q52) q55 :); have q137 := (fun (q61 : Reidx q55.stage) (q62 : (i : ShelfModel.Sample) → q48 (q52.run (q55.run (q61.run i))) → q2 (q23.run (q46.run (q52.run (q55.run (q61.run i))))))
        (q63 : Rep q61.stage t.label q62) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q50 _ (fun i => q48 (q52.run (q55.run (q61.run i)))) (@Transfer.Prog.models_empty q61.stage) (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ q48 q49 q52) q55) q61) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q64 (@Transfer.tr_std q61.stage Type ℤ) :);
        have q66 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q65 :); have q92 := (Rep.reidx (@Rep.reidx _ _ _ t.f _ (@Rep.reidx _ _ _ t.f _ (@Rep.reidx _ _ _ t.f q24 q25 q46) q52) q55) q61 :); have q136 := (fun
        (q67 : Reidx q61.stage) (q68 : (i : ShelfModel.Sample) → q48 (q52.run (q55.run (q61.run (q67.run i)))) → ℤ) (q69 : Rep q67.stage t.k q68) => have q78 := (fun (q77 : ShelfModel.Sample) => q56 (q61.run (q67.run q77)) :);
        have q80 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q8 _ (fun i => q5 (q23.run (q46.run (q52.run (q55.run (q61.run (q67.run i))))))) (@Transfer.Prog.models_empty q67.stage) (Rep.reidx
        (Rep.reidx q79 q61) q67) :); have q82 := (Rep.reidx (Rep.reidx (Rep.reidx q81 q55) q61) q67 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ t.p _ (fun i => q9 (q23.run (q46.run (q52.run
        (q55.run (q61.run (q67.run i))))))) q80 q82 :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q71 _ (fun i => FinEmb (q5 (q23.run
        (q46.run (q52.run (q55.run (q61.run (q67.run i))))))).K (q9 (q23.run (q46.run (q52.run (q55.run (q61.run (q67.run i)))))))) (@Transfer.Prog.models_empty q67.stage) q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q13 _ (fun i => Gal((q5 (q23.run (q46.run (q52.run (q55.run (q61.run (q67.run i))))))).K/ℚ)) q85 (@Transfer.Prog.rep_readType _ _ _ _ _ q80) :); have q87 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ q48 q49 q52) q55) q61) q67 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q50 _ (fun i => q48 (q52.run (q55.run (q61.run (q67.run i))))) q86 q87 :); have q89 := (Transfer.Prog.models_push _
        (fun ρ => StationField) (fixed StationField) _ q8 _ (fun i => q5 (q23.run (q46.run (q52.run (q55.run (q61.run (q67.run i))))))) q88 (Rep.reidx (Rep.reidx q79 q61) q67) :); have q90 := (@Transfer.Prog.models_assumeProof q67.stage
        ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) _ (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => StationField) (fixed StationField)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q71) q13) q50) q8)
        (Settings.finite q7.toSettings) (fun i => ⟨⟨⟨⟨PUnit.unit, FinEmb (q5 (q23.run (q46.run (q52.run (q55.run (q61.run (q67.run i))))))).K (q9 (q23.run (q46.run (q52.run (q55.run (q61.run (q67.run i)))))))⟩, Gal((q5 (q23.run (q46.run
        (q52.run (q55.run (q61.run (q67.run i))))))).K/ℚ)⟩, q48 (q52.run (q55.run (q61.run (q67.run i))))⟩, q5 (q23.run (q46.run (q52.run (q55.run (q61.run (q67.run i))))))⟩) q78 q89 :); have q93 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) (fixed StationField) _ q7.k _ (fun i => q5 (q23.run (q46.run (q52.run (q55.run (q61.run (q67.run i))))))) (@Transfer.Prog.models_empty q67.stage) (Rep.reidx (Rep.reidx q79 q61) q67) :);
        have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7.L _ (fun i => q48 (q52.run (q55.run (q61.run (q67.run i))))) q93 q87 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ t.J _ (fun i => q2 (q23.run
        (q46.run (q52.run (q55.run (q61.run (q67.run i))))))) q94 (Rep.reidx (@Rep.reidx _ q4 _ t.J _ q58 q61) q67) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Gal(ρ.1.1.2.K/ℚ) → ρ.1.1.2.K) q38 _ t.f _ (fun i => q24
        (q46.run (q52.run (q55.run (q61.run (q67.run i)))))) q95 (Rep.reidx q92 q67) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr q50 t.J) _ t.label _ (fun i => q62 (q67.run i)) q96
        (@Rep.reidx _ _ _ t.label q62 q63 q67) :); have q117 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q116) _ (@Transfer.Prog.models_push _ _ _ q70 _ t.k _ q68 (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty q67.stage) q87) q69) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ℤ) q70 _ (negative t) _ (fun i i_1 => -q68 i i_1) q97 q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ t.p _ (fun i => q9 (q23.run (q46.run (q52.run (q55.run (q61.run (q67.run i))))))) q93 q82 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7.L _ (fun i => q48 (q52.run (q55.run (q61.run
        (q67.run i))))) q119 q87 :); have q121 := (@Transfer.Prog.models_push q67.stage ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) (fun ρ => Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K) (Params.branch q7)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
        (fixed StationField) Transfer.Prog.empty q8) t.p) q50) q72 (fun i => ⟨⟨⟨PUnit.unit, q5 (q23.run (q46.run (q52.run (q55.run (q61.run (q67.run i))))))⟩, q9 (q23.run (q46.run (q52.run (q55.run (q61.run (q67.run i))))))⟩, q48 (q52.run
        (q55.run (q61.run (q67.run i))))⟩) (fun i σ => Matrix.diagonal fun l => q24 (q46.run (q52.run (q55.run (q61.run (q67.run i))))) (q62 (q67.run i) l) σ ^ (-q68 i l) :) q120 (Transfer.Prog.rep_read _ _ _ _ _ q91 _ q118) :);
        have q122 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.atPrime._proof_1 q7 t.p q72) _ q121 :); have q125 := (@Transfer.Prog.models_push q67.stage
        ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q123 (Transfer.Prog.assumeProof
        ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) (HFinite q50) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => StationField) (fixed StationField)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q71) q13) q50) q8) q124) q73 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, FinEmb (q5 (q23.run (q46.run (q52.run (q55.run (q61.run (q67.run i))))))).K (q9 (q23.run (q46.run (q52.run (q55.run (q61.run
        (q67.run i)))))))⟩, Gal((q5 (q23.run (q46.run (q52.run (q55.run (q61.run (q67.run i))))))).K/ℚ)⟩, q48 (q52.run (q55.run (q61.run (q67.run i))))⟩, q5 (q23.run (q46.run (q52.run (q55.run (q61.run (q67.run i))))))⟩, q56 (q61.run
        (q67.run i))⟩) ((fun i x σ => Matrix.diagonal fun l => q24 (q46.run (q52.run (q55.run (q61.run (q67.run i))))) (q62 (q67.run i) l) σ ^ (-q68 i l) : ((i : ShelfModel.Sample) → FinEmb (q5 (q23.run (q46.run (q52.run (q55.run (q61.run
        (q67.run i))))))).K (q9 (q23.run (q46.run (q52.run (q55.run (q61.run (q67.run i))))))) → Gal((q5 (q23.run (q46.run (q52.run (q55.run (q61.run (q67.run i))))))).K/ℚ) → Matrix (q48 (q52.run (q55.run (q61.run (q67.run i))))) (q48
        (q52.run (q55.run (q61.run (q67.run i))))) (q5 (q23.run (q46.run (q52.run (q55.run (q61.run (q67.run i))))))).K)) :) q90 q122 :); have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (@Params.spin._proof_1 q7 t.J t.f t.label t.k) _
        (@Transfer.Prog.models_push _ _ _ q70 _ _ _ q68 q97 q69) :); have q127 := (@Transfer.Prog.models_push q67.stage ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) (fun ρ => Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K)
        (Params.branch q7) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty q8) t.p) q50) q74 (fun i => ⟨⟨⟨PUnit.unit, q5 (q23.run (q46.run (q52.run (q55.run (q61.run (q67.run i))))))⟩, q9 (q23.run (q46.run (q52.run (q55.run (q61.run
        (q67.run i))))))⟩, q48 (q52.run (q55.run (q61.run (q67.run i))))⟩) (fun i σ => Matrix.diagonal fun l => q24 (q46.run (q52.run (q55.run (q61.run (q67.run i))))) (q62 (q67.run i) l) σ ^ q68 i l :) q120 q126 :);
        have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.atPrime._proof_1 q7 t.p q74) _ q127 :); have q129 := (@Transfer.Prog.models_push q67.stage
        ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ =>
        ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q123 (Transfer.Prog.push { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 } (fun
        (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) => ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q123 (Transfer.Prog.assumeProof
        ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) => Finite ρ.1.2) (HFinite q50) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) => StationField) (fixed StationField) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun
        (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Type) q4 Transfer.Prog.empty q71) q13) q50) q8) q124) q73) q75 ((fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, FinEmb (q5 (q23.run (q46.run (q52.run (q55.run (q61.run (q67.run i))))))).K (q9 (q23.run (q46.run (q52.run (q55.run (q61.run
        (q67.run i)))))))⟩, Gal((q5 (q23.run (q46.run (q52.run (q55.run (q61.run (q67.run i))))))).K/ℚ)⟩, q48 (q52.run (q55.run (q61.run (q67.run i))))⟩, q5 (q23.run (q46.run (q52.run (q55.run (q61.run (q67.run i))))))⟩, q56 (q61.run
        (q67.run i))⟩, fun x σ => Matrix.diagonal fun l => q24 (q46.run (q52.run (q55.run (q61.run (q67.run i))))) (q62
        (q67.run i) l) σ ^ (-q68 i l)⟩ : (ShelfModel.Sample → (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K))) :)
        ((fun i x σ => Matrix.diagonal fun l => q24 (q46.run (q52.run (q55.run (q61.run (q67.run i))))) (q62 (q67.run i) l) σ ^ q68 i l : ((i : ShelfModel.Sample) → FinEmb (q5 (q23.run (q46.run (q52.run (q55.run (q61.run (q67.run i))))))).K
        (q9 (q23.run (q46.run (q52.run (q55.run (q61.run (q67.run i))))))) → Gal((q5 (q23.run (q46.run (q52.run (q55.run (q61.run (q67.run i))))))).K/ℚ) → Matrix (q48 (q52.run (q55.run (q61.run (q67.run i))))) (q48 (q52.run (q55.run
        (q61.run (q67.run i))))) (q5 (q23.run (q46.run (q52.run (q55.run (q61.run (q67.run i))))))).K)) :) q125 q128 :); have q130 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElArrMat_1._proof_1 q8 q71 q13 q50) _ q89 :);
        have q131 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q76 _ q129) q130 :); have q134 := (fun (q132 : ShelfModel.Sample) => q0 _ _ _ _ (q47 (q52.run (q55.run (q61.run (q67.run q132))))) _ (q53 (q55.run (q61.run
        (q67.run q132)))) (q56 (q61.run (q67.run q132))) (q62 (q67.run q132)) (q68 q132) :); (Transfer.doneBase q67.stage _ (Transfer.finish _ _ q131 q134) :) :); (Transfer.discharge _ _ q70 _ _ q66 q136 :) :); (Transfer.discharge _ _
        (Arr q50 t.J) _ _ q60 q137 :) :); (Transfer.dischargeProof _ _ _ (id (Settings.finite q7.toSettings)) _ q54 q139 :) :); (Transfer.dischargeProof _ _ _ fin _ q51 q141 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q46.stage (Type 1) Type) q142 :) :); (Transfer.dischargeProof _ _ _ h _ q45 q144 :) :); (Transfer.discharge _ _ (Arr t.J q20) _ _ q22 q145 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type Nat.Primes) q147 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q149 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q151 :)
      exact Transfer.doneClose _ _ q153); clear h fin; intro capture capture capture capture h capture fin capture capture capture)
  let := @Fintype.ofFinite _ fin
  funext v σ
  simp only [Pi.mul_apply, Pi.one_apply, Matrix.diagonal_mul_diagonal, zpow_neg]
  ext i j
  rw [Matrix.diagonal_apply, Matrix.one_apply]
  split
  · apply inv_mul_cancel₀
    refine zpow_ne_zero _ (fun e => ?_)
    apply one_ne_zero (α := ℝ)
    rw [← (h _).2 σ v, e, map_zero, norm_zero]
  · rfl

lemma hw_bij : (t.hw s).Bijective :=
  Hom.Bijective.of_comp_outer (g := t.gw s)
    (by rw [t.hw_gw hs]; exact (1 : (t.sep s).Aut).bijective)

lemma gw_bij : (t.gw s).Bijective :=
  Hom.Bijective.of_comp_inner (f := t.hw s)
    (by rw [t.hw_gw hs]; exact (1 : (t.sep s).Aut).bijective)

set_option maxHeartbeats 4000000 in
lemma hw_proj (c) : (t.hw s).comp (t.proj s .sep c) = (t.proj s .sep c).comp (t.hw s) := by
  unfold proj lane vv Plates.verY hw Plates.brY back
  rw [← z.fly_mul hs t.has z.valid_sep z.valid_sep z.valid_sep (t.flies_spin ..) (t.flies ..),
    ← z.fly_mul hs t.has z.valid_sep z.valid_sep z.valid_sep (t.flies ..) (t.flies_spin ..)]
  congr 1
  have fin := z.finite
  (suffices q0 : ∀ (capture : Type), (Finite capture) → ∀ (x12 : StationField), ∀ (x13 : Nat.Primes), ∀ (x14 : Finite capture), ∀ (x15 : Type), ∀ (x16 : x15 → (@AlgEquiv ℚ x12.K x12.K _ _ _ (@DivisionRing.toRatAlgebra x12.K _
     (NF.Gal._proof_1 ⟨PUnit.unit, x12⟩)) (@DivisionRing.toRatAlgebra x12.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x12⟩))) → x12.K), ∀ (x17 : capture → x15), ∀ (x18 : capture → ℤ), ∀ (x19 : DecidableEq capture), ∀ (x20 : capture → Bool), @Eq
     ((FinEmb x12.K x13) → (@AlgEquiv ℚ x12.K x12.K _ _ _ (@DivisionRing.toRatAlgebra x12.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x12⟩)) (@DivisionRing.toRatAlgebra x12.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x12⟩))) → Matrix capture capture x12.K)
     (@HMul.hMul ((FinEmb x12.K x13) → (@AlgEquiv ℚ x12.K x12.K _ _ _ (@DivisionRing.toRatAlgebra x12.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x12⟩)) (@DivisionRing.toRatAlgebra x12.K _ (NF.Gal._proof_1
     ⟨PUnit.unit, x12⟩))) → Matrix capture capture x12.K) ((FinEmb x12.K x13) → (@AlgEquiv ℚ x12.K x12.K _ _ _ (@DivisionRing.toRatAlgebra x12.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x12⟩)) (@DivisionRing.toRatAlgebra x12.K _ (NF.Gal._proof_1
     ⟨PUnit.unit, x12⟩))) → Matrix capture capture x12.K) ((FinEmb x12.K x13) → (@AlgEquiv ℚ x12.K x12.K _ _ _ (@DivisionRing.toRatAlgebra x12.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x12⟩)) (@DivisionRing.toRatAlgebra x12.K _ (NF.Gal._proof_1
     ⟨PUnit.unit, x12⟩))) → Matrix capture capture x12.K) (@instHMul ((FinEmb x12.K x13) → (@AlgEquiv ℚ x12.K x12.K _ _ _ (@DivisionRing.toRatAlgebra x12.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x12⟩)) (@DivisionRing.toRatAlgebra x12.K _
     (NF.Gal._proof_1 ⟨PUnit.unit, x12⟩))) → Matrix capture capture x12.K) (@Pi.instMul (FinEmb x12.K x13) (fun (x21 : FinEmb x12.K x13) => (@AlgEquiv ℚ x12.K x12.K _ _ _ (@DivisionRing.toRatAlgebra x12.K _ (NF.Gal._proof_1
     ⟨PUnit.unit, x12⟩)) (@DivisionRing.toRatAlgebra x12.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x12⟩))) → Matrix capture capture x12.K) (fun (i : FinEmb x12.K x13) => @Pi.instMul (@AlgEquiv ℚ x12.K x12.K _ _ _ (@DivisionRing.toRatAlgebra x12.K _
     (NF.Gal._proof_1 ⟨PUnit.unit, x12⟩)) (@DivisionRing.toRatAlgebra x12.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x12⟩))) (fun a => Matrix capture capture x12.K) (fun (x22 : @AlgEquiv ℚ x12.K x12.K _ _ _ (@DivisionRing.toRatAlgebra x12.K _
     (NF.Gal._proof_1 ⟨PUnit.unit, x12⟩)) (@DivisionRing.toRatAlgebra x12.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x12⟩))) => @Matrix.instMulOfFintypeOfAddCommMonoid capture x12.K (@Fintype.ofFinite capture (@NF.instMulElArrMatOfHFinite_1._proof_1
     (@Sigma.mk ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ =>
     ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (@Sigma.mk ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ =>
     ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (@Subtype.mk ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) (@Sigma.mk ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type)
     (fun ρ => StationField) (@Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Type) (⟨PUnit.unit, FinEmb x12.K x13⟩) (@AlgEquiv ℚ x12.K x12.K _ _ _
     (@DivisionRing.toRatAlgebra x12.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x12⟩)) (@DivisionRing.toRatAlgebra x12.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x12⟩)))) capture) x12) x14) (fun (x23 : FinEmb x12.K x13) => fun
     (σ : @AlgEquiv ℚ x12.K x12.K _ _ _ (@DivisionRing.toRatAlgebra x12.K _ (@Params.spin._proof_3 (⟨⟨⟨⟨⟨⟨PUnit.unit, x12⟩, capture⟩, x15⟩, x16⟩, x17⟩, fun i => -x18 i⟩))) (@DivisionRing.toRatAlgebra x12.K _ (@Params.spin._proof_3
     (⟨⟨⟨⟨⟨⟨PUnit.unit, x12⟩, capture⟩, x15⟩, x16⟩, x17⟩, fun i => -x18 i⟩)))) => @Matrix.diagonal capture x12.K (fun a b => propDecidable (a = b)) _ (fun l => x16 (x17 l) σ ^ (fun i => -x18 i) l))) (fun x x_1 => Matrix.map (Matrix.diagonal
     fun s => if x20 s = true then 1 else 0) (DFunLike.coe (Int.castRingHom x12.K)))))) _ _)))) (fun (x21 : FinEmb x12.K x13) => fun (σ : @AlgEquiv ℚ x12.K x12.K _ _ _ (@DivisionRing.toRatAlgebra x12.K _ (@Params.spin._proof_3
     (⟨⟨⟨⟨⟨⟨PUnit.unit, x12⟩, capture⟩, x15⟩, x16⟩, x17⟩, fun i => -x18 i⟩))) (@DivisionRing.toRatAlgebra x12.K _ (@Params.spin._proof_3 (⟨⟨⟨⟨⟨⟨PUnit.unit, x12⟩, capture⟩, x15⟩, x16⟩, x17⟩, fun i => -x18 i⟩)))) =>
     @Matrix.diagonal capture x12.K (fun a b => propDecidable (a = b)) _ (fun l => x16 (x17 l) σ ^ (fun i => -x18 i) l)) (fun x x_1 => Matrix.map (Matrix.diagonal fun s => if x20 s = true then 1 else 0) (DFunLike.coe
     (Int.castRingHom x12.K)))) (@HMul.hMul ((FinEmb x12.K x13) → (@AlgEquiv ℚ x12.K x12.K _ _ _ (@DivisionRing.toRatAlgebra x12.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x12⟩)) (@DivisionRing.toRatAlgebra x12.K _ (NF.Gal._proof_1
     ⟨PUnit.unit, x12⟩))) → Matrix capture capture x12.K) ((FinEmb x12.K x13) → (@AlgEquiv ℚ x12.K x12.K _ _ _ (@DivisionRing.toRatAlgebra x12.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x12⟩)) (@DivisionRing.toRatAlgebra x12.K _ (NF.Gal._proof_1
     ⟨PUnit.unit, x12⟩))) → Matrix capture capture x12.K) ((FinEmb x12.K x13) → (@AlgEquiv ℚ x12.K x12.K _ _ _ (@DivisionRing.toRatAlgebra x12.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x12⟩)) (@DivisionRing.toRatAlgebra x12.K _ (NF.Gal._proof_1
     ⟨PUnit.unit, x12⟩))) → Matrix capture capture x12.K) (@instHMul ((FinEmb x12.K x13) → (@AlgEquiv ℚ x12.K x12.K _ _ _ (@DivisionRing.toRatAlgebra x12.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x12⟩)) (@DivisionRing.toRatAlgebra x12.K _
     (NF.Gal._proof_1 ⟨PUnit.unit, x12⟩))) → Matrix capture capture x12.K) (@Pi.instMul (FinEmb x12.K x13) (fun (x21 : FinEmb x12.K x13) => (@AlgEquiv ℚ x12.K x12.K _ _ _ (@DivisionRing.toRatAlgebra x12.K _ (NF.Gal._proof_1
     ⟨PUnit.unit, x12⟩)) (@DivisionRing.toRatAlgebra x12.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x12⟩))) → Matrix capture capture x12.K) (fun (i : FinEmb x12.K x13) => @Pi.instMul (@AlgEquiv ℚ x12.K x12.K _ _ _ (@DivisionRing.toRatAlgebra x12.K _
     (NF.Gal._proof_1 ⟨PUnit.unit, x12⟩)) (@DivisionRing.toRatAlgebra x12.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x12⟩))) (fun a => Matrix capture capture x12.K) (fun (x22 : @AlgEquiv ℚ x12.K x12.K _ _ _ (@DivisionRing.toRatAlgebra x12.K _
     (NF.Gal._proof_1 ⟨PUnit.unit, x12⟩)) (@DivisionRing.toRatAlgebra x12.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x12⟩))) => @Matrix.instMulOfFintypeOfAddCommMonoid capture x12.K (@Fintype.ofFinite capture (@NF.instMulElArrMatOfHFinite_1._proof_1
     (@Sigma.mk ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ =>
     ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (@Sigma.mk ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ =>
     ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (@Subtype.mk ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) (@Sigma.mk ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type)
     (fun ρ => StationField) (@Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Type) (⟨PUnit.unit, FinEmb x12.K x13⟩) (@AlgEquiv ℚ x12.K x12.K _ _ _
     (@DivisionRing.toRatAlgebra x12.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x12⟩)) (@DivisionRing.toRatAlgebra x12.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x12⟩)))) capture) x12) x14) (fun x x_1 => Matrix.map (Matrix.diagonal fun s =>
     if x20 s = true then 1 else 0) (DFunLike.coe (Int.castRingHom x12.K)))) (fun (x23 : FinEmb x12.K x13) => fun (σ : @AlgEquiv ℚ x12.K x12.K _ _ _ (@DivisionRing.toRatAlgebra x12.K _ (@Params.spin._proof_3
     (⟨⟨⟨⟨⟨⟨PUnit.unit, x12⟩, capture⟩, x15⟩, x16⟩, x17⟩, fun i => -x18 i⟩))) (@DivisionRing.toRatAlgebra x12.K _ (@Params.spin._proof_3 (⟨⟨⟨⟨⟨⟨PUnit.unit, x12⟩, capture⟩, x15⟩, x16⟩, x17⟩, fun i => -x18 i⟩)))) =>
     @Matrix.diagonal capture x12.K (fun a b => propDecidable (a = b)) _ (fun l => x16 (x17 l) σ ^ (fun i => -x18 i) l))))) _ _)))) (fun x x_1 => Matrix.map (Matrix.diagonal fun s => if x20 s = true then 1 else 0) (DFunLike.coe
     (Int.castRingHom x12.K))) (fun (x21 : FinEmb x12.K x13) => fun (σ : @AlgEquiv ℚ x12.K x12.K _ _ _ (@DivisionRing.toRatAlgebra x12.K _ (@Params.spin._proof_3 (⟨⟨⟨⟨⟨⟨PUnit.unit, x12⟩, capture⟩, x15⟩, x16⟩, x17⟩, fun i => -x18 i⟩)))
     (@DivisionRing.toRatAlgebra x12.K _ (@Params.spin._proof_3 (⟨⟨⟨⟨⟨⟨PUnit.unit, x12⟩, capture⟩, x15⟩, x16⟩, x17⟩, fun i => -x18 i⟩)))) => @Matrix.diagonal capture x12.K (fun a b => propDecidable (a = b)) _ (fun l => x16
     (x17 l) σ ^ (fun i => -x18 i) l))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _
      let q4 := GermKit.U.standard Type
      let q5 := z.toParams
      let q6 := q5.L
      let q12 := q5.k
      let q21 := NF.Gal q12
      let q23 := NF.K q12
      let q26 := Arr q21 q23
      let q45 := Arr q6 (fixed ℤ)
      let q49 := DecEqObj q6
      let q56 := Swatch q6
      let q57 := NF.fin q12 t.p
      let q58 := Params.spin q5 t.f t.label (negative t)
      let q59 := Params.atPrime q5 t.p q58
      let q60 := Params.front q5 (zMask c)
      let q61 := Params.vertical q5 t.p q60
      have q62 := @NF.instMulElArrMatOfHFinite_1._proof_2 q12 q57 q21 _ (Settings.finite q5.toSettings) q59 q61
      have q81 := @Params.spin._proof_1 q5 t.J t.f t.label (negative t)
      have q106 := fun (q88 : ShelfModel.Stage) => have q104 := (fun (q89 : ShelfModel.Sample → Type) (q90 : Rep q88 q6 q89) => have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ q89 (@Transfer.Prog.models_empty q88) q90 :);
        have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q91 (@Transfer.tr_std q88 Type ℤ) :); have q93 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q92 :); have q103 := (fun
        (q94 : Reidx q88) (q95 : (i : ShelfModel.Sample) → q89 (q94.run i) → ℤ) (q96 : Rep q94.stage t.k q95) => have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => q89 (q94.run i))
        (@Transfer.Prog.models_empty q94.stage) (@Rep.reidx q88 q4 _ _ q89 q90 q94) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q97 (@Transfer.tr_std q94.stage Type ℤ) :);
        have q99 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5.L _ (fun i => q89 (q94.run i)) (@Transfer.Prog.models_empty q94.stage)
        (@Rep.reidx q88 q4 _ _ q89 q90 q94) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℤ) q45 _ t.k _ q95 q100 q96 :); have q102 := (@Transfer.Prog.fits q94.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℤ)) (fun ρ =>
        ρ.1.2 → ℤ) (fun ρ i => -ρ.2 i) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℤ) q45 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q6) t.k) q45 (fun i => ⟨⟨PUnit.unit, q89
        (q94.run i)⟩, q95 i⟩) q101 q99 :); (Transfer.doneBase q94.stage _ q102 :) :); (Transfer.discharge _ _ q45 _ _ q93 q103 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q88 (Type 1) Type) q104 :)
      let q111 := Arr q57 (Arr q21 (NF.mat q12 q6 q6))
      have q112 := Settings.finite q5.toSettings
      let q114 := Params.vert q5 q60
      let q115 := Params.squareInt q5 (zMask c)
      have q128 := @NF.instMulElArrMatOfHFinite_1._proof_2 q12 q57 q21 _ q112 q61 q59
      have q156 := fun (q1 : ShelfModel.Stage) => have q154 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q6 q2) => have q7 := (Transfer.tr_fact (IsHFinite q6) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ q4 _ q6 _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q153 := (fun (q8 : Reidx q1) (q9 : ∀ (i : ShelfModel.Sample), Finite (q2 (q8.run i))) => have q15 := (Transfer.tr_fact (IsHFinite q6) _
        (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q6 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ _ q2 q3 q8))) :); have q151 := (fun (q10 : ShelfModel.Sample → StationField)
        (q11 : Rep q8.stage q12 q10) => have q149 := (fun (q13 : ShelfModel.Sample → Nat.Primes) (q14 : Rep q8.stage t.p q13) => have q147 := (fun (q16 : Reidx q8.stage) (q17 : ∀ (i : ShelfModel.Sample), Finite (q2 (q8.run (q16.run i)))) =>
        have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _ (fun i => Gal((q10 (q16.run i)).K/ℚ)) (@Transfer.Prog.models_empty q16.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ q12 _ _ (@Transfer.Prog.models_empty q16.stage) (@Rep.reidx _ _ _ _ q10 q11 q16))) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q23 _ (fun i => (q10 (q16.run i)).K) q22
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q12 _ _ (@Transfer.Prog.models_empty q16.stage) (@Rep.reidx _ _ _ _ q10 q11 q16))) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q24 :); have q145 := (fun (q18 : ShelfModel.Sample → Type) (q19 : Rep q16.stage t.J q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ t.J _ q18 (@Transfer.Prog.models_empty q16.stage) q19 :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q26 _ (fun i => Gal((q10 (q16.run i)).K/ℚ) → (q10 (q16.run i)).K) q20 q25 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :);
        have q143 := (fun (q29 : Reidx q16.stage) (q30 : (i : ShelfModel.Sample) → q18 (q29.run i) → Gal((q10 (q16.run (q29.run i))).K/ℚ) → (q10 (q16.run (q29.run i))).K) (q31 : Rep q29.stage t.f q30) =>
        have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => q2 (q8.run (q16.run (q29.run i)))) (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx q1 q4 _ _ q2 q3 q8) q16) q29) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ t.J _ (fun i => q18 (q29.run i)) q32 (Rep.reidx q19 q29) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q33 :); have q142 := (fun (q35 : Reidx q29.stage) (q36 : (i : ShelfModel.Sample) → q2 (q8.run (q16.run (q29.run (q35.run i)))) → q18 (q29.run (q35.run i))) (q37 : Rep q35.stage t.label q36) => have q38 := (Rep.reidx
        (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx q1 q4 _ _ q2 q3 q8) q16) q29) q35 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => q2 (q8.run (q16.run (q29.run (q35.run i)))))
        (@Transfer.Prog.models_empty q35.stage) q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q39 (@Transfer.tr_std q35.stage Type ℤ) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q40 :); have q68 := (Rep.reidx (Rep.reidx (Rep.reidx q14 q16) q29) q35 :); have q141 := (fun (q42 : Reidx q35.stage) (q43 : (i : ShelfModel.Sample) → q2 (q8.run (q16.run (q29.run (q35.run (q42.run i))))) → ℤ)
        (q44 : Rep q42.stage t.k q43) => have q66 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q10 q11 q16) q29) q35) q42 :); have q82 := (Rep.reidx (Rep.reidx (Rep.reidx q19 q29) q35) q42 :);
        have q139 := (fun (q46 : Reidx q42.stage) (q47 : (i : ShelfModel.Sample) → DecidableEq (q2 (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run i)))))))) (q48 : Rep q46.stage (I := q49) (α := fun (i : ShelfModel.Sample) =>
        DecidableEq (q2 (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run i)))))))) idxDec q47) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => q2 (q8.run (q16.run (q29.run (q35.run (q42.run
        (q46.run i))))))) (@Transfer.Prog.models_empty q46.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q38 q42) q46) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) q50
        (@Transfer.tr_std q46.stage Type Bool) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q51 :); have q138 := (fun (q53 : Reidx q46.stage) (q54 : (i : ShelfModel.Sample) → q2 (q8.run (q16.run (q29.run (q35.run
        (q42.run (q46.run (q53.run i))))))) → Bool) (q55 : Rep q53.stage c q54) => have q65 := (fun (q63 : ShelfModel.Sample) => q17 (q29.run (q35.run (q42.run (q46.run (q53.run q63))))) :); have q67 := (Transfer.Prog.models_push _
        (fun ρ => StationField) (fixed StationField) _ q12 _ (fun i => q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i))))))) (@Transfer.Prog.models_empty q53.stage) (Rep.reidx (Rep.reidx q66 q46) q53) :); have q69 := (Rep.reidx
        (Rep.reidx (Rep.reidx q68 q42) q46) q53 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ t.p _ (fun i => q13 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i))))))) q67 q69 :);
        have q71 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q57 _ (fun i => FinEmb (q10 (q16.run (q29.run (q35.run (q42.run (q46.run
        (q53.run i))))))).K (q13 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i)))))))) (@Transfer.Prog.models_empty q53.stage) q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _ (fun i => Gal((q10 (q16.run
        (q29.run (q35.run (q42.run (q46.run (q53.run i))))))).K/ℚ)) q72 (@Transfer.Prog.rep_readType _ _ _ _ _ q67) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => q2 (q8.run (q16.run (q29.run (q35.run
        (q42.run (q46.run (q53.run i)))))))) q73 (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q38 q42) q46) q53) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q12 _
        (fun i => q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i))))))) q74 (Rep.reidx (Rep.reidx q66 q46) q53) :); have q76 := (@Transfer.Prog.models_assumeProof q53.stage
        ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) _ (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => StationField) (fixed StationField)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q57) q21) q6) q12)
        (Settings.finite q5.toSettings) (fun i => ⟨⟨⟨⟨PUnit.unit, FinEmb (q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i))))))).K (q13 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i)))))))⟩, Gal((q10 (q16.run (q29.run
        (q35.run (q42.run (q46.run (q53.run i))))))).K/ℚ)⟩, q2 (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i)))))))⟩, q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i))))))⟩) q65 q75 :);
        have q77 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q5.k _ (fun i => q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i))))))) (@Transfer.Prog.models_empty q53.stage) (Rep.reidx
        (Rep.reidx q66 q46) q53) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ t.p _ (fun i => q13 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i))))))) q77 q69 :); have q79 := (Rep.reidx
        (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q38 q42) q46) q53 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5.L _ (fun i => q2 (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run
        (q53.run i)))))))) q78 q79 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5.L _ (fun i => q2 (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i)))))))) q77 q79 :);
        have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ t.J _ (fun i => q18 (q29.run (q35.run (q42.run (q46.run (q53.run i)))))) q83 (Rep.reidx (Rep.reidx q82 q46) q53) :); have q85 := (Rep.reidx (@Rep.reidx _ _ _ t.f _
        (@Rep.reidx _ _ _ t.f _ (@Rep.reidx _ _ _ t.f q30 q31 q35) q42) q46) q53 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Gal(ρ.1.1.2.K/ℚ) → ρ.1.1.2.K) (Arr t.J q26) _ t.f _ (fun i => q30 (q35.run (q42.run (q46.run
        (q53.run i))))) q84 q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr q6 t.J) _ t.label _ (fun i => q36 (q42.run (q46.run (q53.run i)))) q86 (@Rep.reidx _ _ _ t.label _ (@Rep.reidx _ _ _ t.label _
        (@Rep.reidx _ _ _ t.label q36 q37 q42) q46) q53) :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q106) _ (@Transfer.Prog.models_push _ _ _ q45 _ t.k _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q53.stage) q79) (@Rep.reidx _ q45 _ t.k _ (@Rep.reidx _ q45 _ t.k q43 q44 q46) q53)) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ℤ) q45 _ (negative t) _
        (fun i i_1 => -q43 (q46.run (q53.run i)) i_1) q87 q107 :); have q109 := (@Transfer.Prog.models_push q53.stage ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) (fun ρ => Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K)
        (Params.branch q5) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty q12) t.p) q6) q58 (fun i => ⟨⟨⟨PUnit.unit, q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i))))))⟩, q13 (q16.run (q29.run (q35.run (q42.run (q46.run
        (q53.run i))))))⟩, q2 (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i)))))))⟩) (fun (i : ShelfModel.Sample) => fun (σ : Gal((q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i))))))).K/ℚ)) =>
        @Matrix.diagonal (q2 (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i)))))))) ((q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i))))))).K) (fun a b => propDecidable (a = b)) _ (fun l => q30 (q35.run
        (q42.run (q46.run (q53.run i)))) (q36 (q42.run (q46.run (q53.run i))) l) σ ^ (-q43 (q46.run (q53.run i)) l)) :) q80 (Transfer.Prog.rep_read _ _ _ _ _ q81 _ q108) :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _
        (Params.atPrime._proof_1 q5 t.p q58) _ q109 :); have q113 := (@Transfer.Prog.models_push q53.stage ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ =>
        ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q111 (Transfer.Prog.assumeProof ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) (HFinite q6) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q57) q21) q6) q12) q112) q59 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, FinEmb (q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i))))))).K (q13 (q16.run
        (q29.run (q35.run (q42.run (q46.run (q53.run i)))))))⟩, Gal((q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i))))))).K/ℚ)⟩, q2 (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i)))))))⟩, q10 (q16.run (q29.run
        (q35.run (q42.run (q46.run (q53.run i))))))⟩, q17 (q29.run (q35.run (q42.run (q46.run (q53.run i)))))⟩) (fun (i : ShelfModel.Sample) => fun (x103 : FinEmb (q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i))))))).K (q13
        (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i)))))))) => fun (σ : Gal((q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i))))))).K/ℚ)) => @Matrix.diagonal (q2 (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run
        (q53.run i)))))))) ((q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i))))))).K) (fun a b => propDecidable (a = b)) _ (fun l => q30 (q35.run (q42.run (q46.run (q53.run i)))) (q36 (q42.run (q46.run
        (q53.run i))) l) σ ^ (-q43 (q46.run (q53.run i)) l)) :) q76 q110 :); have q116 := (Transfer.Prog.rep_read _ _ _ _ _ (@zMask._proof_1 q6 qi1 c) _ (@Transfer.Prog.models_push _ _ _ q56 _ c _ q54
        (@Transfer.Prog.models_push _ _ _ q49 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q6 _ _ (@Transfer.Prog.models_empty q53.stage) q79) (@Rep.reidx _ q49 _ _ q47 q48 q53)) q55) :);
        have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5.L _ (fun i => q2 (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i)))))))) (@Transfer.Prog.models_empty q53.stage) q79 :);
        have q118 := (@Transfer.Prog.models_push q53.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 ℤ) (zMat q6) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q6) (zMask c) (fun i => ⟨PUnit.unit, q2 (q8.run
        (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i)))))))⟩) (fun i => Matrix.diagonal fun s => if q54 i s = true then 1 else 0) q117 q116 :); have q119 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.squareInt._proof_1 q5
        (zMask c)) _ q118 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q5.k _ (fun i => q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i))))))) q117 (Rep.reidx
        (Rep.reidx q66 q46) q53) :); have q121 := (@Transfer.Prog.models_push q53.stage ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℤ) (Params.intSquare q5) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q6) q12) q115 (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i)))))))⟩, q10
        (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i))))))⟩) (fun i => Matrix.diagonal fun s => if q54 i s = true then 1 else 0) q120 q119 :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _
        (Params.fromInt._proof_1 q5 q115) _ q121 :); have q123 := (@Transfer.Prog.models_push q53.stage ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Matrix ρ.2 ρ.2 ρ.1.2.K) (Params.mat q5) (Transfer.Prog.push
        ((_ : PUnit.{1}) × StationField) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty q12) q6) q60 (fun i => ⟨⟨PUnit.unit, q10 (q16.run (q29.run (q35.run (q42.run (q46.run
        (q53.run i))))))⟩, q2 (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i)))))))⟩) (fun i => Matrix.map (Matrix.diagonal fun s => if q54 i s = true then 1 else 0) (DFunLike.coe (Int.castRingHom (q10 (q16.run (q29.run
        (q35.run (q42.run (q46.run (q53.run i))))))).K))) q83 q122 :); have q124 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.vert._proof_1 q5 q60) _ q123 :); have q125 := (@Transfer.Prog.models_push q53.stage
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) (fun ρ => Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K) (Params.branch q5) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => Type) q4
        (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty q12) t.p) q6) q114 (fun i => ⟨⟨⟨PUnit.unit, q10
        (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i))))))⟩, q13 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i))))))⟩, q2 (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i)))))))⟩) (fun i x => Matrix.map
        (Matrix.diagonal fun s => if q54 i s = true then 1 else 0) (DFunLike.coe (Int.castRingHom (q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i))))))).K))) q80 q124 :); have q126 := (Transfer.Prog.rep_read _ _ _ _ _
        (Params.atPrime._proof_1 q5 t.p q114) _ q125 :); have q127 := (@Transfer.Prog.models_push q53.stage
        ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ =>
        ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q111 (Transfer.Prog.push { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 } (fun
        (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) => ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q111 (Transfer.Prog.assumeProof
        ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) => Finite ρ.1.2) (HFinite q6) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) => StationField) (fixed StationField) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun
        (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Type) q4 Transfer.Prog.empty q57) q21) q6) q12) q112) q59) q61 (fun (i : ShelfModel.Sample) => @Sigma.mk ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ =>
        ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (⟨⟨⟨⟨⟨PUnit.unit, FinEmb (q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i))))))).K (q13 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i)))))))⟩, Gal((q10
        (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i))))))).K/ℚ)⟩, q2 (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i)))))))⟩, q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i))))))⟩, q17 (q29.run
        (q35.run (q42.run (q46.run (q53.run i)))))⟩) (fun (x118 : FinEmb (q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i))))))).K (q13 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i)))))))) => fun (σ : Gal((q10
        (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i))))))).K/ℚ)) => @Matrix.diagonal (q2 (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i)))))))) ((q10 (q16.run (q29.run (q35.run (q42.run (q46.run
        (q53.run i))))))).K) (fun a b => propDecidable (a = b)) _ (fun l => q30 (q35.run (q42.run (q46.run (q53.run i)))) (q36 (q42.run (q46.run (q53.run i))) l) σ ^ (-q43 (q46.run (q53.run i)) l))) :) (fun i x x_1 => Matrix.map
        (Matrix.diagonal fun s => if q54 i s = true then 1 else 0) (DFunLike.coe (Int.castRingHom (q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run i))))))).K))) q113 q126 :); have q129 := (Transfer.Prog.rep_read _ _ _ _ _ q128 _
        (@Transfer.Prog.models_push _ _ _ q111 _ q59 _ _ (@Transfer.Prog.models_push _ _ _ q111 _ q61 _ _ q76 q126) q110) :); have q130 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q62 _ q127) q129 :);
        have q136 : (∀ (q131 : ShelfModel.Sample), @Eq (FinEmb (q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K (q13 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))) → Gal((q10 (q16.run (q29.run
          (q35.run (q42.run (q46.run (q53.run q131))))))).K/ℚ) → Matrix (q2 (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131)))))))) (q2 (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131)))))))) (q10
          (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K) (@HMul.hMul (FinEmb (q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K (q13 (q16.run (q29.run (q35.run (q42.run (q46.run
          (q53.run q131))))))) → Gal((q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K/ℚ) → Matrix (q2 (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131)))))))) (q2 (q8.run (q16.run (q29.run (q35.run
          (q42.run (q46.run (q53.run q131)))))))) (q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K) (FinEmb (q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K (q13 (q16.run (q29.run (q35.run
          (q42.run (q46.run (q53.run q131))))))) → Gal((q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K/ℚ) → Matrix (q2 (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131)))))))) (q2 (q8.run (q16.run
          (q29.run (q35.run (q42.run (q46.run (q53.run q131)))))))) (q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K) (FinEmb (q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K (q13 (q16.run
          (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))) → Gal((q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K/ℚ) → Matrix (q2 (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131)))))))) (q2
          (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131)))))))) (q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K) (@instHMul (FinEmb (q10 (q16.run (q29.run (q35.run (q42.run (q46.run
          (q53.run q131))))))).K (q13 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))) → Gal((q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K/ℚ) → Matrix (q2 (q8.run (q16.run (q29.run (q35.run
          (q42.run (q46.run (q53.run q131)))))))) (q2 (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131)))))))) (q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K) (@Pi.instMul (FinEmb (q10 (q16.run
          (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K (q13 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131)))))))) (fun a => Gal((q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K/ℚ) → Matrix
          (q2 (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131)))))))) (q2 (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131)))))))) (q10 (q16.run (q29.run (q35.run (q42.run (q46.run
          (q53.run q131))))))).K) (fun (i : FinEmb (q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K (q13 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131)))))))) => @Pi.instMul (Gal((q10 (q16.run (q29.run
          (q35.run (q42.run (q46.run (q53.run q131))))))).K/ℚ)) (fun a => Matrix (q2 (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131)))))))) (q2 (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))))
          (q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K) (fun (x123 : Gal((q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K/ℚ)) => @Matrix.instMulOfFintypeOfAddCommMonoid (q2 (q8.run
          (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131)))))))) ((q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K) (Fintype.ofFinite (q2 (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run
          (q53.run q131))))))))) _ _)))) (fun (x122 : FinEmb (q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K (q13 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131)))))))) => fun (σ : Gal((q10 (q16.run
          (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K/ℚ)) => @Matrix.diagonal (q2 (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131)))))))) ((q10 (q16.run (q29.run (q35.run (q42.run (q46.run
          (q53.run q131))))))).K) (fun a b => propDecidable (a = b)) _ (fun l => q30 (q35.run (q42.run (q46.run (q53.run q131)))) (q36 (q42.run (q46.run (q53.run q131))) l) σ ^ (fun i => -q43 (q46.run (q53.run q131)) i) l)) (fun x x_1 =>
          Matrix.map (Matrix.diagonal fun s => if q54 q131 s = true then 1 else 0) (DFunLike.coe (Int.castRingHom (q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K)))) (@HMul.hMul (FinEmb (q10 (q16.run (q29.run
          (q35.run (q42.run (q46.run (q53.run q131))))))).K (q13 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))) → Gal((q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K/ℚ) → Matrix (q2 (q8.run
          (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131)))))))) (q2 (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131)))))))) (q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K) (FinEmb
          (q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K (q13 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))) → Gal((q10 (q16.run (q29.run (q35.run (q42.run (q46.run
          (q53.run q131))))))).K/ℚ) → Matrix (q2 (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131)))))))) (q2 (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131)))))))) (q10 (q16.run (q29.run (q35.run
          (q42.run (q46.run (q53.run q131))))))).K) (FinEmb (q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K (q13 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))) → Gal((q10 (q16.run (q29.run
          (q35.run (q42.run (q46.run (q53.run q131))))))).K/ℚ) → Matrix (q2 (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131)))))))) (q2 (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131)))))))) (q10
          (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K) (@instHMul (FinEmb (q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K (q13 (q16.run (q29.run (q35.run (q42.run (q46.run
          (q53.run q131))))))) → Gal((q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K/ℚ) → Matrix (q2 (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131)))))))) (q2 (q8.run (q16.run (q29.run (q35.run
          (q42.run (q46.run (q53.run q131)))))))) (q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K) (@Pi.instMul (FinEmb (q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K (q13 (q16.run (q29.run
          (q35.run (q42.run (q46.run (q53.run q131)))))))) (fun a => Gal((q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K/ℚ) → Matrix (q2 (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131)))))))) (q2
          (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131)))))))) (q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K) (fun (i : FinEmb (q10 (q16.run (q29.run (q35.run (q42.run (q46.run
          (q53.run q131))))))).K (q13 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131)))))))) => @Pi.instMul (Gal((q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K/ℚ)) (fun a => Matrix (q2 (q8.run (q16.run
          (q29.run (q35.run (q42.run (q46.run (q53.run q131)))))))) (q2 (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131)))))))) (q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K) (fun
          (x123 : Gal((q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K/ℚ)) => @Matrix.instMulOfFintypeOfAddCommMonoid (q2 (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131)))))))) ((q10 (q16.run
          (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K) (Fintype.ofFinite (q2 (q8.run (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))))) _ _)))) (fun x x_1 => Matrix.map (Matrix.diagonal fun s =>
          if q54 q131 s = true then 1 else 0) (DFunLike.coe (Int.castRingHom (q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K))) (fun (x122 : FinEmb (q10 (q16.run (q29.run (q35.run (q42.run (q46.run
          (q53.run q131))))))).K (q13 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131)))))))) => fun (σ : Gal((q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K/ℚ)) => @Matrix.diagonal (q2 (q8.run (q16.run
          (q29.run (q35.run (q42.run (q46.run (q53.run q131)))))))) ((q10 (q16.run (q29.run (q35.run (q42.run (q46.run (q53.run q131))))))).K) (fun a b => propDecidable (a = b)) _ (fun l => q30 (q35.run (q42.run (q46.run (q53.run q131))))
          (q36 (q42.run (q46.run (q53.run q131))) l) σ ^ (fun i => -q43 (q46.run (q53.run q131)) i) l))) :) := (fun (q131 : ShelfModel.Sample) => let q132 := (q42.run (q46.run (q53.run q131)) :); let q133 := (q29.run (q35.run q132) :);
        let q134 := (q16.run q133 :); (q0 _ (q9 q134) (q10 q134) (q13 q134) (q17 q133) (q18 q133) (q30 (q35.run q132)) (q36 q132) (q43 (q46.run (q53.run q131))) (q47 (q53.run q131)) (q54 q131) :) :); (Transfer.doneBase q53.stage _
        (Transfer.finish _ _ q130 q136) :) :); (Transfer.discharge _ _ q56 _ _ q52 q138 :) :); (Transfer.discharge _ _ q49 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q6 _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ _ _ q38 q42))) q139 :) :); (Transfer.discharge _ _ q45 _ _ q41 q141 :) :); (Transfer.discharge _ _ (Arr q6 t.J) _ _ q34 q142 :) :); (Transfer.discharge _ _
        (Arr t.J q26) _ _ q28 q143 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16.stage (Type 1) Type) q145 :) :); (Transfer.dischargeProof _ _ _ (id (Settings.finite q5.toSettings)) _ q15 q147 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type Nat.Primes) q149 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage (Type 1) StationField) q151 :) :);
        (Transfer.dischargeProof _ _ _ fin _ q7 q153 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q154 :)
      exact Transfer.doneClose _ _ q156); clear c fin; intro capture fin capture capture capture capture capture capture capture capture c)
  let := @Fintype.ofFinite _ fin
  funext v σ
  ext i j
  rw [Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply]
  beta_reduce
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply, Matrix.diagonal_apply]
  split
  · rename_i h; subst j; exact mul_comm ..
  · simp

end

/-- Walk twisted before clearing. -/
abbrev tilt (s) := (t.R s).comp ((t.hw s).comp (t.change s))
omit [Pages z] in
lemma legal_tilt : Legal t.tilt := by unfold tilt; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J) (Plot.app (legal_can t J) ‹Plot x›)) (Plot.app (legal_sep t J) ‹Plot x›))
                                        (Plot.app (legal_can t J) ‹Plot x›)) (Plot.app (legal_R t J) ‹Plot x›)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J) (Plot.app (legal_can t J) ‹Plot x›)) (Plot.app
  (legal_sep t J) ‹Plot x›)) (Plot.app (legal_sep t J) ‹Plot x›)) (Plot.app (legal_hw t J) ‹Plot x›)) (Plot.app (legal_change t J) ‹Plot x›))

lemma trim_tilt (i) :
    (t.trim i).comp (t.tilt t.s) = (t.tilt (t.cut i)).comp (t.trim i) := by
  have res := t.cut_le i
  unfold trim tilt R hw Plates.brY change Plates.changeY back
  rw [← Hom.comp_assoc, z.resY_fly t.live res t.has z.valid_sep z.valid_canon (t.flies_R le_rfl),
    Hom.comp_assoc, ← Hom.comp_assoc (z.resY ..),
    z.resY_fly t.live res t.has z.valid_sep z.valid_sep (t.flies_spin ..), Hom.comp_assoc,
    z.resY_fly t.live res t.has z.valid_canon z.valid_sep (t.flies_change ..)]
  simp only [Hom.comp_assoc]

variable {s : Slot} (h : s ≤ t.s)
include h

lemma tilt_proj (c) :
    (t.tilt s).comp (t.proj s .canon c) = (t.proj s .canon c).comp (t.tilt s) := by
  rw [tilt, Hom.comp_assoc, Hom.comp_assoc, t.change_lane h,
    ← Hom.comp_assoc (t.hw _), t.hw_proj (t.live.mono h), Hom.comp_assoc,
    ← Hom.comp_assoc, t.R_lane h, Hom.comp_assoc]

lemma tilt_proj_rank (c) :
    ((t.proj s .canon c).comp (t.walk s)).rank ≤
      ((t.proj s .canon c).comp (t.tilt s)).rank := by
  rw [← t.R_change h, tilt, ← Hom.comp_assoc, ← Hom.comp_assoc (t.proj ..) (t.R s),
      ← t.R_lane h]
  simp only [Hom.rank, Hom.range, Hom.image_comp]
  let M := t.proj s .sep c
  let V := M.image (t.change s).range
  let U := M.image ((t.hw s).image (t.change s).range)
  have e : U.dim = V.dim := by
    rw [← (t.hw_bij (t.live.mono h)).1.dim_image V]
    unfold U V M
    rw [← Hom.image_comp, ← Hom.image_comp, t.hw_proj (t.live.mono h)]
  have k : U ⊓ (t.R s).ker ≤ V ⊓ (t.R s).ker := by
    refine le_inf ?_ inf_le_right
    rw [Obj.Sub.le_iff]
    intro x hx
    obtain ⟨u,r⟩ := Obj.Sub.mem_inf.mp hx
    refine Hom.mem_image.mpr ⟨x,t.late_range h (t.R_ker h r),?_⟩
    obtain ⟨y,_,rfl⟩ := Hom.mem_image.mp u
    rw [← Hom.comp_apply, t.proj_idem (t.live.mono h) z.valid_sep]
  change ((t.R s).image V).dim ≤ ((t.R s).image U).dim
  linarith only [e, Obj.Sub.dim_mono k, (t.R s).dim_inf_ker_add_image U,
    (t.R s).dim_inf_ker_add_image V]
