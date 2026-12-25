-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Ink
public import OAI.NumberTheory.EllipticRank.SAM.Fill
public import OAI.NumberTheory.RankCircuits.NSA.IPredSum

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
open Mask IPred Flag
open scoped Classical
variable {A I : NSA.Obj.{0}}

namespace Screen

/-- Pairing flag against mask indicator; supermodular set function. -/
def mass (s : Screen A V) (F : V.Flag) (p : IPred A) := F.moment (s.atSet p)
theorem legal_mass (s : Screen A V) : Legal s.mass := by unfold mass; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (legal_moment J_1) (legal_auto V J_1)) (Plot.app
                                                           (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (s.legal_atSet J_1) ‹Plot x_1›)

variable (s : Screen A V)
variable {F : V.Flag} {p q : IPred A}

theorem mass_mono (h : F.Within 0 1) (l : ∀ a, a ∈ p → a ∈ q) :
    s.mass F p ≤ s.mass F q := moment_mono h (s.mono l)

theorem mass_none (F) (l : ∀ a, a ∉ p) : s.mass F p = 0 := by
  rw [mass,s.none l,moment_bot]

theorem mass_nonneg (h : F.Within 0 1) (p) : 0 ≤ s.mass F p := moment_nonneg h _

theorem mass_all (F) (l : ∀ a, a ∈ p) : s.mass F p = F.tr := by
  rw [mass,s.all l,moment_top]

def count (e : I ⟶ᵢ IPred A) (t : IPred I) : A ⟶ᵢ fixed ℕ :=
  Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% ρ.2) → Prop)) × ((delta% (delta% ρ.1).2) → (delta% (delta% (delta% ρ.1).1).2) → Prop)) (fun ρ => (delta% (delta% (delta% (delta% ρ.1).1).1).2) → ℕ) (fun ρ a =>
    Nat.card { i // (delta% (delta% ρ.1).2) i ∧ (delta% ρ.2) i a }) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% ρ.2) → Prop)) (fun ρ => (delta% (delta% ρ.1).2) → (delta% (delta% (delta% ρ.1).1).2) → Prop)
    (Arr I (IPred A)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (delta% ρ.2) → Prop) (IPred I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) I) t) e) (Arr A (fixed ℕ)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have qq35 := fun (qq1 : ShelfModel.Stage) => have qq33 := (fun (qq2 : ShelfModel.Sample → Type) (qq3 : NSA.Rep qq1 I qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ qq2
         (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) qq4 (@Transfer.tr_std qq1 Type Prop) :);
         have qq6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq5 :); have qq32 := (fun (qq7 : Reidx qq1) (qq8 : (i : ShelfModel.Sample) → qq2 (qq7.run i) → Prop) (qq9 : NSA.Rep qq7.stage t qq8) =>
         have qq12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => qq2 (qq7.run i)) (@Transfer.Prog.models_empty qq7.stage) (Rep.reidx qq3 qq7) :); have qq30 := (fun
         (qq10 : ShelfModel.Sample → Type) (qq11 : NSA.Rep qq7.stage A qq10) => have qq13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ qq10 (@Transfer.Prog.models_empty qq7.stage) qq11 :);
         have qq14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) qq13 (@Transfer.tr_std qq7.stage Type Prop) :); have qq15 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 → ρ.2) _ _ qq14 :); have qq16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (IPred A) _ (fun i => qq10 i → Prop) qq12 qq15 :); have qq17 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 → ρ.2) _ _ qq16 :); have qq28 := (fun (qq18 : Reidx qq7.stage) (qq19 : (i : ShelfModel.Sample) → qq2 (qq7.run (qq18.run i)) → qq10 (qq18.run i) → Prop) (qq20 : NSA.Rep qq18.stage e qq19) =>
         have qq21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => qq10 (qq18.run i)) (@Transfer.Prog.models_empty qq18.stage) (Rep.reidx qq11 qq18) :); have qq22 := (Transfer.Prog.models_push _
         (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => qq2 (qq7.run (qq18.run i))) qq21 (Rep.reidx (Rep.reidx qq3 qq7) qq18) :); have qq23 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ t _ (fun i => qq8
         (qq18.run i)) qq22 (Rep.reidx qq9 qq18) :); have qq24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → Prop) (Arr I (IPred A)) _ e _ qq19 qq23 qq20 :); have qq25 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) qq21 (@Transfer.tr_std qq18.stage Type ℕ) :); have qq26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq25 :); have qq27 := (@Transfer.Prog.fits qq18.stage
         ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → ρ.1.1.2 → Prop)) (fun ρ => ρ.1.1.1.2 → ℕ) (fun ρ a => Nat.card { i // ρ.1.2 i ∧ ρ.2 i a }) (Transfer.Prog.push
         ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → ρ.1.1.2 → Prop) (Arr I (IPred A)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push
         ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) I) t) e) (Arr A (fixed ℕ)) (fun i => ⟨⟨⟨⟨PUnit.unit, qq10
         (qq18.run i)⟩, qq2 (qq7.run (qq18.run i))⟩, qq8 (qq18.run i)⟩, qq19 i⟩) qq24 qq26 :); (Transfer.doneBase qq18.stage _ qq27 :) :); (Transfer.discharge _ _ (Arr I (IPred A)) _ _ qq17 qq28 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std qq7.stage (Type 1) Type) qq30 :) :); (Transfer.discharge _ _ (IPred I) _ _ qq6 qq32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq33 :)
       exact Transfer.doneClose _ _ qq35))

variable [G.Small I]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Pair against overlap-count flags, using pairing superadditivity,
to pay for the individual masses. -/
theorem overlap (h : F.Within 0 1) (e : I ⟶ᵢ IPred A) (p : IPred A)
    (b : ℝˢ) (z : 0 ≤ b) (m : G.Mod b)
    (bound : ∀ a, (count e fullP a : ℝˢ) ≤ if a ∈ p then b else 0) :
    Scale.sum (fun i => s.mass F (e i)) ≤ G.res b * s.mass F p := by
  have := G.small_hFinite I
  let X t := s.ink (hcard I) (count e t)
    (fun a => by (suffices q0 : ∀ {I : Type}, Finite I → ∀ {A : Type} (t : I → Prop) (e : I → A → Prop) (a : A), (fun a => Nat.card { i // t i ∧ e i a }) a ≤ Nat.card I from (by
                     set_option backward.isDefEq.respectTransparency false in
                     let q4 := GermKit.U.standard Type
                     let q25 := Arr I (IPred A)
                     have q62 := fun (q29 : ShelfModel.Stage) => have q60 := (fun (q30 : ShelfModel.Sample → Type) (q31 : NSA.Rep q29 I q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q30
                       (@Transfer.Prog.models_empty q29) q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q32 (@Transfer.tr_std q29 Type Prop) :); have q34 := (Transfer.Prog.rep_readType _
                       (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :); have q59 := (fun (q35 : Reidx q29) (q36 : (i : ShelfModel.Sample) → q30 (q35.run i) → Prop) (q37 : NSA.Rep q35.stage t q36) => have q40 := (Transfer.Prog.models_push _ (fun ρ =>
                       Type) q4 _ I _ (fun i => q30 (q35.run i)) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx q31 q35) :); have q57 := (fun (q38 : ShelfModel.Sample → Type) (q39 : NSA.Rep q35.stage A q38) =>
                       have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q38 (@Transfer.Prog.models_empty q35.stage) q39 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q41
                       (@Transfer.tr_std q35.stage Type Prop) :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (IPred A) _ (fun i =>
                       q38 i → Prop) q40 q43 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q44 :); have q56 := (fun (q46 : Reidx q35.stage) (q47 : (i : ShelfModel.Sample) → q30 (q35.run (q46.run i)) → q38
                       (q46.run i) → Prop) (q48 : NSA.Rep q46.stage e q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q38 (q46.run i)) (@Transfer.Prog.models_empty q46.stage) (Rep.reidx q39 q46) :);
                       have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q30 (q35.run (q46.run i))) q49 (Rep.reidx (Rep.reidx q31 q35) q46) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop)
                       (IPred I) _ t _ (fun i => q36 (q46.run i)) q50 (Rep.reidx q37 q46) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → Prop) q25 _ e _ q47 q51 q48 :); have q53 := (Transfer.Prog.models_push _
                       (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q49 (@Transfer.tr_std q46.stage Type ℕ) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q53 :); have q55 := (@Transfer.Prog.fits q46.stage
                       ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → ρ.1.1.2 → Prop)) (fun ρ => ρ.1.1.1.2 → ℕ) (fun ρ a => Nat.card { i // ρ.1.2 i ∧ ρ.2 i a }) (Transfer.Prog.push
                       ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → ρ.1.1.2 → Prop) q25 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push
                       ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) I) t) e) (Arr A (fixed ℕ)) (fun i => ⟨⟨⟨⟨PUnit.unit, q38 (q46.run i)⟩, q30 (q35.run
                       (q46.run i))⟩, q36 (q46.run i)⟩, q47 i⟩) q52 q54 :); (Transfer.doneBase q46.stage _ q55 :) :); (Transfer.discharge _ _ q25 _ _ q45 q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35.stage
                       (Type 1) Type) q57 :) :); (Transfer.discharge _ _ (IPred I) _ _ q34 q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 (Type 1) Type) q60 :)
                     have q90 := fun (q1 : ShelfModel.Stage) => have q88 := (fun (q2 : ShelfModel.Sample → Type) (q3 : NSA.Rep q1 I q2) => have q5 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _
                       (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q87 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), Finite (q2 (q6.run i))) =>
                       have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
                       (fixed Prop) _ (fun i => Prop) q10 (@Transfer.tr_std q6.stage Type Prop) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q85 := (fun (q8 : ShelfModel.Sample → Type)
                       (q9 : NSA.Rep q6.stage A q8) => have q84 := (fun (q13 : Reidx q6.stage) (q14 : (i : ShelfModel.Sample) → q2 (q6.run (q13.run i)) → Prop) (q15 : NSA.Rep q13.stage t q14) => have q16 := (Transfer.Prog.models_push _
                       (fun ρ => Type) q4 _ I _ (fun i => q2 (q6.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q6) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q8
                       (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q9 q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q17 (@Transfer.tr_std q13.stage Type Prop) :);
                       have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (IPred A) _ (fun i => q8 (q13.run i) → Prop) q16 q19 :);
                       have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q83 := (fun (q22 : Reidx q13.stage) (q23 : (i : ShelfModel.Sample) → q2 (q6.run (q13.run (q22.run i))) → q8 (q13.run
                       (q22.run i)) → Prop) (q24 : NSA.Rep q22.stage e q23) => have q81 := (fun (q26 : Reidx q22.stage) (q27 : (i : ShelfModel.Sample) → q8 (q13.run (q22.run (q26.run i)))) (q28 : NSA.Rep q26.stage a q27) =>
                       have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q8 (q13.run (q22.run (q26.run i)))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx (Rep.reidx q9 q13) q22) q26) :);
                       have q64 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q13) q22) q26 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q6.run (q13.run (q22.run (q26.run i))))) q63 q64 :);
                       have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ t _ (fun i => q14 (q22.run (q26.run i))) q65 (Rep.reidx (Rep.reidx q15 q22) q26) :); have q67 := (Transfer.Prog.models_push _ (fun ρ =>
                       ρ.1.2 → ρ.1.1.2 → Prop) q25 _ e _ (fun i => q23 (q26.run i)) q66 (@Rep.reidx _ q25 _ e q23 q24 q26) :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q62) _ q67 :);
                       have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q63 (@Transfer.tr_std q26.stage Type ℕ) :); have q70 := (@Transfer.Prog.models_push q26.stage
                       ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A)
                       (fixed ℕ)) (count e t) (fun i => ⟨⟨PUnit.unit, q8 (q13.run (q22.run (q26.run i)))⟩, ℕ⟩) (fun i a => Nat.card { i_1 // q14 (q22.run (q26.run i)) i_1 ∧ q23 (q26.run i) i_1 a }) q69 q68 :);
                       have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ q27 q70 q28 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed ℕ) (count e t) a) _ q71 :);
                       have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval (count e t) a) _ (fun i => Nat.card { i_1 // q14 (q22.run (q26.run i)) i_1 ∧ q23 (q26.run i) i_1 (q27 i) })
                       (@Transfer.Prog.models_empty q26.stage) q72 :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _
                       (@Transfer.Prog.models_empty q26.stage) q64) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard I) _ (fun i => Nat.card (q2 (q6.run (q13.run (q22.run (q26.run i)))))) q73 q74 :);
                       have q76 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q75 :); have q79 := (fun (q77 : ShelfModel.Sample) => @q0 _ (q7 (q13.run (q22.run (q26.run q77)))) (q8 (q13.run (q22.run (q26.run q77)))) (q14
                       (q22.run (q26.run q77))) (q23 (q26.run q77)) (q27 q77) :); (Transfer.doneBase q26.stage _ (Transfer.finish _ _ q76 q79) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q9 q13) q22) q81 :) :);
                       (Transfer.discharge _ _ q25 _ _ q21 q83 :) :); (Transfer.discharge _ _ (IPred I) _ _ q12 q84 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6.stage (Type 1) Type) q85 :) :);
                       (Transfer.dischargeProof _ _ _ this _ q5 q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q88 :)
                     exact Transfer.doneClose _ _ q90); rename_i qc0; clear A I s qc0 overlap e p bound this t a; intro I this A t e a); exact Nat.card_le_card_of_injective _ Subtype.val_injective)
    1 (G.small_mod I) G.mod_one
  have w t : s.Paint (fun a => count e t a) (X t) :=
    (s.paint_ink ..).congr fun _ => one_mul _
  have r : X emptyP = 0 := (w _).eq s.paint_zero (by (suffices q0 : ∀ {x20 : Type}, ∀ {x21 : Type}, ∀ (x22 : x21 → x20 → Prop), ∀ (a : x20), @Eq ℝ (Nat.cast ((fun a => Nat.card { i // (fun x => False) i ∧ x22 i a }) a)) 0 from (by
                                                         set_option backward.isDefEq.respectTransparency false in
                                                         let q4 := GermKit.U.standard Type
                                                         let q16 := Arr I (IPred A)
                                                         let q48 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) I
                                                         have q56 := fun (q22 : ShelfModel.Stage) => have q54 := (fun (q23 : ShelfModel.Sample → Type) (q24 : NSA.Rep q22 I q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Type) q4 _ I _ q23 (@Transfer.Prog.models_empty q22) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q25
                                                           (@Transfer.tr_std q22 Type Prop) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q53 := (fun (q28 : Reidx q22)
                                                           (q29 : (i : ShelfModel.Sample) → q23 (q28.run i) → Prop) (q30 : NSA.Rep q28.stage (I := IPred I) (α := fun (i : ShelfModel.Sample) => q23 (q28.run i) → Prop) emptyP q29) =>
                                                           have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q23 (q28.run i)) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx q24 q28) :); have q51 := (fun
                                                           (q31 : ShelfModel.Sample → Type) (q32 : NSA.Rep q28.stage A q31) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q31
                                                           (@Transfer.Prog.models_empty q28.stage) q32 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q34
                                                           (@Transfer.tr_std q28.stage Type Prop) :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
                                                           (IPred A) _ (fun i => q31 i → Prop) q33 q36 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q37 :); have q50 := (fun (q39 : Reidx q28.stage)
                                                           (q40 : (i : ShelfModel.Sample) → q23 (q28.run (q39.run i)) → q31 (q39.run i) → Prop) (q41 : NSA.Rep q39.stage e q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Type) q4 _ A _ (fun i => q31 (q39.run i)) (@Transfer.Prog.models_empty q39.stage) (Rep.reidx q32 q39) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i =>
                                                           q23 (q28.run (q39.run i))) q42 (Rep.reidx (Rep.reidx q24 q28) q39) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ emptyP _ (fun i => q29
                                                           (q39.run i)) q43 (Rep.reidx q30 q39) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → Prop) q16 _ e _ q40 q44 q41 :);
                                                           have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q42 (@Transfer.tr_std q39.stage Type ℕ) :); have q47 := (Transfer.Prog.rep_readType _
                                                           (fun ρ => ρ.1.2 → ρ.2) _ _ q46 :); have q49 := (@Transfer.Prog.fits q39.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → ρ.1.1.2 → Prop)) (fun ρ =>
                                                           ρ.1.1.1.2 → ℕ) (fun ρ a => Nat.card { i // ρ.1.2 i ∧ ρ.2 i a }) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → ρ.1.1.2 → Prop) q16
                                                           (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → Prop) (IPred I) q48 emptyP) e) (Arr A (fixed ℕ)) (fun i => ⟨⟨⟨⟨PUnit.unit, q31 (q39.run i)⟩, q23 (q28.run
                                                           (q39.run i))⟩, q29 (q39.run i)⟩, q40 i⟩) q45 q47 :); (Transfer.doneBase q39.stage _ q49 :) :); (Transfer.discharge _ _ q16 _ _ q38 q50 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                           (@Transfer.tr_std q28.stage (Type 1) Type) q51 :) :); (Transfer.discharge _ _ (IPred I) _ _ q27 q53 :) :);
                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 (Type 1) Type) q54 :)
                                                         have q82 := fun (q1 : ShelfModel.Stage) => have q80 := (fun (q2 : ShelfModel.Sample → Type) (q3 : NSA.Rep q1 A q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Type) q4 _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q8
                                                           (@Transfer.tr_std q1 Type Prop) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q78 := (fun (q5 : ShelfModel.Sample → Type)
                                                           (q6 : NSA.Rep q1 I q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q11 := (Transfer.Prog.models_push _
                                                           (fun ρ => Type) q4 _ (IPred A) _ (fun i => q2 i → Prop) q7 q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q77 := (fun (q13 : Reidx q1)
                                                           (q14 : (i : ShelfModel.Sample) → q5 (q13.run i) → q2 (q13.run i) → Prop) (q15 : NSA.Rep q13.stage e q14) =>
                                                           have q71 : (∀ (q17 : NSA.Obj.El A), ∀ (q18 : Reidx q13.stage), ∀ (q19 : (i : ShelfModel.Sample) → q2 (q13.run (q18.run i))), (NSA.Rep q18.stage q17 q19) → @Transfer.Tr q18.stage
                                                             (@Eq (NSA.Obj.El (fixed ℝ)) (hnatCast (ieval (count e emptyP) q17)) (std 0)) (fun (i : ShelfModel.Sample) => @Eq ℝ (@Nat.cast ℝ _ ((@Sigma.mk Unit (fun (ρ : Unit) =>
                                                             Nat) Unit.unit (Nat.card (@Subtype (q5 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 i))) fun (i_1 : q5 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q18 i))) =>
                                                             And False (q14 (@Reidx.run (@Reidx.stage q1 q13) q18 i) i_1 (q19 i))))).2)) 0)) := (fun (q17 : NSA.Obj.El A) (q18 : Reidx q13.stage) (q19 : (i : ShelfModel.Sample) → q2 (q13.run
                                                           (q18.run i))) (q20 : NSA.Rep q18.stage q17 q19) => let q21 := (ieval (count e emptyP) q17 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q13.run
                                                           (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q6 q13) q18) :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@emptyP._proof_1 I) _ q57 :);
                                                           have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q13.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q3 q13) q18) :);
                                                           have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q13.run (q18.run i))) q59 (Rep.reidx (Rep.reidx q6 q13) q18) :);
                                                           have q61 := (@Transfer.Prog.models_push q18.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → Prop) (IPred I) q48 emptyP (fun i => ⟨⟨PUnit.unit, q2 (q13.run
                                                           (q18.run i))⟩, q5 (q13.run (q18.run i))⟩) (fun i x => False) q60 q58 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → Prop) q16 _ e _ (fun i => q14
                                                           (q18.run i)) q61 (@Rep.reidx _ q16 _ e q14 q15 q18) :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q56) _ q62 :); have q64 := (Transfer.Prog.models_push _
                                                           (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q59 (@Transfer.tr_std q18.stage Type ℕ) :); have q65 := (@Transfer.Prog.models_push q18.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
                                                           (fun ρ => ρ.1.2 → ρ.2) (Arr A (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A)
                                                           (fixed ℕ)) (count e emptyP) (fun i => ⟨⟨PUnit.unit, q2 (q13.run (q18.run i))⟩, ℕ⟩) (fun i a => Nat.card { i_1 // False ∧ q14 (q18.run i) i_1 a }) q64 q63 :);
                                                           have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q17 _ q19 q65 q20 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed ℕ)
                                                           (count e emptyP) q17) _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q21 _ (fun i => Nat.card { i_1 // False ∧ q14 (q18.run i) i_1 (q19 i) })
                                                           (@Transfer.Prog.models_empty q18.stage) q67 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q21) _ q68 :); (Transfer.tr_eq _ _
                                                           (hnatCast q21) _ _ _ q69 (@Transfer.tr_std q18.stage ℝ 0) :) :); have q72 := (@Transfer.tr_all q13.stage A (fun i => q2 (q13.run i)) (fun (a : NSA.Obj.El A) => @Eq (NSA.Obj.El
                                                           (fixed ℝ)) (hnatCast (ieval (count e emptyP) a)) 0) (fun (i : ShelfModel.Sample) => fun (a : q2 (q13.run i)) => @Eq ℝ (Nat.cast (Nat.card { i_1 // False ∧ q14 i i_1 a })) 0)
                                                           (Rep.reidx q3 q13) q71 :); have q75 := (fun (q73 : ShelfModel.Sample) => @q0 (q2 (q13.run q73)) (q5 (q13.run q73)) (q14 q73) :); (Transfer.doneBase q13.stage _
                                                           (Transfer.finish _ _ q72 q75) :) :); (Transfer.discharge _ _ q16 _ _ q12 q77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q78 :) :);
                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q80 :)
                                                         exact Transfer.doneClose _ _ q82); rename_i qc0; clear A I s qc0 overlap e p bound this X w; intro A I e); simp)
  have k := ipred_ge_sum (hμ := by (set_option backward.isDefEq.respectTransparency false in
                                    rename_i qi1
                                    let q12 := GermKit.U.standard Type
                                    let q13 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 → ρ.2
                                    let q26 := Arr I (IPred A)
                                    let q27 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.2 → Prop
                                    let q29 := fun (ρ : Sigma q27) => ρ.1.2 → ρ.1.1.2 → Prop
                                    let q32 := fun (ρ : Sigma q29) (a : ρ.1.1.1.2) => Nat.card { i : ρ.1.1.2 // ρ.1.2 i ∧ ρ.2 i a }
                                    have q43 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                                    exact fun (q1 : Probe) => have q137 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El (IPred I)) (q5 : Plot q4) => have q6 := (@legal_auto _ _ _
                                      (@Obj.instAllLegal G kx C) V q2 :); have q7 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hcard I) q2 :); have q42 := (fun (q8 : NSA.Obj.El q2.obj) => have q41 := (fun (q9 : ShelfModel.Stage) =>
                                      have q39 := (fun (q10 : ShelfModel.Sample → Type) (q11 : NSA.Rep q9 I q10) => have q14 := (Transfer.Prog.rep_readType _ q13 _ _ (@Transfer.Prog.models_push q9 _ _ q12 _ _ _ _
                                      (@Transfer.Prog.models_push q9 (PUnit.{1}) _ q12 _ I _ q10 (@Transfer.Prog.models_empty q9) q11) (@Transfer.tr_std q9 Type Prop)) :); have q38 := (fun (q15 : Reidx q9)
                                      (q16 : (i : ShelfModel.Sample) → q10 (q15.run i) → Prop) (q17 : NSA.Rep q15.stage (q4 q8) q16) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ I _ (fun i => q10 (q15.run i))
                                      (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q11 q15) :); have q36 := (fun (q18 : ShelfModel.Sample → Type) (q19 : NSA.Rep q15.stage A q18) => have q21 := (Transfer.Prog.rep_readType _ q13 _ _
                                      (@Transfer.Prog.models_push _ _ _ q12 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q12 _ A _ q18 (@Transfer.Prog.models_empty q15.stage) q19) (@Transfer.tr_std _ Type Prop)) :);
                                      have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ (IPred A) _ (fun i => q18 i → Prop) q20 q21 :); have q34 := (fun (q23 : Reidx q15.stage) (q24 : (i : ShelfModel.Sample) → (fun i => q10
                                      (q15.run i)) (q23.run i) → q18 (q23.run i) → Prop) (q25 : NSA.Rep q23.stage e q24) => have q28 := (Transfer.Prog.models_push _ q27 (IPred I) _ (q4 q8) _ (fun i => q16 (q23.run i))
                                      (@Transfer.Prog.models_push _ _ _ q12 _ I _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q12 _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q12 _ A q18 q19 q23)) (@Rep.reidx _ q12 _ I _
                                      (Rep.reidx q11 q15) q23)) (Rep.reidx q17 q23) :); have q30 := (Transfer.Prog.models_push _ q29 q26 _ e _ q24 q28 q25 :); have q31 := (Transfer.Prog.rep_readType _ q13 _ _
                                      (@Transfer.Prog.models_push _ _ _ q12 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q12 _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q12 _ A q18 q19 q23)) (@Transfer.tr_std _ Type ℕ)) :);
                                      have q33 := (@Transfer.Prog.fits q23.stage (Sigma q29) (fun ρ => ρ.1.1.1.2 → ℕ) q32 (Transfer.Prog.push (Sigma q27) q29 q26 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) q27 (IPred I)
                                      (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty A) I) (q4 q8)) e) (Arr A (fixed ℕ)) (fun i =>
                                      ⟨⟨⟨⟨PUnit.unit, (fun i => q18 (q23.run i)) i⟩, (fun i => (fun i => q10 (q15.run i)) (q23.run i)) i⟩, (fun i => q16 (q23.run i)) i⟩, q24 i⟩) q30 q31 :); (Transfer.doneBase q23.stage _ q33 :) :);
                                      (Transfer.discharge _ _ q26 _ _ (Transfer.Prog.rep_readType _ q13 _ _ q22) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage (Type 1) Type) q36 :) :); (Transfer.discharge _ _
                                      (IPred I) _ _ q14 q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 (Type 1) Type) q39 :) :); (Transfer.doneClose _ _ q41 :) :); have q44 := (@legal_auto _ _ _ q43 (Transfer.Prog.push
                                      ((_ : PUnit.{1}) × Type) (fun ρ => Type) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty A) I) q2 :); have q45 := (Transfer.Prog.plot_push _ q29
                                      (Transfer.Prog.plot_push _ q27 q44 q5) (@legal_auto _ _ _ (NSA.instAllLegalEl q26) e q2) :); have q46 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ink G kx C V A s q2) q7) (fun i => count e (q4 i))
                                      (@Transfer.Prog.plot_read _ _ _ _ _ _ q42 q45) :); have q126 := (fun (q47 : NSA.Obj.El q2.obj) (q48 : NSA.Obj.El A) => have q70 := (@ieval._proof_1 A (fixed ℕ) (count e (q4 q47)) q48 :);
                                      have q97 := (fun (q71 : ShelfModel.Stage) => have q95 := (fun (q72 : ShelfModel.Sample → Type) (q73 : NSA.Rep q71 I q72) => have q74 := (Transfer.Prog.rep_readType _ q13 _ _
                                      (@Transfer.Prog.models_push q71 _ _ q12 _ _ _ _ (@Transfer.Prog.models_push q71 (PUnit.{1}) _ q12 _ I _ q72 (@Transfer.Prog.models_empty q71) q73) (@Transfer.tr_std q71 Type Prop)) :); have q94 := (fun
                                      (q75 : Reidx q71) (q76 : (i : ShelfModel.Sample) → q72 (q75.run i) → Prop) (q77 : NSA.Rep q75.stage (q4 q47) q76) => have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ I _ (fun i => q72
                                      (q75.run i)) (@Transfer.Prog.models_empty q75.stage) (Rep.reidx q73 q75) :); have q92 := (fun (q78 : ShelfModel.Sample → Type) (q79 : NSA.Rep q75.stage A q78) =>
                                      have q81 := (Transfer.Prog.rep_readType _ q13 _ _ (@Transfer.Prog.models_push _ _ _ q12 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q12 _ A _ q78 (@Transfer.Prog.models_empty q75.stage) q79)
                                      (@Transfer.tr_std _ Type Prop)) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ (IPred A) _ (fun i => q78 i → Prop) q80 q81 :); have q90 := (fun (q83 : Reidx q75.stage)
                                      (q84 : (i : ShelfModel.Sample) → (fun i => q72 (q75.run i)) (q83.run i) → q78 (q83.run i) → Prop) (q85 : NSA.Rep q83.stage e q84) => have q86 := (Transfer.Prog.models_push _ q27 (IPred I) _ (q4 q47) _
                                      (fun i => q76 (q83.run i)) (@Transfer.Prog.models_push _ _ _ q12 _ I _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q12 _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q12 _ A q78 q79 q83))
                                      (@Rep.reidx _ q12 _ I _ (Rep.reidx q73 q75) q83)) (Rep.reidx q77 q83) :); have q87 := (Transfer.Prog.models_push _ q29 q26 _ e _ q84 q86 q85 :); have q88 := (Transfer.Prog.rep_readType _ q13 _ _
                                      (@Transfer.Prog.models_push _ _ _ q12 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q12 _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q12 _ A q78 q79 q83)) (@Transfer.tr_std _ Type ℕ)) :);
                                      have q89 := (@Transfer.Prog.fits q83.stage (Sigma q29) (fun ρ => ρ.1.1.1.2 → ℕ) q32 (Transfer.Prog.push (Sigma q27) q29 q26 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) q27 (IPred I)
                                      (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty A) I) (q4 q47)) e) (Arr A (fixed ℕ)) (fun i =>
                                      ⟨⟨⟨⟨PUnit.unit, (fun i => q78 (q83.run i)) i⟩, (fun i => (fun i => q72 (q75.run i)) (q83.run i)) i⟩, (fun i => q76 (q83.run i)) i⟩, q84 i⟩) q87 q88 :); (Transfer.doneBase q83.stage _ q89 :) :);
                                      (Transfer.discharge _ _ q26 _ _ (Transfer.Prog.rep_readType _ q13 _ _ q82) q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q75.stage (Type 1) Type) q92 :) :); (Transfer.discharge _ _
                                      (IPred I) _ _ q74 q94 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q71 (Type 1) Type) q95 :) :); have q125 := (fun (q49 : ShelfModel.Stage) => have q123 := (fun
                                      (q50 : ShelfModel.Sample → Type) (q51 : NSA.Rep q49 I q50) => have q52 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q49 _ _ _ _ (@Transfer.Prog.models_push q49
                                      (PUnit.{1}) _ q12 _ I _ q50 (@Transfer.Prog.models_empty q49) q51)) :); have q122 := (fun (q53 : Reidx q49) (q54 : ∀ (i : ShelfModel.Sample), Finite (q50 (q53.run i))) =>
                                      have q57 := (Transfer.Prog.rep_readType _ q13 _ _ (@Transfer.Prog.models_push _ _ _ q12 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q12 _ I _ _ (@Transfer.Prog.models_empty _)
                                      (@Rep.reidx q49 q12 _ I q50 q51 q53)) (@Transfer.tr_std _ Type Prop)) :); have q120 := (fun (q55 : ShelfModel.Sample → Type) (q56 : NSA.Rep q53.stage A q55) => have q119 := (fun (q58 : Reidx q53.stage)
                                      (q59 : (i : ShelfModel.Sample) → q50 (q53.run (q58.run i)) → Prop) (q60 : NSA.Rep q58.stage (q4 q47) q59) => have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ I _ (fun i => q50 (q53.run
                                      (q58.run i))) (@Transfer.Prog.models_empty q58.stage) (Rep.reidx (Rep.reidx q51 q53) q58) :); have q62 := (Transfer.Prog.rep_readType _ q13 _ _ (@Transfer.Prog.models_push _ _ _ q12 _ _ _ _
                                      (@Transfer.Prog.models_push _ (PUnit.{1}) _ q12 _ A _ _ (@Transfer.Prog.models_empty q58.stage) (@Rep.reidx _ q12 _ A q55 q56 q58)) (@Transfer.tr_std _ Type Prop)) :);
                                      have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ (IPred A) _ (fun i => q55 (q58.run i) → Prop) q61 q62 :); have q117 := (fun (q64 : Reidx q58.stage) (q65 : (i : ShelfModel.Sample) → q50
                                      (q53.run (q58.run (q64.run i))) → q55 (q58.run (q64.run i)) → Prop) (q66 : NSA.Rep q64.stage e q65) => have q115 := (fun (q67 : Reidx q64.stage) (q68 : (i : ShelfModel.Sample) → q55 (q58.run (q64.run
                                      (q67.run i)))) (q69 : NSA.Rep q67.stage q48 q68) => have q98 := (Transfer.Prog.models_push _ q27 (IPred I) _ (q4 q47) _ (fun i => q59 (q64.run (q67.run i))) (@Transfer.Prog.models_push _ _ _ q12 _ I _ _
                                      (@Transfer.Prog.models_push _ (PUnit.{1}) _ q12 _ A _ _ (@Transfer.Prog.models_empty q67.stage) (@Rep.reidx _ q12 _ A _ (Rep.reidx (Rep.reidx q56 q58) q64) q67)) (@Rep.reidx _ q12 _ I _
                                      (@Rep.reidx _ q12 _ I _ (Rep.reidx (Rep.reidx q51 q53) q58) q64) q67)) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q59 q60 q64) q67) :); have q99 := (Transfer.Prog.models_push _ q29 q26 _ e _ (fun i =>
                                      q65 (q67.run i)) q98 (@Rep.reidx _ q26 _ e q65 q66 q67) :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q97) _ q99 :); have q101 := (Rep.reidx (Rep.reidx
                                      (Rep.reidx q56 q58) q64) q67 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ A _ (fun i => q55 (q58.run (q64.run (q67.run i)))) (@Transfer.Prog.models_empty q67.stage) q101 :);
                                      have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ (fixed ℕ) _ (fun i => ℕ) q102 (@Transfer.tr_std q67.stage Type ℕ) :); have q104 := (@Transfer.Prog.models_push q67.stage
                                      ((_ : (_ : PUnit.{1}) × Type) × Type) q13 (Arr A (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty A)
                                      (fixed ℕ)) (count e (q4 q47)) (fun i => ⟨⟨PUnit.unit, q55 (q58.run (q64.run (q67.run i)))⟩, ℕ⟩) (fun i a => Nat.card { i_1 // q59 (q64.run (q67.run i)) i_1 ∧ q65 (q67.run i) i_1 a }) q103 q100 :);
                                      have q105 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q48 _ q68 q104 q69 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval (count e (q4 q47)) q48) _ (fun i =>
                                      Nat.card { i_1 // q59 (q64.run (q67.run i)) i_1 ∧ q65 (q67.run i) i_1 (q68 i) }) (@Transfer.Prog.models_empty q67.stage) (Transfer.Prog.rep_read _ _ _ _ _ q70 _ q105) :);
                                      have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q12 _ I _ _ (@Transfer.Prog.models_empty q67.stage) (@Rep.reidx _ q12 _ I _
                                      (@Rep.reidx _ q12 _ I _ (Rep.reidx (Rep.reidx q51 q53) q58) q64) q67)) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard I) _ (fun i => Nat.card (q50 (q53.run (q58.run
                                      (q64.run (q67.run i)))))) q106 q107 :); have q109 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q108 :); have q113 := (fun (q110 : ShelfModel.Sample) => have q111 := (@Subtype.val_injective
                                      (q50 (q53.run (q58.run (q64.run (q67.run q110))))) (fun i => q59 (q64.run (q67.run q110)) i ∧ q65 (q67.run q110) i (q68 q110)) :); (@Nat.card_le_card_of_injective _ _ (q54 (q58.run (q64.run
                                      (q67.run q110)))) _ q111 :) :); (Transfer.doneBase q67.stage _ (Transfer.finish _ _ q109 q113) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q56 q58) q64) q115 :) :);
                                      (Transfer.discharge _ _ q26 _ _ (Transfer.Prog.rep_readType _ q13 _ _ q63) q117 :) :); (Transfer.discharge _ _ (IPred I) _ _ q57 q119 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                      (@Transfer.tr_std q53.stage (Type 1) Type) q120 :) :); (Transfer.dischargeProof _ _ _ this _ q52 q122 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q49 (Type 1) Type) q123 :) :);
                                      (Transfer.doneClose _ _ q125 :) :); have q127 := (@Plot.app _ _ _ _ _ _ _ _ q46 q126 (@plot_proof q2 _ q126) :); have q128 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) 1 q2 :); have q130 := (fun
                                      (q129 : NSA.Obj.El q2.obj) => @Scale.small_mod _ _ qi1 :); have q131 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q127 q128) q130 (@plot_proof q2 _ q130) :); have q133 := (fun (q132 : NSA.Obj.El q2.obj) =>
                                      Scale.mod_one G :); have q134 := (@Plot.app _ _ _ _ _ _ _ _ q131 q133 (plot_proof q133) :); have q135 := (Plot.app (Plot.app (@legal_pair G kx C q2) q6) q134 :); have q136 := (@legal_auto _ _ _
                                      (@Flag.instAllLegal G kx C V) F q2 :); (Plot.app q135 q136 :) :); (@plot_fun q1 (fun i => NSA.Obj.El (IPred I)) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i =>
                                                                                                           instLawElInternalSpaceDyn (IPred I)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i t => pair
                                                                                                           (X t) F) q137 :))) (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (legal_mass s J) (legal_auto F J)) (Plot.app (legal_ieval_const e J) ‹Plot x›)) (fun t => (X t).pair F) (fun i => s.mass F (e i))
    (fun t i l => by
      rw [mass, ←Sub.pair_flag]
      apply (pair_superadd ..).trans
      apply le_of_eq; congr 1
      refine ((w _).add (s.paint_flag _)).eq (w _) ?_
      intro a
      split_ifs with ha
      · (suffices q0 : ∀ {x26 : Type}, ∀ {x27 : Type}, ∀ (x28 : x27 → x26 → Prop), ∀ (x29 : x27), ∀ (x30 : x26), (x28 x29 x30) → ∀ (x32 : x27 → Prop), (¬x32 x29) → (Finite x27) → @Eq ℝ (Nat.cast ((fun a =>
           Nat.card { i // x32 i ∧ x28 i a }) x30) + 1) (Nat.cast ((fun a => Nat.card { i // (fun j => j = x29 ∨ x32 j) i ∧ x28 i a }) x30)) from (by
            set_option backward.isDefEq.respectTransparency false in
            let q4 := GermKit.U.standard Type
            let q16 := Arr I (IPred A)
            let q58 := ieval (count e t) a
            have q59 := @instAddHy._proof_1 ℝ Real.instAdd (hnatCast q58) 1
            have q96 := fun (q63 : ShelfModel.Stage) => have q94 := (fun (q64 : ShelfModel.Sample → Type) (q65 : NSA.Rep q63 I q64) => have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q64
              (@Transfer.Prog.models_empty q63) q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q66 (@Transfer.tr_std q63 Type Prop) :); have q68 := (Transfer.Prog.rep_readType _
              (fun ρ => ρ.1.2 → ρ.2) _ _ q67 :); have q93 := (fun (q69 : Reidx q63) (q70 : (i : ShelfModel.Sample) → q64 (q69.run i) → Prop) (q71 : NSA.Rep q69.stage t q70) => have q74 := (Transfer.Prog.models_push _ (fun ρ =>
              Type) q4 _ I _ (fun i => q64 (q69.run i)) (@Transfer.Prog.models_empty q69.stage) (Rep.reidx q65 q69) :); have q91 := (fun (q72 : ShelfModel.Sample → Type) (q73 : NSA.Rep q69.stage A q72) =>
              have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q72 (@Transfer.Prog.models_empty q69.stage) q73 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q75
              (@Transfer.tr_std q69.stage Type Prop) :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (IPred A) _ (fun i =>
              q72 i → Prop) q74 q77 :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q78 :); have q90 := (fun (q80 : Reidx q69.stage) (q81 : (i : ShelfModel.Sample) → q64 (q69.run (q80.run i)) → q72
              (q80.run i) → Prop) (q82 : NSA.Rep q80.stage e q81) => have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q72 (q80.run i)) (@Transfer.Prog.models_empty q80.stage) (Rep.reidx q73 q80) :);
              have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q64 (q69.run (q80.run i))) q83 (Rep.reidx (Rep.reidx q65 q69) q80) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ t _
              (fun i => q70 (q80.run i)) q84 (Rep.reidx q71 q80) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → Prop) q16 _ e _ q81 q85 q82 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
              (fixed ℕ) _ (fun i => ℕ) q83 (@Transfer.tr_std q80.stage Type ℕ) :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q87 :); have q89 := (@Transfer.Prog.fits q80.stage
              ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → ρ.1.1.2 → Prop)) (fun ρ => ρ.1.1.1.2 → ℕ) (fun ρ a => Nat.card { i // ρ.1.2 i ∧ ρ.2 i a }) (Transfer.Prog.push
              ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → ρ.1.1.2 → Prop) q16 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push
              ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) I) t) e) (Arr A (fixed ℕ)) (fun i => ⟨⟨⟨⟨PUnit.unit, q72 (q80.run i)⟩, q64 (q69.run (q80.run i))⟩, q70
              (q80.run i)⟩, q81 i⟩) q86 q88 :); (Transfer.doneBase q80.stage _ q89 :) :); (Transfer.discharge _ _ q16 _ _ q79 q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q69.stage (Type 1) Type) q91 :) :);
              (Transfer.discharge _ _ (IPred I) _ _ q68 q93 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q63 (Type 1) Type) q94 :)
            let q110 := plus i t
            let q111 := ieval (count e q110) a
            have q145 := fun (q112 : ShelfModel.Stage) => have q143 := (fun (q113 : ShelfModel.Sample → Type) (q114 : NSA.Rep q112 I q113) => have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q113
              (@Transfer.Prog.models_empty q112) q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q115 (@Transfer.tr_std q112 Type Prop) :); have q117 := (Transfer.Prog.rep_readType _
              (fun ρ => ρ.1.2 → ρ.2) _ _ q116 :); have q142 := (fun (q118 : Reidx q112) (q119 : (i : ShelfModel.Sample) → q113 (q118.run i) → Prop) (q120 : NSA.Rep q118.stage q110 q119) => have q123 := (Transfer.Prog.models_push _ (fun ρ =>
              Type) q4 _ I _ (fun i => q113 (q118.run i)) (@Transfer.Prog.models_empty q118.stage) (Rep.reidx q114 q118) :); have q140 := (fun (q121 : ShelfModel.Sample → Type) (q122 : NSA.Rep q118.stage A q121) =>
              have q124 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q121 (@Transfer.Prog.models_empty q118.stage) q122 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q124
              (@Transfer.tr_std q118.stage Type Prop) :); have q126 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q125 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (IPred A) _ (fun i =>
              q121 i → Prop) q123 q126 :); have q128 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q127 :); have q139 := (fun (q129 : Reidx q118.stage) (q130 : (i : ShelfModel.Sample) → q113 (q118.run (q129.run i)) → q121
              (q129.run i) → Prop) (q131 : NSA.Rep q129.stage e q130) => have q132 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q121 (q129.run i)) (@Transfer.Prog.models_empty q129.stage) (Rep.reidx q122 q129) :);
              have q133 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q113 (q118.run (q129.run i))) q132 (Rep.reidx (Rep.reidx q114 q118) q129) :); have q134 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop)
              (IPred I) _ q110 _ (fun i => q119 (q129.run i)) q133 (Rep.reidx q120 q129) :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → Prop) q16 _ e _ q130 q134 q131 :); have q136 := (Transfer.Prog.models_push _
              (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q132 (@Transfer.tr_std q129.stage Type ℕ) :); have q137 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q136 :); have q138 := (@Transfer.Prog.fits q129.stage
              ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → ρ.1.1.2 → Prop)) (fun ρ => ρ.1.1.1.2 → ℕ) (fun ρ a => Nat.card { i // ρ.1.2 i ∧ ρ.2 i a }) (Transfer.Prog.push
              ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → ρ.1.1.2 → Prop) q16 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push
              ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) I) q110) e) (Arr A (fixed ℕ)) (fun i => ⟨⟨⟨⟨PUnit.unit, q121 (q129.run i)⟩, q113 (q118.run
              (q129.run i))⟩, q119 (q129.run i)⟩, q130 i⟩) q135 q137 :); (Transfer.doneBase q129.stage _ q138 :) :); (Transfer.discharge _ _ q16 _ _ q128 q139 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q118.stage
              (Type 1) Type) q140 :) :); (Transfer.discharge _ _ (IPred I) _ _ q117 q142 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q112 (Type 1) Type) q143 :)
            have q179 := fun (q1 : ShelfModel.Stage) => have q177 := (fun (q2 : ShelfModel.Sample → Type) (q3 : NSA.Rep q1 A q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :);
              have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q8 (@Transfer.tr_std q1 Type Prop) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q175 := (fun
              (q5 : ShelfModel.Sample → Type) (q6 : NSA.Rep q1 I q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q11 := (Transfer.Prog.models_push _ (fun ρ =>
              Type) q4 _ (IPred A) _ (fun i => q2 i → Prop) q7 q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q174 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → q5 (q13.run i) → q2
              (q13.run i) → Prop) (q15 : NSA.Rep q13.stage e q14) => have q172 := (fun (q17 : Reidx q13.stage) (q18 : (i : ShelfModel.Sample) → q5 (q13.run (q17.run i))) (q19 : NSA.Rep q17.stage i q18) => have q170 := (fun
              (q20 : Reidx q17.stage) (q21 : (i : ShelfModel.Sample) → q2 (q13.run (q17.run (q20.run i)))) (q22 : NSA.Rep q20.stage a q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q13.run (q17.run
              (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q13) q17) q20) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q13.run (q17.run (q20.run i))))
              (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q17) q20) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q24
              (@Transfer.tr_std q20.stage Type Prop) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (IPred A) _ (fun i => q2 (q13.run (q17.run
              (q20.run i))) → Prop) q23 q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q16 _ e _ (fun i => q14 (q17.run (q20.run i))) q27 (@Rep.reidx _ q16 _ e _ (@Rep.reidx _ q16 _ e q14 q15 q17) q20) :);
              have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ (fun i => q18 (q20.run i)) q28 (Rep.reidx q19 q20) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (IPred A) e i) _ q29 :);
              have q31 := (@Transfer.Prog.models_push q20.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
              (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) (fixed Prop)) (ieval e i) (fun i => ⟨⟨PUnit.unit, q2 (q13.run (q17.run (q20.run i)))⟩, Prop⟩) (fun i => q14 (q17.run (q20.run i)) (q18
              (q20.run i))) q25 q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ q21 q31 q22 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed Prop) (ieval e i) a) _ q32 :);
              have q34 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval (ieval e i) a) _ (fun i => q14 (q17.run (q20.run i)) (q18 (q20.run i)) (q21 i)) (@Transfer.Prog.models_empty q20.stage) q33 :);
              have q35 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q34 :); have q169 := (fun (q36 : Reidx q20.stage) (q37 : ∀ (i : ShelfModel.Sample), q14 (q17.run (q20.run (q36.run i))) (q18 (q20.run (q36.run i))) (q21
              (q36.run i))) => have q38 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q13) q17) q20) q36 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q13.run (q17.run (q20.run (q36.run i)))))
              (@Transfer.Prog.models_empty q36.stage) q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q39 (@Transfer.tr_std q36.stage Type Prop) :);
              have q41 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q40 :); have q168 := (fun (q42 : Reidx q36.stage) (q43 : (i : ShelfModel.Sample) → q5 (q13.run (q17.run (q20.run (q36.run (q42.run i))))) → Prop)
              (q44 : NSA.Rep q42.stage t q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q13.run (q17.run (q20.run (q36.run (q42.run i)))))) (@Transfer.Prog.models_empty q42.stage)
              (@Rep.reidx _ q4 _ I _ q38 q42) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q45 (@Transfer.tr_std q42.stage Type Prop) :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
              ρ.1.2 → ρ.2) (Arr I (fixed Prop)) _ t _ q43 q46 q44 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ (fun i => q18 (q20.run (q36.run (q42.run i)))) q47 (@Rep.reidx _ I _ i _ (@Rep.reidx _ I _ i _
              (Rep.reidx q19 q20) q36) q42) :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed Prop) t i) _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval t i) _ (fun i =>
              q43 i (q18 (q20.run (q36.run (q42.run i))))) (@Transfer.Prog.models_empty q42.stage) q49 :); have q51 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q50 :); have q99 := (Rep.reidx (@Rep.reidx _ q16 _ e _
              (@Rep.reidx _ q16 _ e _ (@Rep.reidx _ q16 _ e q14 q15 q17) q20) q36) q42 :); have q166 := (fun (q52 : Reidx q42.stage) (q53 : ∀ (i : ShelfModel.Sample), ¬q43 (q52.run i) (q18 (q20.run (q36.run (q42.run (q52.run i)))))) =>
              have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q13.run (q17.run (q20.run (q36.run (q42.run (q52.run i))))))) (@Transfer.Prog.models_empty q52.stage) (@Rep.reidx _ q4 _ I _
              (@Rep.reidx _ q4 _ I _ q38 q42) q52) :); have q55 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q54 :); have q164 := (fun (q56 : Reidx q52.stage) (q57 : ∀ (i : ShelfModel.Sample), Finite (q5 (q13.run (q17.run
              (q20.run (q36.run (q42.run (q52.run (q56.run i))))))))) => have q60 := (Rep.reidx (@Rep.reidx _ q4 _ A _ (@Rep.reidx _ q4 _ A _ (@Rep.reidx _ q4 _ A _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q17) q20) q36) q42) q52) q56 :);
              have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q13.run (q17.run (q20.run (q36.run (q42.run (q52.run (q56.run i)))))))) (@Transfer.Prog.models_empty q56.stage) q60 :);
              have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q61 (@Transfer.tr_std q56.stage Type ℕ) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q13.run
              (q17.run (q20.run (q36.run (q42.run (q52.run (q56.run i)))))))) q61 (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ q38 q42) q52) q56) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop)
              (IPred I) _ t _ (fun i => q43 (q52.run (q56.run i))) q97 (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t q43 q44 q52) q56) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → Prop) q16 _ e _ (fun i => q14
              (q17.run (q20.run (q36.run (q42.run (q52.run (q56.run i))))))) q98 (Rep.reidx (Rep.reidx q99 q52) q56) :); have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q96) _ q100 :);
              have q102 := (@Transfer.Prog.models_push q56.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
              (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) (fixed ℕ)) (count e t) (fun i => ⟨⟨PUnit.unit, q2 (q13.run (q17.run (q20.run (q36.run (q42.run (q52.run (q56.run i)))))))⟩, ℕ⟩) (fun i a =>
              Nat.card { i_1 // q43 (q52.run (q56.run i)) i_1 ∧ q14 (q17.run (q20.run (q36.run (q42.run (q52.run (q56.run i)))))) i_1 a }) q62 q101 :); have q103 := (Rep.reidx (@Rep.reidx _ A _ a _ (@Rep.reidx _ A _ a _
              (@Rep.reidx _ A _ a q21 q22 q36) q42) q52) q56 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ (fun i => q21 (q36.run (q42.run (q52.run (q56.run i))))) q102 q103 :);
              have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed ℕ) (count e t) a) _ q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q58 _ (fun i =>
              Nat.card { i_1 // q43 (q52.run (q56.run i)) i_1 ∧ q14 (q17.run (q20.run (q36.run (q42.run (q52.run (q56.run i)))))) i_1 (q21 (q36.run (q42.run (q52.run (q56.run i))))) }) (@Transfer.Prog.models_empty q56.stage) q105 :);
              have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q58) _ q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q58) _ (fun i => Nat.cast
              (Nat.card { i_1 // q43 (q52.run (q56.run i)) i_1 ∧ q14 (q17.run (q20.run (q36.run (q42.run (q52.run (q56.run i)))))) i_1 (q21 (q36.run (q42.run (q52.run (q56.run i))))) })) (@Transfer.Prog.models_empty q56.stage) q107 :);
              have q109 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q108 (@Transfer.tr_std q56.stage ℝ 1) :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q13.run (q17.run
              (q20.run (q36.run (q42.run (q52.run (q56.run i)))))))) (@Transfer.Prog.models_empty q56.stage) (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ q38 q42) q52) q56) :); have q147 := (Rep.reidx
              (@Rep.reidx _ I _ i _ (@Rep.reidx _ I _ i _ (@Rep.reidx _ I _ i _ (Rep.reidx q19 q20) q36) q42) q52) q56 :); have q148 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ i _ (fun i => q18 (q20.run (q36.run (q42.run (q52.run
              (q56.run i)))))) q146 q147 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred I) _ t _ (fun i => q43 (q52.run (q56.run i))) q148 (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t q43 q44 q52) q56) :);
              have q150 := (Transfer.Prog.rep_read _ _ _ _ _ (@plus._proof_1 I i t) _ q149 :); have q151 := (@Transfer.Prog.models_push q56.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push
              ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) I) q110 (fun i => ⟨⟨PUnit.unit, q2 (q13.run (q17.run (q20.run (q36.run (q42.run (q52.run
              (q56.run i)))))))⟩, q5 (q13.run (q17.run (q20.run (q36.run (q42.run (q52.run (q56.run i)))))))⟩) (fun i j => j = q18 (q20.run (q36.run (q42.run (q52.run (q56.run i))))) ∨ q43 (q52.run (q56.run i)) j) q97 q150 :);
              have q152 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → Prop) q16 _ e _ (fun i => q14 (q17.run (q20.run (q36.run (q42.run (q52.run (q56.run i))))))) q151 (Rep.reidx (Rep.reidx q99 q52) q56) :);
              have q153 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q145) _ q152 :); have q154 := (@Transfer.Prog.models_push q56.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A (fixed ℕ))
              (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) (fixed ℕ)) (count e q110) (fun i => ⟨⟨PUnit.unit, q2 (q13.run (q17.run (q20.run (q36.run
              (q42.run (q52.run (q56.run i)))))))⟩, ℕ⟩) (fun i a => Nat.card { i_1 // (i_1 = q18 (q20.run (q36.run (q42.run (q52.run (q56.run i))))) ∨ q43 (q52.run (q56.run i)) i_1) ∧ q14 (q17.run (q20.run (q36.run (q42.run (q52.run
                                                                                 (q56.run i)))))) i_1 a }) q62 q153 :); have q155 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ (fun i => q21 (q36.run (q42.run (q52.run
              (q56.run i))))) q154 q103 :); have q156 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed ℕ) (count e q110) a) _ q155 :); have q157 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q111 _ (fun i =>
              Nat.card { i_1 // (i_1 = q18 (q20.run (q36.run (q42.run (q52.run (q56.run i))))) ∨ q43 (q52.run (q56.run i)) i_1) ∧ q14 (q17.run (q20.run (q36.run (q42.run (q52.run (q56.run i)))))) i_1 (q21 (q36.run (q42.run (q52.run
              (q56.run i))))) }) (@Transfer.Prog.models_empty q56.stage) q156 :); have q158 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q111) _ q157 :); have q159 := (Transfer.tr_eq _ _ _ (hnatCast q111) _ _
              (Transfer.Prog.rep_read _ _ _ _ _ q59 _ q109) q158 :); have q162 := (fun (q160 : ShelfModel.Sample) => q0 _ _ _ (q37 (q42.run (q52.run (q56.run q160)))) _ (q53 (q56.run q160)) (q57 q160) :); (Transfer.doneBase q56.stage _
              (Transfer.finish _ _ q159 q162) :) :); (Transfer.dischargeProof _ _ _ this _ (Transfer.tr_fact (IsHFinite I) _ q55) q164 :) :); (Transfer.dischargeProof _ _ _ l _ (Transfer.tr_not (i ∈ t) _ q51) q166 :) :);
              (Transfer.discharge _ _ (IPred I) _ _ q41 q168 :) :); (Transfer.dischargeProof _ _ _ ha _ q35 q169 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q13) q17) q170 :) :); (Transfer.discharge _ _ _ _ _
              (Rep.reidx q6 q13) q172 :) :); (Transfer.discharge _ _ q16 _ _ q12 q174 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q175 :) :);
              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q177 :)
            exact Transfer.doneClose _ _ q179); rename_i qc0; clear A I s qc0 overlap e p bound this X w r t i l a ha; intro A I e i a ha t l this)
        let := Fintype.ofFinite I
        simp only [Nat.card_eq_fintype_card,Fintype.card_subtype]
        have q : Finset.univ.filter (fun j => (j=i ∨ t j) ∧ e j a) =
            insert i (Finset.univ.filter (fun j => t j ∧ e j a)) := by
          ext; simp; grind
        rw [q]; simp [l]

      · (suffices q0 : ∀ {x26 : Type}, ∀ {x27 : Type}, ∀ (x28 : x27 → x26 → Prop), ∀ (x29 : x27), ∀ (x30 : x26), (¬x28 x29 x30) → ∀ (x32 : x27 → Prop), @Eq ℝ (Nat.cast ((fun a => Nat.card { i // x32 i ∧ x28 i a }) x30) + 0) (Nat.cast
           ((fun a => Nat.card { i // (fun j => j = x29 ∨ x32 j) i ∧ x28 i a }) x30)) from (by
            set_option backward.isDefEq.respectTransparency false in
            let q4 := GermKit.U.standard Type
            let q16 := Arr I (IPred A)
            let q45 := ieval (count e t) a
            have q46 := @instAddHy._proof_1 ℝ Real.instAdd (hnatCast q45) 0
            have q82 := fun (q49 : ShelfModel.Stage) => have q80 := (fun (q50 : ShelfModel.Sample → Type) (q51 : NSA.Rep q49 I q50) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q50
              (@Transfer.Prog.models_empty q49) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q52 (@Transfer.tr_std q49 Type Prop) :); have q54 := (Transfer.Prog.rep_readType _
              (fun ρ => ρ.1.2 → ρ.2) _ _ q53 :); have q79 := (fun (q55 : Reidx q49) (q56 : (i : ShelfModel.Sample) → q50 (q55.run i) → Prop) (q57 : NSA.Rep q55.stage t q56) => have q60 := (Transfer.Prog.models_push _ (fun ρ =>
              Type) q4 _ I _ (fun i => q50 (q55.run i)) (@Transfer.Prog.models_empty q55.stage) (Rep.reidx q51 q55) :); have q77 := (fun (q58 : ShelfModel.Sample → Type) (q59 : NSA.Rep q55.stage A q58) =>
              have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q58 (@Transfer.Prog.models_empty q55.stage) q59 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q61
              (@Transfer.tr_std q55.stage Type Prop) :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (IPred A) _ (fun i =>
              q58 i → Prop) q60 q63 :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q64 :); have q76 := (fun (q66 : Reidx q55.stage) (q67 : (i : ShelfModel.Sample) → q50 (q55.run (q66.run i)) → q58
              (q66.run i) → Prop) (q68 : NSA.Rep q66.stage e q67) => have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q58 (q66.run i)) (@Transfer.Prog.models_empty q66.stage) (Rep.reidx q59 q66) :);
              have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q50 (q55.run (q66.run i))) q69 (Rep.reidx (Rep.reidx q51 q55) q66) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ t _
              (fun i => q56 (q66.run i)) q70 (Rep.reidx q57 q66) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → Prop) q16 _ e _ q67 q71 q68 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
              (fixed ℕ) _ (fun i => ℕ) q69 (@Transfer.tr_std q66.stage Type ℕ) :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q73 :); have q75 := (@Transfer.Prog.fits q66.stage
              ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → ρ.1.1.2 → Prop)) (fun ρ => ρ.1.1.1.2 → ℕ) (fun ρ a => Nat.card { i // ρ.1.2 i ∧ ρ.2 i a }) (Transfer.Prog.push
              ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → ρ.1.1.2 → Prop) q16 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push
              ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) I) t) e) (Arr A (fixed ℕ)) (fun i => ⟨⟨⟨⟨PUnit.unit, q58 (q66.run i)⟩, q50 (q55.run (q66.run i))⟩, q56
              (q66.run i)⟩, q67 i⟩) q72 q74 :); (Transfer.doneBase q66.stage _ q75 :) :); (Transfer.discharge _ _ q16 _ _ q65 q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55.stage (Type 1) Type) q77 :) :);
              (Transfer.discharge _ _ (IPred I) _ _ q54 q79 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q49 (Type 1) Type) q80 :)
            let q95 := plus i t
            let q96 := ieval (count e q95) a
            have q130 := fun (q97 : ShelfModel.Stage) => have q128 := (fun (q98 : ShelfModel.Sample → Type) (q99 : NSA.Rep q97 I q98) => have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q98
              (@Transfer.Prog.models_empty q97) q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q100 (@Transfer.tr_std q97 Type Prop) :); have q102 := (Transfer.Prog.rep_readType _
              (fun ρ => ρ.1.2 → ρ.2) _ _ q101 :); have q127 := (fun (q103 : Reidx q97) (q104 : (i : ShelfModel.Sample) → q98 (q103.run i) → Prop) (q105 : NSA.Rep q103.stage q95 q104) => have q108 := (Transfer.Prog.models_push _ (fun ρ =>
              Type) q4 _ I _ (fun i => q98 (q103.run i)) (@Transfer.Prog.models_empty q103.stage) (Rep.reidx q99 q103) :); have q125 := (fun (q106 : ShelfModel.Sample → Type) (q107 : NSA.Rep q103.stage A q106) =>
              have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q106 (@Transfer.Prog.models_empty q103.stage) q107 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q109
              (@Transfer.tr_std q103.stage Type Prop) :); have q111 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (IPred A) _ (fun i =>
              q106 i → Prop) q108 q111 :); have q113 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q112 :); have q124 := (fun (q114 : Reidx q103.stage) (q115 : (i : ShelfModel.Sample) → q98 (q103.run (q114.run i)) → q106
              (q114.run i) → Prop) (q116 : NSA.Rep q114.stage e q115) => have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q106 (q114.run i)) (@Transfer.Prog.models_empty q114.stage) (Rep.reidx q107 q114) :);
              have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q98 (q103.run (q114.run i))) q117 (Rep.reidx (Rep.reidx q99 q103) q114) :); have q119 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop)
              (IPred I) _ q95 _ (fun i => q104 (q114.run i)) q118 (Rep.reidx q105 q114) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → Prop) q16 _ e _ q115 q119 q116 :); have q121 := (Transfer.Prog.models_push _
              (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q117 (@Transfer.tr_std q114.stage Type ℕ) :); have q122 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q121 :); have q123 := (@Transfer.Prog.fits q114.stage
              ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → ρ.1.1.2 → Prop)) (fun ρ => ρ.1.1.1.2 → ℕ) (fun ρ a => Nat.card { i // ρ.1.2 i ∧ ρ.2 i a }) (Transfer.Prog.push
              ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → ρ.1.1.2 → Prop) q16 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push
              ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) I) q95) e) (Arr A (fixed ℕ)) (fun i => ⟨⟨⟨⟨PUnit.unit, q106 (q114.run i)⟩, q98 (q103.run (q114.run i))⟩, q104
              (q114.run i)⟩, q115 i⟩) q120 q122 :); (Transfer.doneBase q114.stage _ q123 :) :); (Transfer.discharge _ _ q16 _ _ q113 q124 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q103.stage (Type 1) Type) q125 :) :);
              (Transfer.discharge _ _ (IPred I) _ _ q102 q127 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q97 (Type 1) Type) q128 :)
            have q160 := fun (q1 : ShelfModel.Stage) => have q158 := (fun (q2 : ShelfModel.Sample → Type) (q3 : NSA.Rep q1 A q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :);
              have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q8 (@Transfer.tr_std q1 Type Prop) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q156 := (fun
              (q5 : ShelfModel.Sample → Type) (q6 : NSA.Rep q1 I q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q11 := (Transfer.Prog.models_push _ (fun ρ =>
              Type) q4 _ (IPred A) _ (fun i => q2 i → Prop) q7 q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q155 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → q5 (q13.run i) → q2
              (q13.run i) → Prop) (q15 : NSA.Rep q13.stage e q14) => have q153 := (fun (q17 : Reidx q13.stage) (q18 : (i : ShelfModel.Sample) → q5 (q13.run (q17.run i))) (q19 : NSA.Rep q17.stage i q18) => have q151 := (fun
              (q20 : Reidx q17.stage) (q21 : (i : ShelfModel.Sample) → q2 (q13.run (q17.run (q20.run i)))) (q22 : NSA.Rep q20.stage a q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q13.run (q17.run
              (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q13) q17) q20) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q13.run (q17.run (q20.run i))))
              (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q17) q20) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q24
              (@Transfer.tr_std q20.stage Type Prop) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (IPred A) _ (fun i => q2 (q13.run (q17.run
              (q20.run i))) → Prop) q23 q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q16 _ e _ (fun i => q14 (q17.run (q20.run i))) q27 (@Rep.reidx _ q16 _ e _ (@Rep.reidx _ q16 _ e q14 q15 q17) q20) :);
              have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ (fun i => q18 (q20.run i)) q28 (Rep.reidx q19 q20) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (IPred A) e i) _ q29 :);
              have q31 := (@Transfer.Prog.models_push q20.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
              (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) (fixed Prop)) (ieval e i) (fun i => ⟨⟨PUnit.unit, q2 (q13.run (q17.run (q20.run i)))⟩, Prop⟩) (fun i => q14 (q17.run (q20.run i)) (q18
              (q20.run i))) q25 q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ q21 q31 q22 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed Prop) (ieval e i) a) _ q32 :);
              have q34 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval (ieval e i) a) _ (fun i => q14 (q17.run (q20.run i)) (q18 (q20.run i)) (q21 i)) (@Transfer.Prog.models_empty q20.stage) q33 :);
              have q35 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q34 :); have q149 := (fun (q36 : Reidx q20.stage) (q37 : ∀ (i : ShelfModel.Sample), ¬q14 (q17.run (q20.run (q36.run i))) (q18 (q20.run (q36.run i))) (q21
              (q36.run i))) => have q38 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q13) q17) q20) q36 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q13.run (q17.run (q20.run (q36.run i)))))
              (@Transfer.Prog.models_empty q36.stage) q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q39 (@Transfer.tr_std q36.stage Type Prop) :);
              have q41 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q40 :); have q148 := (fun (q42 : Reidx q36.stage) (q43 : (i : ShelfModel.Sample) → q5 (q13.run (q17.run (q20.run (q36.run (q42.run i))))) → Prop)
              (q44 : NSA.Rep q42.stage t q43) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q13.run (q17.run (q20.run (q36.run (q42.run i)))))) (@Transfer.Prog.models_empty q42.stage)
              (@Rep.reidx _ q4 _ A _ (@Rep.reidx _ q4 _ A _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q17) q20) q36) q42) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q47
              (@Transfer.tr_std q42.stage Type ℕ) :); have q83 := (Rep.reidx (@Rep.reidx _ q16 _ e _ (@Rep.reidx _ q16 _ e _ (@Rep.reidx _ q16 _ e q14 q15 q17) q20) q36) q42 :); have q84 := (Transfer.Prog.models_push _ (fun ρ =>
              Type) q4 _ I _ (fun i => q5 (q13.run (q17.run (q20.run (q36.run (q42.run i)))))) q47 (@Rep.reidx _ q4 _ I _ q38 q42) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ t _ q43 q84 q44 :);
              have q86 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → Prop) q16 _ e _ (fun i => q14 (q17.run (q20.run (q36.run (q42.run i))))) q85 q83 :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _
              (Transfer.doneClose _ _ q82) _ q86 :); have q88 := (@Transfer.Prog.models_push q42.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
              Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) (fixed ℕ)) (count e t) (fun i => ⟨⟨PUnit.unit, q2 (q13.run (q17.run (q20.run (q36.run (q42.run i)))))⟩, ℕ⟩) (fun i a =>
              Nat.card { i_1 // q43 i i_1 ∧ q14 (q17.run (q20.run (q36.run (q42.run i)))) i_1 a }) q48 q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ (fun i => q21 (q36.run (q42.run i))) q88
              (@Rep.reidx _ A _ a _ (@Rep.reidx _ A _ a q21 q22 q36) q42) :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed ℕ) (count e t) a) _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
              (fixed ℕ) _ q45 _ (fun i => Nat.card { i_1 // q43 i i_1 ∧ q14 (q17.run (q20.run (q36.run (q42.run i)))) i_1 (q21 (q36.run (q42.run i))) }) (@Transfer.Prog.models_empty q42.stage) q90 :);
              have q92 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q45) _ q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q45) _ (fun i => Nat.cast
              (Nat.card { i_1 // q43 i i_1 ∧ q14 (q17.run (q20.run (q36.run (q42.run i)))) i_1 (q21 (q36.run (q42.run i))) })) (@Transfer.Prog.models_empty q42.stage) q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
              (fixed ℝ) _ 0 _ (fun i => 0) q93 (@Transfer.tr_std q42.stage ℝ 0) :); have q131 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q13.run (q17.run (q20.run (q36.run (q42.run i))))))
              (@Transfer.Prog.models_empty q42.stage) (@Rep.reidx _ q4 _ I _ q38 q42) :); have q132 := (Rep.reidx (Rep.reidx (Rep.reidx q19 q20) q36) q42 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ i _ (fun i => q18
              (q20.run (q36.run (q42.run i)))) q131 q132 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred I) _ t _ q43 q133 q44 :); have q135 := (Transfer.Prog.rep_read _ _ _ _ _ (@plus._proof_1 I i t) _ q134 :);
              have q136 := (@Transfer.Prog.models_push q42.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
              Type) q4 Transfer.Prog.empty A) I) q95 (fun i => ⟨⟨PUnit.unit, q2 (q13.run (q17.run (q20.run (q36.run (q42.run i)))))⟩, q5 (q13.run (q17.run (q20.run (q36.run (q42.run i)))))⟩) (fun i j => j = q18 (q20.run (q36.run
              (q42.run i))) ∨ q43 i j) q84 q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → Prop) q16 _ e _ (fun i => q14 (q17.run (q20.run (q36.run (q42.run i))))) q136 q83 :);
              have q138 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q130) _ q137 :); have q139 := (@Transfer.Prog.models_push q42.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A (fixed ℕ))
              (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) (fixed ℕ)) (count e q95) (fun i => ⟨⟨PUnit.unit, q2 (q13.run (q17.run (q20.run (q36.run
              (q42.run i)))))⟩, ℕ⟩) (fun i a => Nat.card { i_1 // (i_1 = q18 (q20.run (q36.run (q42.run i))) ∨ q43 i i_1) ∧ q14 (q17.run (q20.run (q36.run (q42.run i)))) i_1 a }) q48 q138 :); have q140 := (Transfer.Prog.models_push _
              (fun ρ => ρ.1.1.2) A _ a _ (fun i => q21 (q36.run (q42.run i))) q139 (@Rep.reidx _ A _ a _ (@Rep.reidx _ A _ a q21 q22 q36) q42) :); have q141 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed ℕ)
              (count e q95) a) _ q140 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q96 _ (fun i =>
              Nat.card { i_1 // (i_1 = q18 (q20.run (q36.run (q42.run i))) ∨ q43 i i_1) ∧ q14 (q17.run (q20.run (q36.run (q42.run i)))) i_1 (q21 (q36.run (q42.run i))) }) (@Transfer.Prog.models_empty q42.stage) q141 :);
              have q143 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q96) _ q142 :); have q144 := (Transfer.tr_eq _ _ _ (hnatCast q96) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q46 _ q94) q143 :);
              have q146 := (fun (q145 : ShelfModel.Sample) => q0 _ _ _ (q37 (q42.run q145)) (q43 q145) :); (Transfer.doneBase q42.stage _ (Transfer.finish _ _ q144 q146) :) :); (Transfer.discharge _ _ (IPred I) _ _ q41 q148 :) :);
              (Transfer.dischargeProof _ _ _ ha _ (Transfer.tr_not (a ∈ ieval e i) _ q35) q149 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q13) q17) q151 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q6 q13) q153 :) :);
              (Transfer.discharge _ _ q16 _ _ q12 q155 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q156 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q158 :)
            exact Transfer.doneClose _ _ q160); rename_i qc0; clear A I s qc0 overlap e p bound this X w r t i l a ha; intro A I e i a ha t)
        simp only [add_zero]
        have q : (fun j => (j=i ∨ t j) ∧ e j a) = (fun j => t j ∧ e j a) := by
          funext; grind
        rw [q])
  rw [r,zero_pair,zero_add] at k
  apply k.trans
  rw [mass,←Sub.pair_flag,show G.res b = max (G.res b) 0 by (set_option backward.isDefEq.respectTransparency false in
                                                             let q2 := max (Scale.res G b) 0
                                                             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                             let q6 := Scale.R.val (Scale.res G b)
                                                             let q7 := @max (NSA.Obj.El (fixed ℝ)) _ q6 (@Scale.R.val G 0)
                                                             let q8 := Tropic.Op.sub q5 q7 q6
                                                             let q9 := b - q6
                                                             let q10 := Tropic.Step.one q5
                                                             let q11 := Tropic.Op.sub q5 q6 q7
                                                             let q12 := Tropic.Step.zero q5
                                                             let q13 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q10) (Tropic.fork q5 2 (fun h => q11) fun h => q6))
                                                                                                (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q8) fun h => q7) (Tropic.fork q5 6 (fun h => Tropic.Op.sub q5 q7 q12) (Tropic.fork q5 7 (fun h =>
                                                               q12) fun h => b))) }
                                                             have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 4 q8 15 rfl rfl) _ _ (Tropic.spot_intro q5 q13 3 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q13 5 q7 15 rfl rfl)
                                                               (Tropic.Op.subRow q5 q7 q6)
                                                             have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 0 q9 15 rfl rfl) _ _ (Tropic.spot_intro q5 q13 3 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q13 8 b 15 rfl rfl)
                                                               (Tropic.Op.subRow q5 b q6)
                                                             have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 6 _ 15 rfl rfl) q12 _ (@Tropic.spot_intro q5 q13 7 q12 15 rfl rfl) q7 _
                                                               (Tropic.spot_intro q5 q13 5 q7 15 rfl rfl) (@Tropic.Op.subRow q5 q7 q12)) _ q15
                                                             have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q16
                                                             have q18 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q12)
                                                             have q19 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q5 q13 7 q12 15 rfl rfl) q18
                                                             have q20 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q17) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q19
                                                             have q22 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzPlus q5 q13 _ q14 _ (@Tropic.Lin.radd q5 q13 q11 _ (Tropic.spot_intro q5 q13 2 q11 15 rfl rfl) q7 _
                                                               (Tropic.spot_intro q5 q13 5 q7 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q13 3 q6 15 rfl rfl) (@Tropic.Op.subRow q5 q6 q7)))
                                                             have q32 := Tropic.Lin.ofGood _ _ true q8 false _ _ (Tropic.spot_intro q5 q13 8 b 15 rfl rfl) z
                                                             let q45 := Tropic.Step.two q5
                                                             have q52 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q10 q9) (@Iff.refl _) (Tropic.Op.impApp _ _ (@Scale.res_approx G b) m)
                                                             have q56 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q5 q13 _ (Tropic.Lin.rzNeg _ _ _ q14) _ (@Tropic.Lin.radd q5 q13 _ _
                                                               (@Tropic.spot_intro q5 q13 6 _ 15 rfl rfl) q12 _ (Tropic.spot_intro q5 q13 7 q12 15 rfl rfl) q7 _ (Tropic.spot_intro q5 q13 5 q7 15 rfl rfl) (@Tropic.Op.subRow q5 q7 q12)))
                                                             have q57 := Tropic.Lin.plus _ _ _ _ _ q56 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q19
                                                             have q63 := Tropic.Lin.ofGood _ _ true q6 false _ _ (Tropic.spot_intro q5 q13 8 b 15 rfl rfl) z
                                                             have q67 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 3)))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))))
                                                               (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 3)) 1))) 15 rfl rfl
                                                             have q73 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzPlus q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 6 _ 15 rfl rfl) q12 _
                                                               (Tropic.spot_intro q5 q13 7 q12 15 rfl rfl) q7 _ (Tropic.spot_intro q5 q13 5 q7 15 rfl rfl) (@Tropic.Op.subRow q5 q7 q12)) _ (@Tropic.Lin.radd q5 q13 q11 _
                                                               (Tropic.spot_intro q5 q13 2 q11 15 rfl rfl) q7 _ (Tropic.spot_intro q5 q13 5 q7 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q13 3 q6 15 rfl rfl) (@Tropic.Op.subRow q5 q6 q7)))
                                                             have q74 := Tropic.Lin.ofGood _ _ false q11 true _ _ (Tropic.spot_intro q5 q13 7 q12 15 rfl rfl) rfl
                                                             have q75 := Tropic.Lin.plus _ _ _ _ _ q73 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q74
                                                             have q83 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))))) 15 rfl rfl
                                                             have q85 := fun (q1 : ¬Scale.res G b = q2) => have q27 := (fun (q25 : Tropic.Good q5 false false q11) => q1 (@Iff.mpr _ _ (@RTrop.eq G _ q2) (@Iff.mpr _ _
                                                               (@Tropic.Op.eqSub q5 q6 q7) q25)) :); have q29 := (fun (q21 : Tropic.Good q5 false false q8) => have q23 := (Tropic.Lin.ofGood _ _ false q11 true _ _
                                                               (Tropic.spot_intro q5 q13 4 q8 15 rfl rfl) q21 :); have q24 := (Tropic.Lin.plus _ _ _ _ _ q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q23 :);
                                                               (Tropic.Lin.finish q5 q13 false q11 false (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q5 q13 2 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 15 4)))) q24 0 (@Tropic.checked q5 q13 _ 15 rfl rfl) q27 :) :); have q30 := (Tropic.Step.of_zero _ (Tropic.Op.sub q5 q7 q12) true (Tropic.Op.maxComp q5 q6 q12 q29) :);
                                                               have q31 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q5 q13 6 _ 15 rfl rfl) q30 :); have q41 := (fun (q36 : Tropic.Good q5 true true q8) =>
                                                               have q37 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.maxX q5 q6 q12) q36 :); have q38 := (Tropic.Lin.ofGood _ _ false q11 true _ _
                                                               (Tropic.spot_intro q5 q13 4 q8 15 rfl rfl) q37 :); have q39 := (Tropic.Lin.plus _ _ _ _ _ q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q38 :);
                                                               (Tropic.Lin.finish q5 q13 false q11 false (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q5 q13 2 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 15 4)))) q39 0 (@Tropic.checked q5 q13 _ 15 rfl rfl) q27 :) :); have q43 := (fun (q3 : ¬Tropic.Promo q5 true q8 q9) => have q33 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                               (Tropic.spot_intro q5 q13 0 q9 15 rfl rfl) q3 :); have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 8)) q32 (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 15 0))) q33 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q31 _ q34 :); (Tropic.Lin.finish q5 q13 true q8 true
                                                               (Tropic.Pack.spot (Nat.pow 15 4)) (@Tropic.spot_intro q5 _ 4 q8 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 15 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 15 0)))))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q35) 0 (@Tropic.checked q5 q13 _ 15 rfl rfl) q41 :) :); have q44 := (Tropic.Step.promo_cmp _ _ _ _
                                                               (Classical.byContradiction q43) :); have q48 := (fun (q47 : q6 = Scale.R.val q2) => q1 (@Iff.mpr _ _ (@RTrop.eq G _ q2) q47) :); have q49 := (Tropic.Op.impApp _ _
                                                               (@Scale.R.gap G (Scale.res G b) q2) (Iff.mpr (@Iff.refl _) q48) :); have q51 := (fun (q46 : ¬Tropic.Cmp q5 (Scale.v G) q10 q11) => @Iff.mp _ (¬¬Grow (Scale.v G) 1
                                                               (q6 - Scale.R.val q2)) (@Iff.refl _) q49 (@Iff.mpr _ _ (@Iff.refl _) q46) :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q10 15 rfl rfl) _ _
                                                               (Tropic.spot_intro q5 q13 2 q11 15 rfl rfl) (Classical.byContradiction q51) (Tropic.Step.cmp_z _ _ _ _ q52) (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q61 := (fun
                                                               (q55 : ¬Tropic.Promo q5 false q8 q6) => have q58 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q13 3 q6 15 rfl rfl) q55 :); have q59 := (Tropic.Lin.plus _ _ _ _
                                                               (Tropic.Pack.spot (Nat.pow 15 3)) q58 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q31 :); (Tropic.Lin.finish q5 q13 true q8 true (Tropic.Pack.spot (Nat.pow 15 4))
                                                               (Tropic.spot_intro q5 q13 4 q8 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                               (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6))
                                                               (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Lin.plus _ _ _ _ _ q57 _ q59) 0 (@Tropic.checked q5 q13 _ 15 rfl rfl) q41 :) :);
                                                               have q62 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q61) :); have q69 := (fun (q54 : ¬Tropic.Cmp q5 q45 q6 q9) =>
                                                               have q64 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q13 0 q9 15 rfl rfl) q54 :); have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 8)) q63
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q64 :); have q66 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q13 _ q6 _ q15) _ q65 :);
                                                               (Tropic.Lin.finish q5 q13 true q6 false (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q5 q13 3 q6 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) q66 0 q67 q62 :) :); have q70 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q61) :);
                                                               have q71 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 3 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q13 0 q9 15 rfl rfl) (Classical.byContradiction q69)
                                                               (Tropic.Step.cmp_link _ q45 _ _ q70 q29) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q77 := (Tropic.Lin.ofGood _ _ false q11 true _ _ (@Tropic.spot_intro q5 q13 6 _ 15 rfl rfl)
                                                               (Tropic.Op.maxComp q5 q6 q12 q29) :); have q80 := (fun (q72 : ¬Tropic.Cmp q5 q45 q11 q6) => have q76 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                               (Tropic.spot_intro q5 q13 3 q6 15 rfl rfl) q72 :); have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 3)) q76 (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 15 6))) q77 :); (Tropic.Lin.finish q5 q13 false q11 false (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q5 q13 2 q11 15 rfl rfl) (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))
                                                               (Tropic.Lin.plus _ _ _ _ _ q75 _ q78) 0 (@Tropic.checked q5 q13 _ 15 rfl rfl) q27 :) :); have q81 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 2 q11 15 rfl rfl) _ _
                                                               (Tropic.spot_intro q5 q13 3 q6 15 rfl rfl) (Classical.byContradiction q80) q27 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q82 := (Tropic.Mag.plus _ _ _ _ q53 _
                                                               (Tropic.Mag.plus _ _ _ _ q71 _ q81) :); have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q9 15 rfl rfl) _ _
                                                               (Tropic.spot_intro q5 q13 1 q10 15 rfl rfl) q52 (Tropic.Step.cmp_link _ q45 _ _ q44 q29) _ q82 q83 :); (Tropic.Mag.finish _ _ q84 :)
                                                             exact Classical.byContradiction q85),
    ←scale_pair _ _ _ m,pair_comm _ F,pair_comm _ F]
  exact pair_mono h ((w _).mono ((s.paint_flag p).scale z m)
    (fun a => by simpa using bound a))

theorem packing (h : F.Within 0 1) (e : I → IPred A) (p : IPred A)
    (keep : ∀ i a, a ∈ e i → a ∈ p)
    (disj : ∀ i j a, a ∈ e i → a ∈ e j → i = j)
    (l : Legal e) :
    Scale.sum (fun i => s.mass F (e i)) ≤ s.mass F p := by
  obtain ⟨e,rfl⟩ := l.internal
  suffices _ ≤ G.res 1 * s.mass F p by simpa using this
  refine s.overlap h e p _ zero_le_one G.mod_one fun a => ?_
  split_ifs with ha
  · have := G.small_hFinite I
    (suffices q0 : ∀ {x23 : Type}, ∀ {x24 : Type}, ∀ (x25 : x23 → x24 → Prop), (∀ (i j : x23) (a : x24), x25 i a → x25 j a → i = j) → (Finite x23) → ∀ (x28 : x24), @LE.le ℝ _ (Nat.cast ((fun a =>
       Nat.card { i // (fun x => True) i ∧ x25 i a }) x28)) 1 from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard Type
        let q9 := fixed Prop
        let q17 := Arr I (IPred A)
        let q40 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A
        let q41 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q40 q9
        let q69 := ieval (count e fullP) a
        let q92 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q40 I
        have q104 := fun (q70 : ShelfModel.Stage) => have q102 := (fun (q71 : ShelfModel.Sample → Type) (q72 : NSA.Rep q70 I q71) => have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q71
          (@Transfer.Prog.models_empty q70) q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => Prop) q73 (@Transfer.tr_std q70 Type Prop) :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q74 :); have q101 := (fun (q76 : Reidx q70) (q77 : (i : ShelfModel.Sample) → q71 (q76.run i) → Prop) (q78 : NSA.Rep q76.stage (I := IPred I) (α := fun (i : ShelfModel.Sample) => q71
          (q76.run i) → Prop) fullP q77) => have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q71 (q76.run i)) (@Transfer.Prog.models_empty q76.stage) (Rep.reidx q72 q76) :); have q99 := (fun
          (q79 : ShelfModel.Sample → Type) (q80 : NSA.Rep q76.stage A q79) => have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q79 (@Transfer.Prog.models_empty q76.stage) q80 :); have q83 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ q9 _ (fun i => Prop) q82 (@Transfer.tr_std q76.stage Type Prop) :); have q84 := (@Transfer.Prog.rep_readType q76.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q41 (fun i =>
          ⟨⟨PUnit.unit, q79 i⟩, Prop⟩) q83 :); have q85 := (@Transfer.Prog.models_push q76.stage ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) (IPred A) (fun i =>
          ⟨PUnit.unit, q71 (q76.run i)⟩) (fun i => q79 i → Prop) q81 q84 :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q85 :); have q98 := (fun (q87 : Reidx q76.stage) (q88 : (i : ShelfModel.Sample) → q71 (q76.run
          (q87.run i)) → q79 (q87.run i) → Prop) (q89 : NSA.Rep q87.stage e q88) => have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q79 (q87.run i)) (@Transfer.Prog.models_empty q87.stage) (Rep.reidx q80 q87) :);
          have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q71 (q76.run (q87.run i))) q90 (Rep.reidx (Rep.reidx q72 q76) q87) :); have q93 := (@Transfer.Prog.models_push q87.stage
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → Prop) (IPred I) q92 fullP (fun i => ⟨⟨PUnit.unit, q79 (q87.run i)⟩, q71 (q76.run (q87.run i))⟩) (fun i => q77 (q87.run i)) q91 (Rep.reidx q78 q87) :);
          have q94 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → Prop) q17 _ e _ q88 q93 q89 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q90
          (@Transfer.tr_std q87.stage Type ℕ) :); have q96 := (@Transfer.Prog.rep_readType q87.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q40 (fixed ℕ))
          (fun i => ⟨⟨PUnit.unit, q79 (q87.run i)⟩, ℕ⟩) q95 :); have q97 := (@Transfer.Prog.fits q87.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → ρ.1.1.2 → Prop)) (fun ρ => ρ.1.1.1.2 → ℕ) (fun ρ a =>
          Nat.card { i // ρ.1.2 i ∧ ρ.2 i a }) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → ρ.1.1.2 → Prop) q17 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
          ρ.2 → Prop) (IPred I) q92 fullP) e) (Arr A (fixed ℕ)) (fun i => ⟨⟨⟨⟨PUnit.unit, q79 (q87.run i)⟩, q71 (q76.run (q87.run i))⟩, q77 (q87.run i)⟩, q88 i⟩) q94 q96 :); (Transfer.doneBase q87.stage _ q97 :) :);
          (Transfer.discharge _ _ q17 _ _ q86 q98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q76.stage (Type 1) Type) q99 :) :); (Transfer.discharge _ _ (IPred I) _ _ q75 q101 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q70 (Type 1) Type) q102 :)
        have q135 := fun (q1 : ShelfModel.Stage) => have q133 := (fun (q2 : ShelfModel.Sample → Type) (q3 : NSA.Rep q1 I q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q131 := (fun (q5 : ShelfModel.Sample → Type) (q6 : NSA.Rep q1 A q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q10 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ q9 _ (fun i => Prop) q8 (@Transfer.tr_std q1 Type Prop) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
          (IPred A) _ (fun i => q5 i → Prop) q7 q11 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q130 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → q2 (q14.run i) → q5 (q14.run i) → Prop)
          (q16 : NSA.Rep q14.stage e q15) => have q59 := (fun (q18 : NSA.Obj.El I) (q19 : Reidx q14.stage) (q20 : (i : ShelfModel.Sample) → q2 (q14.run (q19.run i))) (q21 : NSA.Rep q19.stage q18 q20) => have q57 := (fun (q22 : NSA.Obj.El I)
          (q23 : Reidx q19.stage) (q24 : (i : ShelfModel.Sample) → q2 (q14.run (q19.run (q23.run i)))) (q25 : NSA.Rep q23.stage q22 q24) => have q55 := (fun (q26 : NSA.Obj.El A) (q27 : Reidx q23.stage) (q28 : (i : ShelfModel.Sample) → q5
          (q14.run (q19.run (q23.run (q27.run i))))) (q29 : NSA.Rep q27.stage q26 q28) => have q30 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q14) q19) q23) q27 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _
          (fun i => q5 (q14.run (q19.run (q23.run (q27.run i))))) (@Transfer.Prog.models_empty q27.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => Prop) q31
          (@Transfer.tr_std q27.stage Type Prop) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :); have q34 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q19) q23) q27 :);
          have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q14.run (q19.run (q23.run (q27.run i))))) (@Transfer.Prog.models_empty q27.stage) q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ (IPred A) _ (fun i => q5 (q14.run (q19.run (q23.run (q27.run i)))) → Prop) q35 q33 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q17 _ e _ (fun i => q15 (q19.run (q23.run (q27.run i)))) q36
          (@Rep.reidx _ q17 _ e _ (@Rep.reidx _ q17 _ e _ (@Rep.reidx _ q17 _ e q15 q16 q19) q23) q27) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q18 _ (fun i => q20 (q23.run (q27.run i))) q37 (Rep.reidx
          (Rep.reidx q21 q23) q27) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (IPred A) e q18) _ q38 :); have q42 := (@Transfer.Prog.models_push q27.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
          ρ.1.2 → ρ.2) (Arr A q9) q41 (ieval e q18) (fun i => ⟨⟨PUnit.unit, q5 (q14.run (q19.run (q23.run (q27.run i))))⟩, Prop⟩) (fun i => q15 (q19.run (q23.run (q27.run i))) (q20 (q23.run (q27.run i)))) q32 q39 :);
          have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q26 _ q28 q42 q29 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A q9 (ieval e q18) q26) _ q43 :); have q45 := (Transfer.Prog.models_push _
          (fun ρ => Prop) q9 _ (ieval (ieval e q18) q26) _ (fun i => q15 (q19.run (q23.run (q27.run i))) (q20 (q23.run (q27.run i))) (q28 i)) (@Transfer.Prog.models_empty q27.stage) q44 :); have q46 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.2) _ _ q45 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (IPred A) e q22) _ (@Transfer.Prog.models_push _ _ _ I _ q22 _ _ q37 (@Rep.reidx _ I _ q22 q24 q25 q27)) :);
          have q48 := (@Transfer.Prog.models_push q27.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A q9) q41 (ieval e q22) (fun i => ⟨⟨PUnit.unit, q5 (q14.run (q19.run (q23.run (q27.run i))))⟩, Prop⟩) (fun i =>
          q15 (q19.run (q23.run (q27.run i))) (q24 (q27.run i))) q32 q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q26 _ q28 q48 q29 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A q9
          (ieval e q22) q26) _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Prop) q9 _ (ieval (ieval e q22) q26) _ (fun i => q15 (q19.run (q23.run (q27.run i))) (q24 (q27.run i)) (q28 i))
          (@Transfer.Prog.models_empty q27.stage) q50 :); have q52 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q51 :); have q53 := (Transfer.tr_arrow (q26 ∈ ieval e q22) _ _ _ q52 (@Transfer.tr_eq _ I _ q18 q22 _ _ (Rep.reidx
          (Rep.reidx q21 q23) q27) (@Rep.reidx _ I _ q22 q24 q25 q27)) :); (Transfer.tr_arrow (q26 ∈ ieval e q18) _ _ _ q46 q53 :) :); (Transfer.tr_all _ _ (fun a => a ∈ ieval e q18 → a ∈ ieval e q22 → q18 = q22) (fun i a => q15 (q19.run
          (q23.run i)) (q20 (q23.run i)) a → q15 (q19.run (q23.run i)) (q24 i) a → q20 (q23.run i) = q24 i) (Rep.reidx (Rep.reidx (Rep.reidx q6 q14) q19) q23) q55 :) :); (Transfer.tr_all _ _ (fun j =>
          ∀ a ∈ ieval e q18, a ∈ ieval e j → q18 = j) (fun i j => ∀ (a : q5 (q14.run (q19.run i))), q15 (q19.run i) (q20 i) a → q15 (q19.run i) j a → q20 i = j) (Rep.reidx (Rep.reidx q3 q14) q19) q57 :) :); have q60 := (Transfer.tr_all _ _
          (fun i => ∀ (j : NSA.Obj.El I), ∀ a ∈ ieval e i, a ∈ ieval e j → i = j) (fun i i_1 => ∀ (j : q2 (q14.run i)) (a : q5 (q14.run i)), q15 i i_1 a → q15 i j a → i_1 = j) (Rep.reidx q3 q14) q59 :); have q129 := (fun
          (q61 : Reidx q14.stage) (q62 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q14.run (q61.run i))) (a : q5 (q14.run (q61.run i))), q15 (q61.run i) i_1 a → q15 (q61.run i) j a → i_1 = j) => have q63 := (Transfer.tr_fact (IsHFinite I) _
          (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ I _ (Rep.reidx q3 q14) q61))) :); have q128 := (fun (q64 : Reidx q61.stage)
          (q65 : ∀ (i : ShelfModel.Sample), Finite (q2 (q14.run (q61.run (q64.run i))))) => have q126 := (fun (q66 : Reidx q64.stage) (q67 : (i : ShelfModel.Sample) → q5 (q14.run (q61.run (q64.run (q66.run i)))))
          (q68 : NSA.Rep q66.stage a q67) => have q105 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q61) q64) q66 :); have q106 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q14) q61) q64) q66 :);
          have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q14.run (q61.run (q64.run (q66.run i))))) (@Transfer.Prog.models_empty q66.stage) q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ I _ (fun i => q2 (q14.run (q61.run (q64.run (q66.run i))))) q107 q105 :); have q109 := (Transfer.Prog.rep_read _ _ _ _ _ (@fullP._proof_1 I) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _
          (@Transfer.Prog.models_empty q66.stage) q105) :); have q110 := (@Transfer.Prog.models_push q66.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → Prop) (IPred I) q92 fullP (fun i => ⟨⟨PUnit.unit, q5 (q14.run (q61.run
          (q64.run (q66.run i))))⟩, q2 (q14.run (q61.run (q64.run (q66.run i))))⟩) (fun i x => True) q108 q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → Prop) q17 _ e _ (fun i => q15 (q61.run (q64.run
          (q66.run i)))) q110 (@Rep.reidx _ q17 _ e _ (@Rep.reidx _ q17 _ e _ (@Rep.reidx _ q17 _ e q15 q16 q61) q64) q66) :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q104) _ q111 :);
          have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q107 (@Transfer.tr_std q66.stage Type ℕ) :); have q114 := (@Transfer.Prog.models_push q66.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
          (fun ρ => ρ.1.2 → ρ.2) (Arr A (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q40 (fixed ℕ)) (count e fullP) (fun i => ⟨⟨PUnit.unit, q5 (q14.run (q61.run (q64.run (q66.run i))))⟩, ℕ⟩) (fun i a =>
          Nat.card { i_1 // True ∧ q15 (q61.run (q64.run (q66.run i))) i_1 a }) q113 q112 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ q67 q114 q68 :); have q116 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 A (fixed ℕ) (count e fullP) a) _ q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q69 _ (fun i => Nat.card { i_1 // True ∧ q15 (q61.run (q64.run (q66.run i))) i_1 (q67 i) })
          (@Transfer.Prog.models_empty q66.stage) q116 :); have q118 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q69) _ q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
          (hnatCast q69) _ (fun i => Nat.cast (Nat.card { i_1 // True ∧ q15 (q61.run (q64.run (q66.run i))) i_1 (q67 i) })) (@Transfer.Prog.models_empty q66.stage) q118 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ 1 _ (fun i => 1) q119 (@Transfer.tr_std q66.stage ℝ 1) :); have q121 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q120 :); have q124 := (fun (q122 : ShelfModel.Sample) => q0 _ (q62 (q64.run
          (q66.run q122))) (q65 (q66.run q122)) (q67 q122) :); (Transfer.doneBase q66.stage _ (Transfer.finish _ _ q121 q124) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q6 q14) q61) q64) q126 :) :);
          (Transfer.dischargeProof _ _ _ this _ q63 q128 :) :); (Transfer.dischargeProof _ _ _ disj _ q60 q129 :) :); (Transfer.discharge _ _ q17 _ _ q13 q130 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
          (Type 1) Type) q131 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q133 :)
        exact Transfer.doneClose _ _ q135); rename_i qc0; clear A I s qc0 packing p e keep disj l a ha this; intro I A e disj this a)
    let := Fintype.ofFinite I
    simp
    exact Fintype.card_le_one_iff_subsingleton.mpr (by
      refine ⟨fun i j => ?_⟩
      exact Subtype.ext (disj i j _ i.property j.property))
  · (suffices q0 : ∀ {x22 : Type}, ∀ {x23 : Type}, ∀ (x24 : x22 → x23 → Prop), ∀ (x25 : x23 → Prop), (∀ (i : x22) (a : x23), x24 i a → x25 a) → ∀ (x27 : x23), (¬x25 x27) → @LE.le ℝ _ (Nat.cast ((fun a =>
       Nat.card { i // (fun x => True) i ∧ x24 i a }) x27)) 0 from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard Type
        let q9 := fixed Prop
        let q17 := Arr I (IPred A)
        let q72 := ieval (count e fullP) a
        have q106 := fun (q73 : ShelfModel.Stage) => have q104 := (fun (q74 : ShelfModel.Sample → Type) (q75 : NSA.Rep q73 I q74) => have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q74
          (@Transfer.Prog.models_empty q73) q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => Prop) q76 (@Transfer.tr_std q73 Type Prop) :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q77 :); have q103 := (fun (q79 : Reidx q73) (q80 : (i : ShelfModel.Sample) → q74 (q79.run i) → Prop) (q81 : NSA.Rep q79.stage (I := IPred I) (α := fun (i : ShelfModel.Sample) => q74
          (q79.run i) → Prop) fullP q80) => have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q74 (q79.run i)) (@Transfer.Prog.models_empty q79.stage) (Rep.reidx q75 q79) :); have q101 := (fun
          (q82 : ShelfModel.Sample → Type) (q83 : NSA.Rep q79.stage A q82) => have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q82 (@Transfer.Prog.models_empty q79.stage) q83 :); have q86 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ q9 _ (fun i => Prop) q85 (@Transfer.tr_std q79.stage Type Prop) :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
          (IPred A) _ (fun i => q82 i → Prop) q84 q87 :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q88 :); have q100 := (fun (q90 : Reidx q79.stage) (q91 : (i : ShelfModel.Sample) → q74 (q79.run
          (q90.run i)) → q82 (q90.run i) → Prop) (q92 : NSA.Rep q90.stage e q91) => have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q82 (q90.run i)) (@Transfer.Prog.models_empty q90.stage) (Rep.reidx q83 q90) :);
          have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q74 (q79.run (q90.run i))) q93 (Rep.reidx (Rep.reidx q75 q79) q90) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ fullP _
          (fun i => q80 (q90.run i)) q94 (Rep.reidx q81 q90) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → Prop) q17 _ e _ q91 q95 q92 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _
          (fun i => ℕ) q93 (@Transfer.tr_std q90.stage Type ℕ) :); have q98 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q97 :); have q99 := (@Transfer.Prog.fits q90.stage
          ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → ρ.1.1.2 → Prop)) (fun ρ => ρ.1.1.1.2 → ℕ) (fun ρ a => Nat.card { i // ρ.1.2 i ∧ ρ.2 i a }) (Transfer.Prog.push
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → ρ.1.1.2 → Prop) q17 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) I) fullP) e) (Arr A (fixed ℕ)) (fun i => ⟨⟨⟨⟨PUnit.unit, q82 (q90.run i)⟩, q74 (q79.run (q90.run i))⟩, q80
          (q90.run i)⟩, q91 i⟩) q96 q98 :); (Transfer.doneBase q90.stage _ q99 :) :); (Transfer.discharge _ _ q17 _ _ q89 q100 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q79.stage (Type 1) Type) q101 :) :);
          (Transfer.discharge _ _ (IPred I) _ _ q78 q103 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q73 (Type 1) Type) q104 :)
        have q139 := fun (q1 : ShelfModel.Stage) => have q137 := (fun (q2 : ShelfModel.Sample → Type) (q3 : NSA.Rep q1 I q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q135 := (fun (q5 : ShelfModel.Sample → Type) (q6 : NSA.Rep q1 A q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q10 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ q9 _ (fun i => Prop) q8 (@Transfer.tr_std q1 Type Prop) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
          (IPred A) _ (fun i => q5 i → Prop) q7 q11 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q134 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → q2 (q14.run i) → q5 (q14.run i) → Prop)
          (q16 : NSA.Rep q14.stage e q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q6 q14) :); have q19 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ q9 _ (fun i => Prop) q18 (@Transfer.tr_std q14.stage Type Prop) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q133 := (fun (q21 : Reidx q14.stage)
          (q22 : (i : ShelfModel.Sample) → q5 (q14.run (q21.run i)) → Prop) (q23 : NSA.Rep q21.stage p q22) => have q55 := (fun (q24 : NSA.Obj.El I) (q25 : Reidx q21.stage) (q26 : (i : ShelfModel.Sample) → q2 (q14.run (q21.run
          (q25.run i)))) (q27 : NSA.Rep q25.stage q24 q26) => have q53 := (fun (q28 : NSA.Obj.El A) (q29 : Reidx q25.stage) (q30 : (i : ShelfModel.Sample) → q5 (q14.run (q21.run (q25.run (q29.run i))))) (q31 : NSA.Rep q29.stage q28 q30) =>
          have q32 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q14) q21) q25) q29 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q14.run (q21.run (q25.run (q29.run i)))))
          (@Transfer.Prog.models_empty q29.stage) q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => Prop) q33 (@Transfer.tr_std q29.stage Type Prop) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q34 :); have q36 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q21) q25) q29 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q14.run (q21.run (q25.run (q29.run i)))))
          (@Transfer.Prog.models_empty q29.stage) q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (IPred A) _ (fun i => q5 (q14.run (q21.run (q25.run (q29.run i)))) → Prop) q37 q35 :);
          have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q17 _ e _ (fun i => q15 (q21.run (q25.run (q29.run i)))) q38 (@Rep.reidx _ q17 _ e _ (@Rep.reidx _ q17 _ e _ (@Rep.reidx _ q17 _ e q15 q16 q21) q25) q29) :);
          have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q24 _ (fun i => q26 (q29.run i)) q39 (Rep.reidx q27 q29) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (IPred A) e q24) _ q40 :);
          have q42 := (@Transfer.Prog.models_push q29.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A q9) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q4 Transfer.Prog.empty A) q9) (ieval e q24) (fun i => ⟨⟨PUnit.unit, q5 (q14.run (q21.run (q25.run (q29.run i))))⟩, Prop⟩) (fun i => q15 (q21.run (q25.run (q29.run i))) (q26 (q29.run i))) q34 q41 :);
          have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q28 _ q30 q42 q31 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A q9 (ieval e q24) q28) _ q43 :); have q45 := (Transfer.Prog.models_push _
          (fun ρ => Prop) q9 _ (ieval (ieval e q24) q28) _ (fun i => q15 (q21.run (q25.run (q29.run i))) (q26 (q29.run i)) (q30 i)) (@Transfer.Prog.models_empty q29.stage) q44 :); have q46 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.2) _ _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr A q9) _ p _ (fun i => q22 (q25.run (q29.run i))) q34 (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p q22 q23 q25) q29) :);
          have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q28 _ q30 q47 q31 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A q9 p q28) _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ =>
          Prop) q9 _ (ieval p q28) _ (fun i => q22 (q25.run (q29.run i)) (q30 i)) (@Transfer.Prog.models_empty q29.stage) q49 :); have q51 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q50 :); (Transfer.tr_arrow (q28 ∈ ieval e q24)
          (q28 ∈ p) _ _ q46 q51 :) :); (Transfer.tr_all _ _ (fun a => a ∈ ieval e q24 → a ∈ p) (fun i a => q15 (q21.run (q25.run i)) (q26 i) a → q22 (q25.run i) a) (Rep.reidx (Rep.reidx (Rep.reidx q6 q14) q21) q25) q53 :) :);
          have q56 := (Transfer.tr_all _ _ (fun i => ∀ a ∈ ieval e i, a ∈ p) (fun i i_1 => ∀ (a : q5 (q14.run (q21.run i))), q15 (q21.run i) i_1 a → q22 i a) (Rep.reidx (Rep.reidx q3 q14) q21) q55 :); have q132 := (fun
          (q57 : Reidx q21.stage) (q58 : ∀ (i : ShelfModel.Sample) (i_1 : q2 (q14.run (q21.run (q57.run i)))) (a : q5 (q14.run (q21.run (q57.run i)))), q15 (q21.run (q57.run i)) i_1 a → q22 (q57.run i) a) => have q130 := (fun
          (q59 : Reidx q57.stage) (q60 : (i : ShelfModel.Sample) → q5 (q14.run (q21.run (q57.run (q59.run i))))) (q61 : NSA.Rep q59.stage a q60) => have q62 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q14) q21) q57) q59 :);
          have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q14.run (q21.run (q57.run (q59.run i))))) (@Transfer.Prog.models_empty q59.stage) q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ q9 _ (fun i => Prop) q63 (@Transfer.tr_std q59.stage Type Prop) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr A q9) _ p _ (fun i => q22 (q57.run (q59.run i))) q64 (Rep.reidx
          (Rep.reidx q23 q57) q59) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ q60 q65 q61 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A q9 p a) _ q66 :);
          have q68 := (Transfer.Prog.models_push _ (fun ρ => Prop) q9 _ (ieval p a) _ (fun i => q22 (q57.run (q59.run i)) (q60 i)) (@Transfer.Prog.models_empty q59.stage) q67 :); have q69 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.2) _ _ q68 :); have q108 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q21) q57) q59 :); have q128 := (fun (q70 : Reidx q59.stage) (q71 : ∀ (i : ShelfModel.Sample), ¬q22 (q57.run (q59.run (q70.run i))) (q60
          (q70.run i))) => have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q14.run (q21.run (q57.run (q59.run (q70.run i)))))) (@Transfer.Prog.models_empty q70.stage) (@Rep.reidx _ q4 _ A _ q62 q70) :);
          have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q14.run (q21.run (q57.run (q59.run (q70.run i)))))) q107 (Rep.reidx q108 q70) :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _
          (@fullP._proof_1 I) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _ (@Transfer.Prog.models_empty q70.stage) (Rep.reidx q108 q70)) :); have q111 := (@Transfer.Prog.models_push q70.stage
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) I) fullP (fun i =>
          ⟨⟨PUnit.unit, q5 (q14.run (q21.run (q57.run (q59.run (q70.run i)))))⟩, q2 (q14.run (q21.run (q57.run (q59.run (q70.run i)))))⟩) (fun i x => True) q109 q110 :); have q112 := (Rep.reidx (@Rep.reidx _ q17 _ e _
          (@Rep.reidx _ q17 _ e _ (@Rep.reidx _ q17 _ e q15 q16 q21) q57) q59) q70 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → Prop) q17 _ e _ (fun i => q15 (q21.run (q57.run (q59.run
          (q70.run i))))) q111 q112 :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q106) _ q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q107
          (@Transfer.tr_std q70.stage Type ℕ) :); have q116 := (@Transfer.Prog.models_push q70.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
          Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) (fixed ℕ)) (count e fullP) (fun i => ⟨⟨PUnit.unit, q5 (q14.run (q21.run (q57.run (q59.run (q70.run i)))))⟩, ℕ⟩) (fun i a =>
          Nat.card { i_1 // True ∧ q15 (q21.run (q57.run (q59.run (q70.run i)))) i_1 a }) q115 q114 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ (fun i => q60 (q70.run i)) q116
          (@Rep.reidx _ A _ a q60 q61 q70) :); have q118 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed ℕ) (count e fullP) a) _ q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q72 _ (fun i =>
          Nat.card { i_1 // True ∧ q15 (q21.run (q57.run (q59.run (q70.run i)))) i_1 (q60 (q70.run i)) }) (@Transfer.Prog.models_empty q70.stage) q118 :); have q120 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast q72) _ q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q72) _ (fun i => Nat.cast
          (Nat.card { i_1 // True ∧ q15 (q21.run (q57.run (q59.run (q70.run i)))) i_1 (q60 (q70.run i)) })) (@Transfer.Prog.models_empty q70.stage) q120 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i =>
          0) q121 (@Transfer.tr_std q70.stage ℝ 0) :); have q123 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q122 :); have q126 := (fun (q124 : ShelfModel.Sample) => q0 _ _ (q58 (q59.run (q70.run q124))) _ (q71 q124) :);
          (Transfer.doneBase q70.stage _ (Transfer.finish _ _ q123 q126) :) :); (Transfer.dischargeProof _ _ _ ha _ (Transfer.tr_not (a ∈ p) _ q69) q128 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx
          (Rep.reidx q6 q14) q21) q57) q130 :) :); (Transfer.dischargeProof _ _ _ keep _ q56 q132 :) :); (Transfer.discharge _ _ (IPred A) _ _ q20 q133 :) :); (Transfer.discharge _ _ q17 _ _ q13 q134 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q135 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q137 :)
        exact Transfer.doneClose _ _ q139); rename_i qc0; clear A I s qc0 packing p e keep disj l a ha; intro I A e p keep a ha)
    simp [show ∀ i, ¬e i a by grind]

set_option maxHeartbeats 4000000 in
/-- Coverage controls mean mass on complement by overlap. -/
theorem blackouts [HFinite I] [Nonempty I] (h : F.Within 0 1) (e : I ⟶ᵢ IPred A) (p : IPred A)
    (b : ℝˢ) (z : 0 ≤ b) (m : b ≤ 1)
    (cover : ∀ a, a ∈ p → b ≤ Rig.freq e a) :
    ravg (fun i => s.mass F (p ∩ₚ ¬ₚ(e i))) ≤ (1-G.res b) * s.mass F p := by
  have mcard := G.small_mod I
  have := G.small_hFinite I
  rw [ravg, rexpect_unif (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (legal_mass s J) (legal_auto F J)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop)) (fun ρ =>
    ρ.1.1.2 → Prop) (fun ρ a => ρ.1.2 a ∧ ρ.2 a) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred A)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) p) J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (fun ρ a => ¬ρ.2 a)
    (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) J) (Plot.app
    (legal_ieval_const e J) ‹Plot x›)))))), div_le_iff₀' (Scale.small_card_pos G I)]
  rw [←mul_assoc, show G.res (hcard I) * (1-G.res b) = G.res ((hcard I : ℝˢ)*(1-b)) by
    rw [Scale.res_mul mcard (by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 := 1 - b
                                 have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                 let q6 := Tropic.Step.one q5
                                 have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                 let q10 := Tropic.Step.two q5
                                 let q11 := Tropic.Op.sub q5 b q6
                                 let q12 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => q11) fun h => b) }
                                 have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 1 q2 9 rfl rfl) _ _ (Tropic.spot_intro q5 q12 3 b 9 rfl rfl) _ _ (Tropic.spot_intro q5 q12 0 q6 9 rfl rfl) (Tropic.Op.subRow q5 q6 b)
                                 have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 2 q11 9 rfl rfl) _ _ (Tropic.spot_intro q5 q12 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q12 3 b 9 rfl rfl) (Tropic.Op.subRow q5 b q6)
                                 have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ (Tropic.Lin.rzNeg _ _ _ q14)
                                 have q27 := Tropic.Lin.ofGood _ _ true q11 false _ _ (Tropic.spot_intro q5 q12 3 b 9 rfl rfl) z
                                 have q30 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 0))) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))) (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                   (Nat.pow 9 2)) 1))) 9 rfl rfl
                                 have q35 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))))) 9 rfl rfl
                                 have q37 := fun (q1 : ¬Scale.Mod G q2) => have q19 := (fun (q9 : ¬Tropic.Cmp q5 q10 q2 q11) => have q16 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q12 2 q11 9 rfl rfl) q9 :);
                                   have q17 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q2 _ q15) (Tropic.Pack.spot (Nat.pow 9 2)) q16 :); (Tropic.Lin.finish q5 q12 false q2 true (Tropic.Pack.spot (Nat.pow 9 1))
                                   (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.spot (Nat.pow 9 3)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 0))) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 9 3)))))) (Tropic.Pack.spot (Nat.pow 9 2))) q17 0 (@Tropic.checked q5 q12 _ 9 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :) :); have q20 := (Tropic.Mag.weak _ _ _ _ _ _
                                   (Tropic.spot_intro q5 q12 1 q2 9 rfl rfl) _ _ (Tropic.spot_intro q5 q12 2 q11 9 rfl rfl) (Classical.byContradiction q19) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                                   have q25 := (fun (q22 : Tropic.Good q5 true false q11) => have q23 := (Tropic.Step.sign_zero _ _ q22 (@Iff.mp _ _ (@Tropic.Op.leSub q5 b q6) m) :); (Tropic.Step.cmp_link _ _ _ _
                                   (Classical.byContradiction q19) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) q23 :) :); have q32 := (fun (q21 : ¬Tropic.Cmp q5 q10 q11 q6) => have q26 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                   (Tropic.spot_intro q5 q12 0 q6 9 rfl rfl) q21 :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))) q26 (Tropic.Pack.spot (Nat.pow 9 3)) q27 :);
                                   have q29 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q12 _ q11 _ q14) _ q28 :); (Tropic.Lin.finish q5 q12 true q11 false (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q5 q12 2 q11 9 rfl rfl)
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))) (Tropic.Pack.spot (Nat.pow 9 3)))) q29 0 q30 q25 :) :); have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) (Tropic.Step.cmp_z q5
                                   (Scale.v G) q2 q6 q1) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 2 q11 9 rfl rfl) _ _ (Tropic.spot_intro q5 q12 0 q6 9 rfl rfl) (Classical.byContradiction q32) q33
                                   (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q2 9 rfl rfl) q1 q8 _
                                   (Tropic.Mag.plus _ _ _ _ q20 _ q34) q35 :); (Tropic.Mag.finish _ _ q36 :)
                                 exact Classical.byContradiction q37)), Scale.res_sub G.mod_one (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                     let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                                     let q5 := Tropic.Step.one q4
                                                                                                     have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                                                                     have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => b) fun h =>
                                                                                                       Tropic.Op.sub q4 b q5) }) 0 q5 7 rfl rfl
                                                                                                     have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => b) fun h =>
                                                                                                       Tropic.Op.sub q4 b q5) }) 2 (Tropic.Op.sub q4 b q5) 7 rfl rfl
                                                                                                     have q11 := @Iff.mp (b ≤ 1) (Tropic.Good q4 true true (Tropic.Op.sub q4 b q5)) (Tropic.Op.leSub q4 b q5) m
                                                                                                     have q19 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => b) fun h =>
                                                                                                       Tropic.Op.sub q4 b q5) }) 1 b 7 rfl rfl
                                                                                                     have q21 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => b) fun h =>
                                                                                                       Tropic.Op.sub q4 b q5) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                       (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                                                                                                     have q23 := fun (q1 : ¬Scale.Mod G b) => have q16 := (fun (q14 : Tropic.Good q4 true true b) => Tropic.Step.cmp_z q4 (Scale.v G) b q5 q1
                                                                                                       (Tropic.Step.sign_zero q4 b z q14) :); have q18 := (fun (q8 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) b q5) =>
                                                                                                       have q12 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q9 q8)
                                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofGood _ _ _ b _ _ _ q10 q11) :); have q13 := (Tropic.Lin.plus _ _ _ _ _
                                                                                                       (@Tropic.Lin.ofZero q4 _ _ b _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) q5 _
                                                                                                       (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) b _ (@Tropic.spot_intro q4 _ 1 b 7 rfl rfl) (@Tropic.Op.subRow q4 b q5))) _ q12 :);
                                                                                                       (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => b) fun h =>
                                                                                                       Tropic.Op.sub q4 b q5) }) true b true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q4 _ 1 b 7 rfl rfl) (Tropic.Pack.plus
                                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap
                                                                                                       (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap
                                                                                                       (Tropic.Pack.spot (Nat.pow 7 2))))) q13 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q16 :) :);
                                                                                                       have q20 := (Tropic.Mag.weak _ _ _ _ _ _ q19 _ _ q9 (Classical.byContradiction q18) (Tropic.Step.cmp_z q4 (Scale.v G) b q5 q1)
                                                                                                       (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q19 q1 q7 _ q20 q21 :);
                                                                                                       (Tropic.Mag.finish _ _ q22 :)
                                                                                                     exact Classical.byContradiction q23)),Scale.res_one]]
  let w : I ⟶ᵢ IPred A := Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% ρ.2) → Prop)) × ((delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2) → Prop)) (fun ρ =>
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% (delta% ρ.1).1).2) → Prop) (fun ρ i a => (delta% (delta% ρ.1).2) a ∧ ¬(delta% ρ.2) i a) (Transfer.Prog.push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% ρ.2) → Prop)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2) → Prop) (Arr I (IPred A)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
    (delta% ρ.2) → Prop) (IPred A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) A) p) e) (Arr I
    (IPred A)) (by
                              (set_option backward.isDefEq.respectTransparency false in
                               have q35 := fun (q1 : ShelfModel.Stage) => have q33 := (fun (q2 : ShelfModel.Sample → Type) (q3 : NSA.Rep q1 A q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q2
                                 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q4 (@Transfer.tr_std q1 Type Prop) :);
                                 have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q32 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Prop) (q9 : NSA.Rep q7.stage p q8) =>
                                 have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :);
                                 have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q13 (@Transfer.tr_std q7.stage Type Prop) :); have q15 := (Transfer.Prog.rep_readType _
                                 (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q30 := (fun (q10 : ShelfModel.Sample → Type) (q11 : NSA.Rep q7.stage I q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                 (GermKit.U.standard Type) _ I _ q10 (@Transfer.Prog.models_empty q7.stage) q11 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (IPred A) _ (fun i => q2
                                 (q7.run i) → Prop) q12 q15 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q28 := (fun (q18 : Reidx q7.stage) (q19 : (i : ShelfModel.Sample) → q10 (q18.run i) → q2
                                 (q7.run (q18.run i)) → Prop) (q20 : NSA.Rep q18.stage e q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q10 (q18.run i))
                                 (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q11 q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q7.run (q18.run i))) q21 (Rep.reidx
                                 (Rep.reidx q3 q7) q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred A) _ p _ (fun i => q8 (q18.run i)) q22 (Rep.reidx q9 q18) :); have q24 := (Transfer.Prog.models_push _
                                 (fun ρ => ρ.1.1.2 → ρ.1.2 → Prop) (Arr I (IPred A)) _ e _ q19 q23 q20 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (IPred A) _ (fun i => q2 (q7.run
                                 (q18.run i)) → Prop) q21 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty q18.stage)
                                 (Rep.reidx (Rep.reidx q3 q7) q18)) (@Transfer.tr_std _ Type Prop))) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q27 := (@Transfer.Prog.fits q18.stage
                                 ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) × (ρ.1.1.2 → ρ.1.2 → Prop)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2 → Prop) (fun ρ i a => ρ.1.2 a ∧ ¬ρ.2 i a) (Transfer.Prog.push
                                 ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.1.2 → ρ.1.2 → Prop) (Arr I (IPred A)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → Prop) (IPred A)
                                 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) A) p) e) (Arr I
                                 (IPred A)) (fun i => ⟨⟨⟨⟨PUnit.unit, q10 (q18.run i)⟩, q2 (q7.run (q18.run i))⟩, q8 (q18.run i)⟩, q19 i⟩) q24 q26 :); (Transfer.doneBase q18.stage _ q27 :) :); (Transfer.discharge _ _ (Arr I
                                 (IPred A)) _ _ q17 q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage (Type 1) Type) q30 :) :); (Transfer.discharge _ _ (IPred A) _ _ q6 q32 :) :);
                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q33 :)
                               exact Transfer.doneClose _ _ q35))
  have ew : ∀ i, p ∩ₚ ¬ₚ(e i) = w i := by (suffices q0 : ∀ {I A : Type} (p : A → Prop) (e : I → A → Prop) (i : I), (fun a => p a ∧ (fun a => ¬e i a) a) = (fun i a => p a ∧ ¬e i a) i from (by
                                              set_option backward.isDefEq.respectTransparency false in
                                              let q4 := GermKit.U.standard Type
                                              let q22 := Arr I (IPred A)
                                              have q71 := fun (q38 : ShelfModel.Stage) => have q69 := (fun (q39 : ShelfModel.Sample → Type) (q40 : NSA.Rep q38 A q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q39
                                                (@Transfer.Prog.models_empty q38) q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q41 (@Transfer.tr_std q38 Type Prop) :);
                                                have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q42 :); have q68 := (fun (q44 : Reidx q38) (q45 : (i : ShelfModel.Sample) → q39 (q44.run i) → Prop)
                                                (q46 : NSA.Rep q44.stage p q45) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q39 (q44.run i)) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx q40 q44) :);
                                                have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q50 (@Transfer.tr_std q44.stage Type Prop) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                ρ.1.2 → ρ.2) _ _ q51 :); have q66 := (fun (q47 : ShelfModel.Sample → Type) (q48 : NSA.Rep q44.stage I q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q47
                                                (@Transfer.Prog.models_empty q44.stage) q48 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (IPred A) _ (fun i => q39 (q44.run i) → Prop) q49 q52 :);
                                                have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q53 :); have q65 := (fun (q55 : Reidx q44.stage) (q56 : (i : ShelfModel.Sample) → q47 (q55.run i) → q39 (q44.run
                                                (q55.run i)) → Prop) (q57 : NSA.Rep q55.stage e q56) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q47 (q55.run i)) (@Transfer.Prog.models_empty q55.stage)
                                                (Rep.reidx q48 q55) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q39 (q44.run (q55.run i))) q58 (Rep.reidx (Rep.reidx q40 q44) q55) :);
                                                have q60 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred A) _ p _ (fun i => q45 (q55.run i)) q59 (Rep.reidx q46 q55) :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
                                                ρ.1.1.2 → ρ.1.2 → Prop) q22 _ e _ q56 q60 q57 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (IPred A) _ (fun i => q39 (q44.run (q55.run i)) → Prop) q58
                                                (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ A _ _ (@Transfer.Prog.models_empty q55.stage) (Rep.reidx
                                                (Rep.reidx q40 q44) q55)) (@Transfer.tr_std _ Type Prop))) :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q62 :); have q64 := (@Transfer.Prog.fits q55.stage
                                                ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) × (ρ.1.1.2 → ρ.1.2 → Prop)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2 → Prop) (fun ρ i a => ρ.1.2 a ∧ ¬ρ.2 i a) (Transfer.Prog.push
                                                ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.1.2 → ρ.1.2 → Prop) q22 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → Prop) (IPred A)
                                                (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) A) p) e) q22 (fun i => ⟨⟨⟨⟨PUnit.unit, q47
                                                (q55.run i)⟩, q39 (q44.run (q55.run i))⟩, q45 (q55.run i)⟩, q56 i⟩) q61 q63 :); (Transfer.doneBase q55.stage _ q64 :) :); (Transfer.discharge _ _ q22 _ _ q54 q65 :) :);
                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q44.stage (Type 1) Type) q66 :) :); (Transfer.discharge _ _ (IPred A) _ _ q43 q68 :) :);
                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 (Type 1) Type) q69 :)
                                              have q89 := fun (q1 : ShelfModel.Stage) => have q87 := (fun (q2 : ShelfModel.Sample → Type) (q3 : NSA.Rep q1 I q2) => have q85 := (fun (q5 : ShelfModel.Sample → Type) (q6 : NSA.Rep q1 A q5) =>
                                                have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _
                                                (fun i => Prop) q7 (@Transfer.tr_std q1 Type Prop) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q84 := (fun (q10 : Reidx q1)
                                                (q11 : (i : ShelfModel.Sample) → q5 (q10.run i) → Prop) (q12 : NSA.Rep q10.stage p q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q10.run i))
                                                (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run i))
                                                (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q6 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q14
                                                (@Transfer.tr_std q10.stage Type Prop) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
                                                (IPred A) _ (fun i => q5 (q10.run i) → Prop) q13 q16 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q83 := (fun (q19 : Reidx q10.stage)
                                                (q20 : (i : ShelfModel.Sample) → q2 (q10.run (q19.run i)) → q5 (q10.run (q19.run i)) → Prop) (q21 : NSA.Rep q19.stage e q20) => have q77 := (fun (q23 : NSA.Obj.El I) (q24 : Reidx q19.stage)
                                                (q25 : (i : ShelfModel.Sample) → q2 (q10.run (q19.run (q24.run i)))) (q26 : NSA.Rep q24.stage q23 q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5
                                                (q10.run (q19.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q19) q24) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop)
                                                (IPred A) _ p _ (fun i => q11 (q19.run (q24.run i))) q27 (Rep.reidx (Rep.reidx q12 q19) q24) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q10.run
                                                (q19.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q19) q24) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (IPred A) _
                                                (fun i => q5 (q10.run (q19.run (q24.run i))) → Prop) q29 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q27 (@Transfer.tr_std _ Type Prop))) :);
                                                have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q22 _ e _ (fun i => q20 (q24.run i)) q30 (@Rep.reidx _ q22 _ e q20 q21 q24) :); have q32 := (Transfer.Prog.models_push _
                                                (fun ρ => ρ.1.1.2) I _ q23 _ q25 q31 q26 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (IPred A) e q23) _ q32 :); have q34 := (@Transfer.Prog.models_push q24.stage
                                                ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) (ieval e q23) (fun i => ⟨PUnit.unit, q5 (q10.run (q19.run
                                                (q24.run i)))⟩) (fun i => q20 (q24.run i) (q25 i)) q27 q33 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@inv._proof_1 A (ieval e q23)) _ q34 :);
                                                have q36 := (@Transfer.Prog.models_push q24.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (IPred A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                                                ρ.2 → Prop) (IPred A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) p) (inv (ieval e q23)) (fun i => ⟨⟨PUnit.unit, q5 (q10.run (q19.run (q24.run i)))⟩, q11 (q19.run
                                                (q24.run i))⟩) (fun i a => ¬q20 (q24.run i) (q25 i) a) q28 q35 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@cap._proof_1 A p (inv (ieval e q23))) _ q36 :);
                                                have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q71) _ (@Transfer.Prog.models_push _ _ _ q22 _ e _ _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _
                                                (@Transfer.Prog.models_push _ _ _ q4 _ A _ _ q29 (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q19) q24)) (Rep.reidx (Rep.reidx q12 q19) q24)) (@Rep.reidx _ q22 _ e q20 q21 q24)) :);
                                                have q73 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q22 _ w _ (fun i i_1 a => q11 (q19.run (q24.run i)) a ∧ ¬q20 (q24.run i) i_1 a) q30 q72 :);
                                                have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q23 _ q25 q73 q26 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (IPred A) w q23) _ q74 :);
                                                (Transfer.tr_eq _ _ (Mask.cap p (inv (ieval e q23))) (ieval w q23) _ _ q37 q75 :) :); have q78 := (@Transfer.tr_all q19.stage I (fun i => q2 (q10.run (q19.run i))) (fun i => Mask.cap p (inv
                                                (ieval e i)) = ieval w i) (fun i i_1 => (fun a => q11 (q19.run i) a ∧ ¬q20 i i_1 a) = fun a => q11 (q19.run i) a ∧ ¬q20 i i_1 a) (Rep.reidx (Rep.reidx q3 q10) q19) q77 :); have q81 := (fun
                                                (q79 : ShelfModel.Sample) => @q0 (q2 (q10.run (q19.run q79))) (q5 (q10.run (q19.run q79))) (q11 (q19.run q79)) (q20 q79) :); (Transfer.doneBase q19.stage _ (Transfer.finish _ _ q78 q81) :) :);
                                                (Transfer.discharge _ _ q22 _ _ q18 q83 :) :); (Transfer.discharge _ _ (IPred A) _ _ q9 q84 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q85 :) :);
                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q87 :)
                                              exact Transfer.doneClose _ _ q89); rename_i qc2 qc1 qc0; clear A I s qc2 blackouts qc1 qc0 e p cover mcard this w; intro I A p e); intros; rfl
  simp only [ew]
  refine s.overlap h w p _ (by (set_option backward.isDefEq.respectTransparency false in
                                let q2 := 1 - b
                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                have q5 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q6 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) b (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                  (Tropic.X.NF.setup q4))))
                                have q7 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q5 q6
                                have q8 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 b (Tropic.Step.one q4)) (Tropic.X.NF.atom q4 b) (Tropic.X.NF.one q4) q7
                                have q9 := @Iff.mp (b ≤ 1) (Tropic.Good q4 true true (Tropic.Op.sub q4 b (Tropic.Step.one q4))) (Tropic.Op.leSub q4 b (Tropic.Step.one q4)) m
                                have q10 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) b (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q11 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4))
                                have q12 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q5 q10 q11
                                have q13 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q8 q9) q12
                                have q14 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) b (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q15 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                                have q16 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q14 q15
                                have q17 := Tropic.X.NF.sub _ (Tropic.Step.one q4) _ q2 _ _ _ (Tropic.Op.subRow q4 (Tropic.Step.one q4) b) (Tropic.X.NF.one q4) (Tropic.X.NF.atom q4 b) q16
                                have q18 := Tropic.Step.prod_sign q4 (hnatCast (hcard I)) q2 (hnatCast (hcard I) * q2) rfl false false (Cash.NSARules.nat_nonneg (hcard I)) (Tropic.X.D.donePos _ _ _ _ q13 q17)
                                have q19 := fun (q1 : ¬0 ≤ hnatCast (hcard I) * q2) => q1 q18
                                exact Classical.byContradiction q19)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                           let q2 : (Hy ℝ) := hnatCast (hcard I)
                                                                           let q3 := 1 - b
                                                                           let q4 := q2 * q3
                                                                           have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                           let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                           let q8 := Tropic.Step.one q7
                                                                           let q12 := Tropic.Op.sub q7 b q8
                                                                           let q13 : (Tropic.Basis q7) := { base := 13, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q8) (Tropic.fork q7 1 (fun h => q4) fun h => q2)) (Tropic.fork q7 3
                                                                             (fun h => q3) (Tropic.fork q7 4 (fun h => q12) fun h => b)) }
                                                                           have q14 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q13 0 q8 13 rfl rfl)
                                                                           have q15 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q14)
                                                                           let q19 := Tropic.Step.two q7
                                                                           have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 q3 _ (Tropic.spot_intro q7 q13 3 q3 13 rfl rfl) b _
                                                                             (@Tropic.spot_intro q7 q13 5 b 13 rfl rfl) q8 _ (Tropic.spot_intro q7 q13 0 q8 13 rfl rfl) (@Tropic.Op.subRow q7 q8 b))) _ (@Tropic.Lin.rzNeg q7 q13 _
                                                                             (@Tropic.Lin.radd q7 q13 q12 _ (Tropic.spot_intro q7 q13 4 q12 13 rfl rfl) q8 _ (Tropic.spot_intro q7 q13 0 q8 13 rfl rfl) b _
                                                                             (@Tropic.spot_intro q7 q13 5 b 13 rfl rfl) (@Tropic.Op.subRow q7 b q8)))
                                                                           have q31 := Tropic.Lin.ofGood _ _ true q12 false _ _ (Tropic.spot_intro q7 q13 5 b 13 rfl rfl) z
                                                                           have q43 := Tropic.checked q7 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
                                                                             (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                             (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))))) 13 rfl rfl
                                                                           have q45 := fun (q1 : ¬Scale.Mod G q4) => have q10 := (fun (q5 : Tropic.Good q7 false false q2) => Tropic.Step.cmp_z q7 (Scale.v G) q4 q8 q1
                                                                             (Tropic.Step.prod_left q7 q2 q3 q4 rfl q5) :); have q11 := (Tropic.Step.cmp_link q7 (Scale.v G) q2 q8 mcard q10 :); have q16 := (Tropic.Mag.plus _ _ _ _ q15 _
                                                                             (@Tropic.Mag.ofUnit q7 q13 _ _ (@Tropic.Mag.ofMul q7 q13 q2 _ (@Tropic.spot_intro q7 q13 2 q2 13 rfl rfl) q3 _ (@Tropic.spot_intro q7 q13 3 q3 13 rfl rfl) q4 _
                                                                             (@Tropic.spot_intro q7 q13 1 q4 13 rfl rfl) rfl (@Tropic.Step.cmp_z q7 _ q4 q8 q1))) :); have q17 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                             (Tropic.spot_intro q7 q13 2 q2 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 0 q8 13 rfl rfl) mcard q10 (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q25 := (fun
                                                                             (q23 : Tropic.Good q7 false false q3) => Tropic.Step.cmp_z q7 (Scale.v G) q4 q8 q1 (Tropic.Step.prod_right q7 q2 q3 q4 rfl q23) :); have q27 := (fun
                                                                             (q18 : ¬Tropic.Cmp q7 q19 q3 q12) => have q21 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q13 4 q12 13 rfl rfl) q18 :);
                                                                             have q22 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q3 _ q20) (Tropic.Pack.spot (Nat.pow 13 4)) q21 :); (Tropic.Lin.finish q7 q13 false q3 true
                                                                             (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q7 q13 3 q3 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.swap
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))))
                                                                             (Tropic.Pack.spot (Nat.pow 13 4))) q22 0 (@Tropic.checked q7 q13 _ 13 rfl rfl) q25 :) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                             (Tropic.spot_intro q7 q13 3 q3 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 4 q12 13 rfl rfl) (Classical.byContradiction q27) q25 (Tropic.Mag.twoMark q7
                                                                             (Scale.v G)) :); have q37 := (fun (q34 : Tropic.Good q7 true false q12) => have q35 := (Tropic.Step.sign_zero _ _ q34 (@Iff.mp _ _
                                                                             (@Tropic.Op.leSub q7 b q8) m) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) q25 q35 :) :); have q39 := (fun
                                                                             (q29 : ¬Tropic.Cmp q7 q19 q12 q8) => have q30 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q13 0 q8 13 rfl rfl) q29 :);
                                                                             have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q30 (Tropic.Pack.spot (Nat.pow 13 5)) q31 :);
                                                                             have q33 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q13 _ q12 _ (@Tropic.Lin.radd q7 q13 q12 _ (Tropic.spot_intro q7 q13 4 q12 13 rfl rfl) q8 _
                                                                             (Tropic.spot_intro q7 q13 0 q8 13 rfl rfl) b _ (@Tropic.spot_intro q7 q13 5 b 13 rfl rfl) (@Tropic.Op.subRow q7 b q8))) _ q32 :);
                                                                             (Tropic.Lin.finish q7 q13 true q12 false (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.spot_intro q7 q13 4 q12 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus
                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.spot (Nat.pow 13 5)))) q33 0 (@Tropic.checked q7 q13 _ 13 rfl rfl) q37 :) :);
                                                                             have q40 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) q25 :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                             (Tropic.spot_intro q7 q13 4 q12 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 0 q8 13 rfl rfl) (Classical.byContradiction q39) q40 (Tropic.Mag.twoMark q7
                                                                             (Scale.v G)) :); have q42 := (Tropic.Mag.plus _ _ _ _ q17 _ (Tropic.Mag.plus _ _ _ _ q28 _ q41) :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                             (Tropic.spot_intro q7 q13 0 q8 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 1 q4 13 rfl rfl) q1 q11 _ (Tropic.Mag.plus _ _ _ _ q16 _ q42) q43 :);
                                                                             (Tropic.Mag.finish _ _ q44 :)
                                                                           exact Classical.byContradiction q45)) fun a => ?_
  have n := (inferInstance : Nonempty I)
  split_ifs with ha
  · specialize cover a ha
    (suffices q0 : ∀ (b : ℝ) {I A : Type} (e : I → A → Prop) (a : A), b ≤ Nat.cast (Nat.card { d // e d a }) / Nat.cast (Nat.card I) → ∀ (p : A → Prop), p a → Finite I → Nonempty I → Nat.cast ((fun a =>
       Nat.card { i // (fun x => True) i ∧ (fun i a => p a ∧ ¬e i a) i a }) a) ≤ Nat.cast (Nat.card I) * (1 - b) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed ℝ
        let q7 := GermKit.U.standard Type
        let q12 := fixed Prop
        let q20 := Arr I (IPred A)
        let q57 := ieval (count w fullP) a
        let q86 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty A) I
        have q94 := fun (q60 : ShelfModel.Stage) => have q92 := (fun (q61 : ShelfModel.Sample → Type) (q62 : NSA.Rep q60 I q61) => have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ I _ q61
          (@Transfer.Prog.models_empty q60) q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q12 _ (fun i => Prop) q63 (@Transfer.tr_std q60 Type Prop) :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q64 :); have q91 := (fun (q66 : Reidx q60) (q67 : (i : ShelfModel.Sample) → q61 (q66.run i) → Prop) (q68 : NSA.Rep q66.stage (I := IPred I) (α := fun (i : ShelfModel.Sample) => q61
          (q66.run i) → Prop) fullP q67) => have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ I _ (fun i => q61 (q66.run i)) (@Transfer.Prog.models_empty q66.stage) (Rep.reidx q62 q66) :); have q89 := (fun
          (q69 : ShelfModel.Sample → Type) (q70 : NSA.Rep q66.stage A q69) => have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ A _ q69 (@Transfer.Prog.models_empty q66.stage) q70 :); have q73 := (Transfer.Prog.models_push _
          (fun ρ => Type) q7 _ q12 _ (fun i => Prop) q72 (@Transfer.tr_std q66.stage Type Prop) :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _
          (IPred A) _ (fun i => q69 i → Prop) q71 q74 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q75 :); have q88 := (fun (q77 : Reidx q66.stage) (q78 : (i : ShelfModel.Sample) → q61 (q66.run (q77.run i)) → q69
          (q77.run i) → Prop) (q79 : NSA.Rep q77.stage w q78) => have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ A _ (fun i => q69 (q77.run i)) (@Transfer.Prog.models_empty q77.stage) (Rep.reidx q70 q77) :);
          have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ I _ (fun i => q61 (q66.run (q77.run i))) q80 (Rep.reidx (Rep.reidx q62 q66) q77) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ fullP _
          (fun i => q67 (q77.run i)) q81 (Rep.reidx q68 q77) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → Prop) q20 _ w _ q78 q82 q79 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed ℕ) _
          (fun i => ℕ) q80 (@Transfer.tr_std q77.stage Type ℕ) :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q84 :); have q87 := (@Transfer.Prog.fits q77.stage
          ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → ρ.1.1.2 → Prop)) (fun ρ => ρ.1.1.1.2 → ℕ) (fun ρ a => Nat.card { i // ρ.1.2 i ∧ ρ.2 i a }) (Transfer.Prog.push
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → ρ.1.1.2 → Prop) q20 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → Prop) (IPred I) q86 fullP) w) (Arr A (fixed ℕ)) (fun i =>
          ⟨⟨⟨⟨PUnit.unit, q69 (q77.run i)⟩, q61 (q66.run (q77.run i))⟩, q67 (q77.run i)⟩, q78 i⟩) q83 q85 :); (Transfer.doneBase q77.stage _ q87 :) :); (Transfer.discharge _ _ q20 _ _ q76 q88 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q66.stage (Type 1) Type) q89 :) :); (Transfer.discharge _ _ (IPred I) _ _ q65 q91 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q60 (Type 1) Type) q92 :)
        have q131 := fun (q98 : ShelfModel.Stage) => have q129 := (fun (q99 : ShelfModel.Sample → Type) (q100 : NSA.Rep q98 A q99) => have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ A _ q99
          (@Transfer.Prog.models_empty q98) q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q12 _ (fun i => Prop) q101 (@Transfer.tr_std q98 Type Prop) :); have q103 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q102 :); have q128 := (fun (q104 : Reidx q98) (q105 : (i : ShelfModel.Sample) → q99 (q104.run i) → Prop) (q106 : NSA.Rep q104.stage p q105) => have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ A _
          (fun i => q99 (q104.run i)) (@Transfer.Prog.models_empty q104.stage) (Rep.reidx q100 q104) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q12 _ (fun i => Prop) q110 (@Transfer.tr_std q104.stage Type Prop) :);
          have q112 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q111 :); have q126 := (fun (q107 : ShelfModel.Sample → Type) (q108 : NSA.Rep q104.stage I q107) => have q109 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q7 _ I _ q107 (@Transfer.Prog.models_empty q104.stage) q108 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (IPred A) _ (fun i => q99 (q104.run i) → Prop) q109 q112 :);
          have q114 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q113 :); have q125 := (fun (q115 : Reidx q104.stage) (q116 : (i : ShelfModel.Sample) → q107 (q115.run i) → q99 (q104.run (q115.run i)) → Prop)
          (q117 : NSA.Rep q115.stage e q116) => have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ I _ (fun i => q107 (q115.run i)) (@Transfer.Prog.models_empty q115.stage) (Rep.reidx q108 q115) :);
          have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ A _ (fun i => q99 (q104.run (q115.run i))) q118 (Rep.reidx (Rep.reidx q100 q104) q115) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop)
          (IPred A) _ p _ (fun i => q105 (q115.run i)) q119 (Rep.reidx q106 q115) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2 → Prop) q20 _ e _ q116 q120 q117 :); have q122 := (Transfer.Prog.models_push _
          (fun ρ => Type) q7 _ (IPred A) _ (fun i => q99 (q104.run (q115.run i)) → Prop) q118 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q7 _ q12 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q7 _ A _ _
          (@Transfer.Prog.models_empty q115.stage) (Rep.reidx (Rep.reidx q100 q104) q115)) (@Transfer.tr_std _ Type Prop))) :); have q123 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q122 :);
          have q124 := (@Transfer.Prog.fits q115.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) × (ρ.1.1.2 → ρ.1.2 → Prop)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2 → Prop) (fun ρ i a => ρ.1.2 a ∧ ¬ρ.2 i a) (Transfer.Prog.push
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.1.2 → ρ.1.2 → Prop) q20 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → Prop) (IPred A) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty I) A) p) e) q20 (fun i => ⟨⟨⟨⟨PUnit.unit, q107 (q115.run i)⟩, q99 (q104.run (q115.run i))⟩, q105
          (q115.run i)⟩, q116 i⟩) q121 q123 :); (Transfer.doneBase q115.stage _ q124 :) :); (Transfer.discharge _ _ q20 _ _ q114 q125 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q104.stage (Type 1) Type) q126 :) :);
          (Transfer.discharge _ _ (IPred A) _ _ q103 q128 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q98 (Type 1) Type) q129 :)
        have q147 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast (hcard I)) (1 - b)
        have q179 := fun (q1 : ShelfModel.Stage) => have q177 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : NSA.Rep q1 b q2) => have q175 := (fun (q5 : ShelfModel.Sample → Type) (q6 : NSA.Rep q1 I q5) =>
          have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ I _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q173 := (fun (q8 : ShelfModel.Sample → Type) (q9 : NSA.Rep q1 A q8) => have q11 := (Transfer.Prog.models_push _
          (fun ρ => Type) q7 _ A _ q8 (@Transfer.Prog.models_empty q1) q9 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q12 _ (fun i => Prop) q11 (@Transfer.tr_std q1 Type Prop) :);
          have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (IPred A) _ (fun i => q8 i → Prop) q10 q14 :); have q16 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q172 := (fun (q17 : Reidx q1) (q18 : (i : ShelfModel.Sample) → q5 (q17.run i) → q8 (q17.run i) → Prop) (q19 : NSA.Rep q17.stage e q18) => have q170 := (fun (q21 : Reidx q17.stage)
          (q22 : (i : ShelfModel.Sample) → q8 (q17.run (q21.run i))) (q23 : NSA.Rep q21.stage a q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ b _ (fun i => q2 (q17.run (q21.run i)))
          (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx q3 q17) q21) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ I _ (fun i => q5 (q17.run (q21.run i))) (@Transfer.Prog.models_empty q21.stage)
          (Rep.reidx (Rep.reidx q6 q17) q21) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ A _ (fun i => q8 (q17.run (q21.run i))) q25 (Rep.reidx (Rep.reidx q9 q17) q21) :); have q27 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.2 → ρ.2 → Prop) q20 _ e _ (fun i => q18 (q21.run i)) q26 (@Rep.reidx _ q20 _ e q18 q19 q21) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ a _ q22 q27 q23 :);
          have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@Rig.freq._proof_1 I A e a) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Rig.freq e a) _ (fun i => Nat.cast
          (Nat.card { d // q18 (q21.run i) d (q22 i) }) / Nat.cast (Nat.card (q5 (q17.run (q21.run i))))) q24 q29 :); have q31 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q30 :); have q169 := (fun (q32 : Reidx q21.stage)
          (q33 : ∀ (i : ShelfModel.Sample), q2 (q17.run (q21.run (q32.run i))) ≤ Nat.cast (Nat.card { d // q18 (q21.run (q32.run i)) d (q22 (q32.run i)) }) / Nat.cast (Nat.card (q5 (q17.run (q21.run (q32.run i)))))) =>
          have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ A _ (fun i => q8 (q17.run (q21.run (q32.run i)))) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx (Rep.reidx q9 q17) q21) q32) :);
          have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q12 _ (fun i => Prop) q34 (@Transfer.tr_std q32.stage Type Prop) :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q168 := (fun
          (q37 : Reidx q32.stage) (q38 : (i : ShelfModel.Sample) → q8 (q17.run (q21.run (q32.run (q37.run i)))) → Prop) (q39 : NSA.Rep q37.stage p q38) => have q40 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q17) q21) q32) q37 :);
          have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ A _ (fun i => q8 (q17.run (q21.run (q32.run (q37.run i))))) (@Transfer.Prog.models_empty q37.stage) q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q7 _ q12 _ (fun i => Prop) q41 (@Transfer.tr_std q37.stage Type Prop) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr A q12) _ p _ q38 q42 q39 :); have q44 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) A _ a _ (fun i => q22 (q32.run (q37.run i))) q43 (Rep.reidx (Rep.reidx q23 q32) q37) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A q12 p a) _ q44 :); have q46 := (Transfer.Prog.models_push _
          (fun ρ => Prop) q12 _ (ieval p a) _ (fun i => q38 i (q22 (q32.run (q37.run i)))) (@Transfer.Prog.models_empty q37.stage) q45 :); have q47 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q46 :); have q167 := (fun
          (q48 : Reidx q37.stage) (q49 : ∀ (i : ShelfModel.Sample), q38 (q48.run i) (q22 (q32.run (q37.run (q48.run i))))) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ I _ (fun i => q5 (q17.run (q21.run (q32.run (q37.run
          (q48.run i)))))) (@Transfer.Prog.models_empty q48.stage) (@Rep.reidx _ q7 _ I _ (@Rep.reidx _ q7 _ I _ (@Rep.reidx _ q7 _ I _ (Rep.reidx (Rep.reidx q6 q17) q21) q32) q37) q48) :); have q51 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          Finite ρ.2) _ _ q50 :); have q136 := (Rep.reidx (@Rep.reidx _ q20 _ e _ (@Rep.reidx _ q20 _ e _ (@Rep.reidx _ q20 _ e q18 q19 q21) q32) q37) q48 :); have q165 := (fun (q52 : Reidx q48.stage)
          (q53 : ∀ (i : ShelfModel.Sample), Finite (q5 (q17.run (q21.run (q32.run (q37.run (q48.run (q52.run i)))))))) => have q54 := (Rep.reidx (@Rep.reidx _ q7 _ I _ (@Rep.reidx _ q7 _ I _ (@Rep.reidx _ q7 _ I _ (Rep.reidx
          (Rep.reidx q6 q17) q21) q32) q37) q48) q52 :); have q153 := (Rep.reidx (@Rep.reidx _ q4 _ b _ (@Rep.reidx _ q4 _ b _ (@Rep.reidx _ q4 _ b _ (Rep.reidx (Rep.reidx q3 q17) q21) q32) q37) q48) q52 :); have q163 := (fun
          (q55 : Reidx q52.stage) (q56 : ∀ (i : ShelfModel.Sample), Nonempty (q5 (q17.run (q21.run (q32.run (q37.run (q48.run (q52.run (q55.run i))))))))) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ A _ (fun i => q8
          (q17.run (q21.run (q32.run (q37.run (q48.run (q52.run (q55.run i)))))))) (@Transfer.Prog.models_empty q55.stage) (@Rep.reidx _ q7 _ A _ (@Rep.reidx _ q7 _ A _ (@Rep.reidx _ q7 _ A _ q40 q48) q52) q55) :);
          have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed ℕ) _ (fun i => ℕ) q58 (@Transfer.tr_std q55.stage Type ℕ) :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@fullP._proof_1 I) _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ q7 _ I _ _ (@Transfer.Prog.models_empty q55.stage) (@Rep.reidx _ q7 _ I _ q54 q55)) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ I _ (fun i => q5 (q17.run (q21.run (q32.run (q37.run (q48.run
          (q52.run (q55.run i)))))))) q58 (@Rep.reidx _ q7 _ I _ q54 q55) :); have q97 := (@Transfer.Prog.models_push q55.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → Prop) (IPred I) q86 fullP (fun i => ⟨⟨PUnit.unit, q8
          (q17.run (q21.run (q32.run (q37.run (q48.run (q52.run (q55.run i)))))))⟩, q5 (q17.run (q21.run (q32.run (q37.run (q48.run (q52.run (q55.run i)))))))⟩) (fun i x => True) q96 q95 :); have q132 := (Transfer.Prog.models_push _
          (fun ρ => Type) q7 _ I _ (fun i => q5 (q17.run (q21.run (q32.run (q37.run (q48.run (q52.run (q55.run i)))))))) (@Transfer.Prog.models_empty q55.stage) (@Rep.reidx _ q7 _ I _ q54 q55) :); have q133 := (Rep.reidx
          (@Rep.reidx _ q7 _ A _ (@Rep.reidx _ q7 _ A _ q40 q48) q52) q55 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ A _ (fun i => q8 (q17.run (q21.run (q32.run (q37.run (q48.run (q52.run
          (q55.run i)))))))) q132 q133 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred A) _ p _ (fun i => q38 (q48.run (q52.run (q55.run i)))) q134 (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _
          (@Rep.reidx _ _ _ p q38 q39 q48) q52) q55) :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2 → Prop) q20 _ e _ (fun i => q18 (q21.run (q32.run (q37.run (q48.run (q52.run (q55.run i))))))) q135 (Rep.reidx
          (Rep.reidx q136 q52) q55) :); have q138 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q131) _ q137 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → Prop) q20 _ w _ (fun i i_1 a => q38
          (q48.run (q52.run (q55.run i))) a ∧ ¬q18 (q21.run (q32.run (q37.run (q48.run (q52.run (q55.run i)))))) i_1 a) q97 q138 :); have q140 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q94) _ q139 :);
          have q141 := (@Transfer.Prog.models_push q55.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty A) (fixed ℕ)) (count w fullP) (fun i => ⟨⟨PUnit.unit, q8 (q17.run (q21.run (q32.run (q37.run (q48.run (q52.run (q55.run i)))))))⟩, ℕ⟩) (fun i a =>
          Nat.card { i_1 // True ∧ q38 (q48.run (q52.run (q55.run i))) a ∧ ¬q18 (q21.run (q32.run (q37.run (q48.run (q52.run (q55.run i)))))) i_1 a }) q59 q140 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _
          (fun i => q22 (q32.run (q37.run (q48.run (q52.run (q55.run i)))))) q141 (@Rep.reidx _ A _ a _ (@Rep.reidx _ A _ a _ (@Rep.reidx _ A _ a _ (Rep.reidx (Rep.reidx q23 q32) q37) q48) q52) q55) :);
          have q143 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed ℕ) (count w fullP) a) _ q142 :); have q144 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q57 _ (fun i =>
          Nat.card { i_1 // True ∧ q38 (q48.run (q52.run (q55.run i))) (q22 (q32.run (q37.run (q48.run (q52.run (q55.run i)))))) ∧ ¬q18 (q21.run (q32.run (q37.run (q48.run (q52.run (q55.run i)))))) i_1 (q22 (q32.run (q37.run (q48.run
          (q52.run (q55.run i)))))) }) (@Transfer.Prog.models_empty q55.stage) q143 :); have q145 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q57) _ q144 :); have q146 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q4 _ (hnatCast q57) _ (fun i => Nat.cast (Nat.card { i_1 // True ∧ q38 (q48.run (q52.run (q55.run i))) (q22 (q32.run (q37.run (q48.run (q52.run (q55.run i)))))) ∧ ¬q18 (q21.run (q32.run (q37.run (q48.run (q52.run
                                                                              (q55.run i)))))) i_1 (q22 (q32.run (q37.run (q48.run (q52.run (q55.run i)))))) })) (@Transfer.Prog.models_empty q55.stage) q145 :);
          have q148 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q132 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard I) _ (fun i => Nat.card (q5 (q17.run (q21.run (q32.run (q37.run (q48.run
          (q52.run (q55.run i))))))))) (@Transfer.Prog.models_empty q55.stage) q148 :); have q150 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard I)) _ q149 :); have q151 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q4 _ (hnatCast (hcard I)) _ (fun i => Nat.cast (Nat.card (q5 (q17.run (q21.run (q32.run (q37.run (q48.run (q52.run (q55.run i)))))))))) (@Transfer.Prog.models_empty q55.stage) q150 :);
          have q152 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q55.stage) (@Transfer.tr_std q55.stage ℝ 1) :); have q154 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ b _ (fun i => q2
          (q17.run (q21.run (q32.run (q37.run (q48.run (q52.run (q55.run i)))))))) q152 (Rep.reidx q153 q55) :); have q155 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub 1 b) _ q154 :);
          have q156 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (1 - b) _ (fun i => 1 - q2 (q17.run (q21.run (q32.run (q37.run (q48.run (q52.run (q55.run i)))))))) q151 q155 :); have q157 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q4 _ (hnatCast (hcard I) * (1 - b)) _ (fun i => Nat.cast (Nat.card (q5 (q17.run (q21.run (q32.run (q37.run (q48.run (q52.run (q55.run i))))))))) * (1 - q2 (q17.run (q21.run (q32.run (q37.run (q48.run (q52.run
          (q55.run i))))))))) q146 (Transfer.Prog.rep_read _ _ _ _ _ q147 _ q156) :); have q158 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q157 :); have q161 := (fun (q159 : ShelfModel.Sample) => q0 _ _ _ (q33 (q37.run
          (q48.run (q52.run (q55.run q159))))) _ (q49 (q52.run (q55.run q159))) (q53 (q55.run q159)) (q56 q159) :); (Transfer.doneBase q55.stage _ (Transfer.finish _ _ q158 q161) :) :); (Transfer.dischargeProof _ _ _ n _
          (Transfer.tr_nonempty _ _ q54) q163 :) :); (Transfer.dischargeProof _ _ _ this _ (Transfer.tr_fact (IsHFinite I) _ q51) q165 :) :); (Transfer.dischargeProof _ _ _ ha _ q47 q167 :) :); (Transfer.discharge _ _
          (IPred A) _ _ q36 q168 :) :); (Transfer.dischargeProof _ _ _ cover _ q31 q169 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q9 q17) q170 :) :); (Transfer.discharge _ _ q20 _ _ q16 q172 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q1 (Type 1) Type) q173 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q175 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q177 :)
        exact Transfer.doneClose _ _ q179); rename_i qc2 qc1 qc0; clear A I s qc2 blackouts qc1 qc0 e p b z m mcard this w ew a cover n ha; intro b I A e a cover p ha this n)
    let := Fintype.ofFinite I
    rw [le_div_iff₀ (by exact_mod_cast Nat.card_pos (α:=I))] at cover
    simp [ha,Fintype.card_subtype_compl] at *
    rw [Nat.cast_sub (Fintype.card_subtype_le _)]
    linarith
  · (suffices q0 : ∀ {x26 : Type}, ∀ (x27 : x26 → Prop), ∀ (x28 : x26), (¬x27 x28) → ∀ {x30 : Type}, ∀ (x31 : x30 → x26 → Prop), @LE.le ℝ _ (Nat.cast ((fun a =>
       Nat.card { i // (fun x => True) i ∧ (fun i a => x27 a ∧ ¬x31 i a) i a }) x28)) 0 from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard Type
        let q6 := fixed Prop
        let q35 := Arr I (IPred A)
        let q36 := ieval (count w fullP) a
        let q63 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) I
        have q71 := fun (q37 : ShelfModel.Stage) => have q69 := (fun (q38 : ShelfModel.Sample → Type) (q39 : NSA.Rep q37 I q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q38
          (@Transfer.Prog.models_empty q37) q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => Prop) q40 (@Transfer.tr_std q37 Type Prop) :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q41 :); have q68 := (fun (q43 : Reidx q37) (q44 : (i : ShelfModel.Sample) → q38 (q43.run i) → Prop) (q45 : NSA.Rep q43.stage (I := IPred I) (α := fun (i : ShelfModel.Sample) => q38
          (q43.run i) → Prop) fullP q44) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q38 (q43.run i)) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx q39 q43) :); have q66 := (fun
          (q46 : ShelfModel.Sample → Type) (q47 : NSA.Rep q43.stage A q46) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q46 (@Transfer.Prog.models_empty q43.stage) q47 :); have q50 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ q6 _ (fun i => Prop) q49 (@Transfer.tr_std q43.stage Type Prop) :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
          (IPred A) _ (fun i => q46 i → Prop) q48 q51 :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q52 :); have q65 := (fun (q54 : Reidx q43.stage) (q55 : (i : ShelfModel.Sample) → q38 (q43.run (q54.run i)) → q46
          (q54.run i) → Prop) (q56 : NSA.Rep q54.stage w q55) => have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q46 (q54.run i)) (@Transfer.Prog.models_empty q54.stage) (Rep.reidx q47 q54) :);
          have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q38 (q43.run (q54.run i))) q57 (Rep.reidx (Rep.reidx q39 q43) q54) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ fullP _
          (fun i => q44 (q54.run i)) q58 (Rep.reidx q45 q54) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → Prop) q35 _ w _ q55 q59 q56 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _
          (fun i => ℕ) q57 (@Transfer.tr_std q54.stage Type ℕ) :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q61 :); have q64 := (@Transfer.Prog.fits q54.stage
          ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → ρ.1.1.2 → Prop)) (fun ρ => ρ.1.1.1.2 → ℕ) (fun ρ a => Nat.card { i // ρ.1.2 i ∧ ρ.2 i a }) (Transfer.Prog.push
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → ρ.1.1.2 → Prop) q35 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → Prop) (IPred I) q63 fullP) w) (Arr A (fixed ℕ)) (fun i =>
          ⟨⟨⟨⟨PUnit.unit, q46 (q54.run i)⟩, q38 (q43.run (q54.run i))⟩, q44 (q54.run i)⟩, q55 i⟩) q60 q62 :); (Transfer.doneBase q54.stage _ q64 :) :); (Transfer.discharge _ _ q35 _ _ q53 q65 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q43.stage (Type 1) Type) q66 :) :); (Transfer.discharge _ _ (IPred I) _ _ q42 q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q37 (Type 1) Type) q69 :)
        have q111 := fun (q78 : ShelfModel.Stage) => have q109 := (fun (q79 : ShelfModel.Sample → Type) (q80 : NSA.Rep q78 A q79) => have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q79
          (@Transfer.Prog.models_empty q78) q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => Prop) q81 (@Transfer.tr_std q78 Type Prop) :); have q83 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q82 :); have q108 := (fun (q84 : Reidx q78) (q85 : (i : ShelfModel.Sample) → q79 (q84.run i) → Prop) (q86 : NSA.Rep q84.stage p q85) => have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i =>
          q79 (q84.run i)) (@Transfer.Prog.models_empty q84.stage) (Rep.reidx q80 q84) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => Prop) q90 (@Transfer.tr_std q84.stage Type Prop) :);
          have q92 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q91 :); have q106 := (fun (q87 : ShelfModel.Sample → Type) (q88 : NSA.Rep q84.stage I q87) => have q89 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ I _ q87 (@Transfer.Prog.models_empty q84.stage) q88 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (IPred A) _ (fun i => q79 (q84.run i) → Prop) q89 q92 :); have q94 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 → ρ.2) _ _ q93 :); have q105 := (fun (q95 : Reidx q84.stage) (q96 : (i : ShelfModel.Sample) → q87 (q95.run i) → q79 (q84.run (q95.run i)) → Prop) (q97 : NSA.Rep q95.stage e q96) =>
          have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q87 (q95.run i)) (@Transfer.Prog.models_empty q95.stage) (Rep.reidx q88 q95) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _
          (fun i => q79 (q84.run (q95.run i))) q98 (Rep.reidx (Rep.reidx q80 q84) q95) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred A) _ p _ (fun i => q85 (q95.run i)) q99 (Rep.reidx q86 q95) :);
          have q101 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2 → Prop) q35 _ e _ q96 q100 q97 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (IPred A) _ (fun i => q79 (q84.run (q95.run i)) → Prop) q98
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q6 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ A _ _ (@Transfer.Prog.models_empty q95.stage) (Rep.reidx (Rep.reidx q80 q84) q95))
          (@Transfer.tr_std _ Type Prop))) :); have q103 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q102 :); have q104 := (@Transfer.Prog.fits q95.stage
          ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) × (ρ.1.1.2 → ρ.1.2 → Prop)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2 → Prop) (fun ρ i a => ρ.1.2 a ∧ ¬ρ.2 i a) (Transfer.Prog.push
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.1.2 → ρ.1.2 → Prop) q35 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → Prop) (IPred A) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) A) p) e) q35 (fun i => ⟨⟨⟨⟨PUnit.unit, q87 (q95.run i)⟩, q79 (q84.run (q95.run i))⟩, q85
          (q95.run i)⟩, q96 i⟩) q101 q103 :); (Transfer.doneBase q95.stage _ q104 :) :); (Transfer.discharge _ _ q35 _ _ q94 q105 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q84.stage (Type 1) Type) q106 :) :);
          (Transfer.discharge _ _ (IPred A) _ _ q83 q108 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q78 (Type 1) Type) q109 :)
        have q142 := fun (q1 : ShelfModel.Stage) => have q140 := (fun (q2 : ShelfModel.Sample → Type) (q3 : NSA.Rep q1 A q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => Prop) q5 (@Transfer.tr_std q1 Type Prop) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q139 := (fun (q9 : Reidx q1)
          (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → Prop) (q11 : NSA.Rep q9.stage p q10) => have q137 := (fun (q12 : Reidx q9.stage) (q13 : (i : ShelfModel.Sample) → q2 (q9.run (q12.run i))) (q14 : NSA.Rep q12.stage a q13) =>
          have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q9.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q9) q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ q6 _ (fun i => Prop) q15 (@Transfer.tr_std q12.stage Type Prop) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr A q6) _ p _ (fun i => q10 (q12.run i)) q16 (Rep.reidx q11 q12) :);
          have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ q13 q17 q14 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A q6 p a) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Prop) q6 _
          (ieval p a) _ (fun i => q10 (q12.run i) (q13 i)) (@Transfer.Prog.models_empty q12.stage) q19 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q20 :); have q135 := (fun (q22 : Reidx q12.stage)
          (q23 : ∀ (i : ShelfModel.Sample), ¬q10 (q12.run (q22.run i)) (q13 (q22.run i))) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q9.run (q12.run (q22.run i))))
          (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q12) q22) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => Prop) q27 (@Transfer.tr_std q22.stage Type Prop) :);
          have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q28 :); have q133 := (fun (q24 : ShelfModel.Sample → Type) (q25 : NSA.Rep q22.stage I q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ I _ q24 (@Transfer.Prog.models_empty q22.stage) q25 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (IPred A) _ (fun i => q2 (q9.run (q12.run (q22.run i))) → Prop) q26 q29 :);
          have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q132 := (fun (q32 : Reidx q22.stage) (q33 : (i : ShelfModel.Sample) → q24 (q32.run i) → q2 (q9.run (q12.run (q22.run (q32.run i)))) → Prop)
          (q34 : NSA.Rep q32.stage e q33) => have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q24 (q32.run i)) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx q25 q32) :);
          have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (@fullP._proof_1 I) _ q72 :); have q74 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q12) q22) q32 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _
          (fun i => q2 (q9.run (q12.run (q22.run (q32.run i))))) (@Transfer.Prog.models_empty q32.stage) q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q24 (q32.run i)) q75 (Rep.reidx q25 q32) :);
          have q77 := (@Transfer.Prog.models_push q32.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → Prop) (IPred I) q63 fullP (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q12.run (q22.run (q32.run i))))⟩, q24 (q32.run i)⟩) (fun i x =>
          True) q76 q73 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q9.run (q12.run (q22.run (q32.run i))))) q72 q74 :); have q113 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q12) q22) q32 :);
          have q114 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred A) _ p _ (fun i => q10 (q12.run (q22.run (q32.run i)))) q112 q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2 → ρ.1.2 → Prop) q35 _ e _ q33 q114 q34 :); have q116 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q111) _ q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → Prop) q35 _ w _
          (fun i i_1 a => q10 (q12.run (q22.run (q32.run i))) a ∧ ¬q33 i i_1 a) q77 q116 :); have q118 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q71) _ q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q75 (@Transfer.tr_std q32.stage Type ℕ) :); have q120 := (@Transfer.Prog.models_push q32.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A (fixed ℕ)) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) (fixed ℕ)) (count w fullP) (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q12.run (q22.run (q32.run i))))⟩, ℕ⟩) (fun i a =>
          Nat.card { i_1 // True ∧ q10 (q12.run (q22.run (q32.run i))) a ∧ ¬q33 i i_1 a }) q119 q118 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ (fun i => q13 (q22.run (q32.run i))) q120 (Rep.reidx
          (Rep.reidx q14 q22) q32) :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed ℕ) (count w fullP) a) _ q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q36 _ (fun i =>
          Nat.card { i_1 // True ∧ q10 (q12.run (q22.run (q32.run i))) (q13 (q22.run (q32.run i))) ∧ ¬q33 i i_1 (q13 (q22.run (q32.run i))) }) (@Transfer.Prog.models_empty q32.stage) q122 :); have q124 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast q36) _ q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q36) _ (fun i => Nat.cast
          (Nat.card { i_1 // True ∧ q10 (q12.run (q22.run (q32.run i))) (q13 (q22.run (q32.run i))) ∧ ¬q33 i i_1 (q13 (q22.run (q32.run i))) })) (@Transfer.Prog.models_empty q32.stage) q124 :); have q126 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q125 (@Transfer.tr_std q32.stage ℝ 0) :); have q127 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q126 :); have q130 := (fun (q128 : ShelfModel.Sample) => @q0 _ _ _ (q23
          (q32.run q128)) (q24 (q32.run q128)) (q33 q128) :); (Transfer.doneBase q32.stage _ (Transfer.finish _ _ q127 q130) :) :); (Transfer.discharge _ _ q35 _ _ q31 q132 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q22.stage (Type 1) Type) q133 :) :); (Transfer.dischargeProof _ _ _ ha _ (Transfer.tr_not (a ∈ p) _ q21) q135 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q9) q137 :) :); (Transfer.discharge _ _
          (IPred A) _ _ q8 q139 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q140 :)
        exact Transfer.doneClose _ _ q142); rename_i qc2 qc1 qc0; clear A I s qc2 blackouts qc1 qc0 e p cover mcard this w ew a n ha; intro A p a ha I e); simp [ha]

end Screen
end OAI.NumberTheory.EllipticRank.SAM
