-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Chords

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open Keys Hom Convolution
open scoped Clock
variable {X Z : C.Obj} {I D : NSA.Obj.{0}} {c : Clock G}
variable {m : ℕˢ}

/-- Add phase depending on column, universal in the number of columns. -/
def tremolo (M : Choir I D m) (z : c.Time) : Choir I D m :=
  Transfer.Prog.read ((_ : (ρ : (_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (delta% (delta% (delta% ρ.1).1).2) → ℕ → (delta% (delta% ρ.1).2) × (((delta% ρ.2) → ℝ) → ℤ))) × ℕ) × Fin (delta% ρ.2)) × ℕ) (fun ρ => Fin
    (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2) → ℕ → (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) × (((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → ℝ) → ℤ))
    (fun ρ i j => ((delta% ((delta% (delta% (delta% (delta% ρ.1).1).1).2) i j).1), fun y => (delta% ((delta% (delta% (delta% (delta% ρ.1).1).1).2) i j).2) y + Nat.cast (delta% (delta% ρ.1).2).val * Nat.cast ((delta% ρ.2) - (j + 1))))
    (Transfer.Prog.push ((ρ : (_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (delta% (delta% (delta% ρ.1).1).2) → ℕ → (delta% (delta% ρ.1).2) × (((delta% ρ.2) → ℝ) → ℤ))) × ℕ) × Fin (delta% ρ.2)) (fun ρ => ℕ) (fixed ℕ)
    (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (delta% (delta% (delta% ρ.1).1).2) → ℕ → (delta% (delta% ρ.1).2) × (((delta% ρ.2) → ℝ) → ℤ))) × ℕ) (fun ρ => Fin (delta% ρ.2)) (Clock.Time c)
    (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (delta% (delta% (delta% ρ.1).1).2) → ℕ → (delta% (delta% ρ.1).2) × (((delta% ρ.2) → ℝ) → ℤ))) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
    ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) (fun ρ => Fin (delta% (delta% (delta% ρ.1).1).2) → ℕ → (delta% (delta% ρ.1).2) × (((delta% ρ.2) → ℝ) → ℤ)) (Choir I D m) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ =>
    Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty m) D) I) M) (Clock.N c)) z) (Clock.M c))
    (Choir I D m) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q8 := GermKit.U.standard Type
       let q16 := Arr I (fixed ℝ)
       have q70 := fun (q1 : ShelfModel.Stage) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℕ) :); have q68 := (fun
         (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Clock.M c) q2) => have q66 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 m q4) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q4
         (@Transfer.Prog.models_empty q1) q5 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (HFin m) _ (fun i => Fin (q4 i))
         (@Transfer.Prog.models_empty q1) q12 :); have q64 := (fun (q6 : ShelfModel.Sample → Type) (q7 : Rep q1 D q6) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ D _ q6 (@Transfer.Prog.models_empty q1) q7 :);
         have q62 := (fun (q9 : ShelfModel.Sample → Type) (q10 : Rep q1 I q9) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ I _ q9 (@Transfer.Prog.models_empty q1) q10 :); have q18 := (Transfer.Prog.models_push _
         (fun ρ => Type) q8 _ (fixed ℝ) _ (fun i => ℝ) q17 (@Transfer.tr_std q1 Type ℝ) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q16 _
         (fun i => q9 i → ℝ) (@Transfer.Prog.models_empty q1) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed ℤ) _ (fun i => ℤ) q20 (@Transfer.tr_std q1 Type ℤ) :); have q22 := (Transfer.Prog.rep_readType _
         (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Arr q16 (fixed ℤ)) _ (fun i => (q9 i → ℝ) → ℤ) q15 q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 × ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Play I D) _ (fun i => q6 i × ((q9 i → ℝ) → ℤ)) q14 q24 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :);
         have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Arr (fixed ℕ) (Play I D)) _ (fun i => ℕ → q6 i × ((q9 i → ℝ) → ℤ)) q13 q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :);
         have q61 := (fun (q29 : Reidx q1) (q30 : (i : ShelfModel.Sample) → Fin (q4 (q29.run i)) → ℕ → q6 (q29.run i) × ((q9 (q29.run i) → ℝ) → ℤ)) (q31 : Rep q29.stage M q30) => have q59 := (fun (q32 : ShelfModel.Sample → ℕ)
         (q33 : Rep q29.stage (Clock.N c) q32) => have q57 := (fun (q34 : Reidx q29.stage) (q35 : (i : ShelfModel.Sample) → Fin (q32 (q34.run i))) (q36 : Rep q34.stage z q35) => have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
         (fixed ℕ) _ m _ (fun i => q4 (q29.run (q34.run i))) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx q5 q29) q34) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ D _ (fun i => q6 (q29.run
         (q34.run i))) q37 (Rep.reidx (Rep.reidx q7 q29) q34) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ I _ (fun i => q9 (q29.run (q34.run i))) q38 (Rep.reidx (Rep.reidx q10 q29) q34) :);
         have q40 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → ℕ → ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) (Choir I D m) _ M _ (fun i => q30 (q34.run i)) q39 (@Rep.reidx _ _ _ M q30 q31 q34) :); have q41 := (Transfer.Prog.models_push _
         (fun ρ => ℕ) (fixed ℕ) _ (Clock.N c) _ (fun i => q32 (q34.run i)) q40 (Rep.reidx q33 q34) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (Clock.Time c) _ z _ q35 q41 q36 :); have q43 := (Transfer.Prog.models_push _
         (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c) _ (fun i => q2 (q29.run (q34.run i))) q42 (Rep.reidx (Rep.reidx q3 q29) q34) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (HFin m) _ (fun i => Fin (q4 (q29.run
         (q34.run i)))) (@Transfer.Prog.models_empty q34.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q37) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q34.stage)
         (@Transfer.tr_std q34.stage Type ℕ) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ D _ (fun i => q6 (q29.run (q34.run i))) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx q7 q29) q34) :);
         have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q16 _ (fun i => q9 (q29.run (q34.run i)) → ℝ) (@Transfer.Prog.models_empty q34.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q8 _ _ _ _
         (@Transfer.Prog.models_push _ (PUnit.{1}) _ q8 _ I _ _ (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx q10 q29) q34)) (@Transfer.tr_std _ Type ℝ))) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _
         (fixed ℤ) _ (fun i => ℤ) q47 (@Transfer.tr_std q34.stage Type ℤ) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Arr q16 (fixed ℤ)) _
         (fun i => (q9 (q29.run (q34.run i)) → ℝ) → ℤ) q46 q49 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Play I D) _ (fun i => q6 (q29.run
         (q34.run i)) × ((q9 (q29.run (q34.run i)) → ℝ) → ℤ)) q45 q51 :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Arr (fixed ℕ)
         (Play I D)) _ (fun i => ℕ → q6 (q29.run (q34.run i)) × ((q9 (q29.run (q34.run i)) → ℝ) → ℤ)) q44 q53 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q54 :); have q56 := (@Transfer.Prog.fits q34.stage
         ((_ : (ρ : (_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin ρ.1.1.2 → ℕ → ρ.1.2 × ((ρ.2 → ℝ) → ℤ))) × ℕ) × Fin ρ.2) × ℕ) (fun ρ => Fin ρ.1.1.1.1.1.1.2 → ℕ → ρ.1.1.1.1.1.2 × ((ρ.1.1.1.1.2 → ℝ) → ℤ)) (fun ρ i j =>
         ((ρ.1.1.1.2 i j).1, fun y => (ρ.1.1.1.2 i j).2 y + Nat.cast ρ.1.2.val * Nat.cast (ρ.2 - (j + 1)))) (Transfer.Prog.push
         ((ρ : (_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin ρ.1.1.2 → ℕ → ρ.1.2 × ((ρ.2 → ℝ) → ℤ))) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
         ((_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin ρ.1.1.2 → ℕ → ρ.1.2 × ((ρ.2 → ℝ) → ℤ))) × ℕ) (fun ρ => Fin ρ.2) (Clock.Time c) (Transfer.Prog.push
         ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin ρ.1.1.2 → ℕ → ρ.1.2 × ((ρ.2 → ℝ) → ℤ))) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) (fun ρ =>
         Fin ρ.1.1.2 → ℕ → ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) (Choir I D m) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => Type) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
         ℕ) (fixed ℕ) Transfer.Prog.empty m) D) I) M) (Clock.N c)) z) (Clock.M c)) (Choir I D m) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q4 (q29.run (q34.run i))⟩, q6 (q29.run (q34.run i))⟩, q9 (q29.run (q34.run i))⟩, q30 (q34.run i)⟩, q32
         (q34.run i)⟩, q35 i⟩, q2 (q29.run (q34.run i))⟩) q43 q55 :); (Transfer.doneBase q34.stage _ q56 :) :); (Transfer.discharge _ _ (Clock.Time c) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
         (PUnit.{1}) _ _ _ _ _ q32 (@Transfer.Prog.models_empty _) q33)) q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29.stage Type ℕ) q59 :) :); (Transfer.discharge _ _ (Choir I D m) _ _ q28 q61 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q64 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 Type ℕ) q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q68 :)
       exact Transfer.doneClose _ _ q70))

namespace Rig
variable (r : Rig I D c X Z) (M : Choir I D m)

theorem tremolo_eval (z : c.Time) (i j) :
    r.eval (tremolo M z i j) =
      (r.v.w (zval z * delay c j)).comp (r.eval (M i j)) := by
  rw [eval,eval,show ifst (tremolo M z i j) = ifst (M i j) by (suffices q0 : ∀ {D I : Type} {m : ℕ} (M : Fin m → ℕ → D × ((I → ℝ) → ℤ)) (capture : ℕ) (z : Fin capture) (capture_1 : ℕ) (i : Fin m) (j : ℕ), ((fun i j => ((M i j).1, fun y =>
                                                                 (M i j).2 y + Nat.cast z.val * Nat.cast (capture_1 - (j + 1)))) i j).1 = (M i j).1 from (by
                                                                  set_option backward.isDefEq.respectTransparency false in
                                                                  let q4 := GermKit.U.standard Type
                                                                  let q14 := Arr I (fixed ℝ)
                                                                  let q21 := Arr q14 (fixed ℤ)
                                                                  let q26 := Arr (fixed ℕ) (Play I D)
                                                                  let q32 := Choir I D m
                                                                  let q47 := ieval (ieval (tremolo M z) i) j
                                                                  have q56 := @ieval._proof_1 (fixed ℕ) (Play I D) (ieval (tremolo M z) i) j
                                                                  have q126 := fun (q59 : ShelfModel.Stage) => have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q59)
                                                                    (@Transfer.tr_std q59 Type ℕ) :); have q124 := (fun (q60 : ShelfModel.Sample → ℕ) (q61 : Rep q59 (Clock.M c) q60) => have q122 := (fun (q62 : ShelfModel.Sample → ℕ)
                                                                    (q63 : Rep q59 m q62) => have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q62 (@Transfer.Prog.models_empty q59) q63 :);
                                                                    have q69 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin m) _ (fun i => Fin (q62 i))
                                                                    (@Transfer.Prog.models_empty q59) q69 :); have q120 := (fun (q64 : ShelfModel.Sample → Type) (q65 : Rep q59 D q64) => have q72 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                    Type) q4 _ D _ q64 (@Transfer.Prog.models_empty q59) q65 :); have q118 := (fun (q66 : ShelfModel.Sample → Type) (q67 : Rep q59 I q66) =>
                                                                    have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q66 (@Transfer.Prog.models_empty q59) q67 :); have q74 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                    Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q73 (@Transfer.tr_std q59 Type ℝ) :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q74 :);
                                                                    have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i => q66 i → ℝ) (@Transfer.Prog.models_empty q59) q75 :); have q77 := (Transfer.Prog.models_push _
                                                                    (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q76 (@Transfer.tr_std q59 Type ℤ) :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q77 :);
                                                                    have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _ (fun i => (q66 i → ℝ) → ℤ) q72 q78 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                    ρ.1.2 × ρ.2) _ _ q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Play I D) _ (fun i => q64 i × ((q66 i → ℝ) → ℤ)) q71 q80 :);
                                                                    have q82 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q26 _ (fun i =>
                                                                    ℕ → q64 i × ((q66 i → ℝ) → ℤ)) q70 q82 :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q83 :); have q117 := (fun (q85 : Reidx q59)
                                                                    (q86 : (i : ShelfModel.Sample) → Fin (q62 (q85.run i)) → ℕ → q64 (q85.run i) × ((q66 (q85.run i) → ℝ) → ℤ)) (q87 : Rep q85.stage M q86) => have q115 := (fun
                                                                    (q88 : ShelfModel.Sample → ℕ) (q89 : Rep q85.stage (Clock.N c) q88) => have q113 := (fun (q90 : Reidx q85.stage) (q91 : (i : ShelfModel.Sample) → Fin (q88 (q90.run i)))
                                                                    (q92 : Rep q90.stage z q91) => have q93 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q62 (q85.run (q90.run i)))
                                                                    (@Transfer.Prog.models_empty q90.stage) (Rep.reidx (Rep.reidx q63 q85) q90) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D _ (fun i => q64 (q85.run
                                                                    (q90.run i))) q93 (Rep.reidx (Rep.reidx q65 q85) q90) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q66 (q85.run (q90.run i))) q94
                                                                    (Rep.reidx (Rep.reidx q67 q85) q90) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → ℕ → ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) q32 _ M _ (fun i => q86
                                                                    (q90.run i)) q95 (@Rep.reidx _ q32 _ M q86 q87 q90) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.N c) _ (fun i => q88 (q90.run i)) q96
                                                                    (Rep.reidx q89 q90) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (Clock.Time c) _ z _ q91 q97 q92 :); have q99 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                    ℕ) (fixed ℕ) _ (Clock.M c) _ (fun i => q60 (q85.run (q90.run i))) q98 (Rep.reidx (Rep.reidx q61 q85) q90) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
                                                                    (HFin m) _ (fun i => Fin (q62 (q85.run (q90.run i)))) (@Transfer.Prog.models_empty q90.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q93) :);
                                                                    have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q90.stage) (@Transfer.tr_std q90.stage Type ℕ) :);
                                                                    have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D _ (fun i => q64 (q85.run (q90.run i))) (@Transfer.Prog.models_empty q90.stage) (Rep.reidx
                                                                    (Rep.reidx q65 q85) q90) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i => q66 (q85.run (q90.run i)) → ℝ)
                                                                    (@Transfer.Prog.models_empty q90.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _
                                                                    (PUnit.{1}) _ q4 _ I _ _ (@Transfer.Prog.models_empty q90.stage) (Rep.reidx (Rep.reidx q67 q85) q90)) (@Transfer.tr_std _ Type ℝ))) :);
                                                                    have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q103 (@Transfer.tr_std q90.stage Type ℤ) :);
                                                                    have q105 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _ (fun i => (q66 (q85.run
                                                                    (q90.run i)) → ℝ) → ℤ) q102 q105 :); have q107 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                    Type) q4 _ (Play I D) _ (fun i => q64 (q85.run (q90.run i)) × ((q66 (q85.run (q90.run i)) → ℝ) → ℤ)) q101 q107 :); have q109 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                    ρ.1.2 → ρ.2) _ _ q108 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q26 _ (fun i => ℕ → q64 (q85.run (q90.run i)) × ((q66 (q85.run
                                                                    (q90.run i)) → ℝ) → ℤ)) q100 q109 :); have q111 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q110 :); have q112 := (@Transfer.Prog.fits q90.stage
                                                                    ((_ : (ρ : (_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin ρ.1.1.2 → ℕ → ρ.1.2 × ((ρ.2 → ℝ) → ℤ))) × ℕ) × Fin ρ.2) × ℕ) (fun ρ =>
                                                                    Fin ρ.1.1.1.1.1.1.2 → ℕ → ρ.1.1.1.1.1.2 × ((ρ.1.1.1.1.2 → ℝ) → ℤ)) (fun ρ i j => ((ρ.1.1.1.2 i j).1, fun y => (ρ.1.1.1.2 i j).2 y + Nat.cast ρ.1.2.val * Nat.cast
                                                                    (ρ.2 - (j + 1)))) (Transfer.Prog.push ((ρ : (_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin ρ.1.1.2 → ℕ → ρ.1.2 × ((ρ.2 → ℝ) → ℤ))) × ℕ) × Fin ρ.2)
                                                                    (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin ρ.1.1.2 → ℕ → ρ.1.2 × ((ρ.2 → ℝ) → ℤ))) × ℕ) (fun ρ => Fin ρ.2)
                                                                    (Clock.Time c) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin ρ.1.1.2 → ℕ → ρ.1.2 × ((ρ.2 → ℝ) → ℤ))) (fun ρ => ℕ) (fixed ℕ)
                                                                    (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) (fun ρ => Fin ρ.1.1.2 → ℕ → ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) q32 (Transfer.Prog.push
                                                                    ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                                                    (fixed ℕ) Transfer.Prog.empty m) D) I) M) (Clock.N c)) z) (Clock.M c)) q32 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q62 (q85.run (q90.run i))⟩, q64 (q85.run (q90.run i))⟩, q66 (q85.run
                                                                    (q90.run i))⟩, q86 (q90.run i)⟩, q88 (q90.run i)⟩, q91 i⟩, q60 (q85.run (q90.run i))⟩) q99 q111 :); (Transfer.doneBase q90.stage _ q112 :) :); (Transfer.discharge _ _
                                                                    (Clock.Time c) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ q88 (@Transfer.Prog.models_empty _) q89)) q113 :) :);
                                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q85.stage Type ℕ) q115 :) :); (Transfer.discharge _ _ q32 _ _ q84 q117 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                    (@Transfer.tr_std q59 (Type 1) Type) q118 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59 (Type 1) Type) q120 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                    (@Transfer.tr_std q59 Type ℕ) q122 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59 Type ℕ) q124 :)
                                                                  have q144 := @ieval._proof_1 (fixed ℕ) (Play I D) (ieval M i) j
                                                                  have q174 := fun (q1 : ShelfModel.Stage) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q1)
                                                                    (@Transfer.tr_std q1 Type ℕ) :); have q172 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                    Type) q4 _ D _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q170 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 I q5) => have q15 := (Transfer.Prog.models_push _
                                                                    (fun ρ => Type) q4 _ I _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q15
                                                                    (@Transfer.tr_std q1 Type ℝ) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                    Type) q4 _ q14 _ (fun i => q5 i → ℝ) (@Transfer.Prog.models_empty q1) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q18
                                                                    (@Transfer.tr_std q1 Type ℤ) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                    Type) q4 _ q21 _ (fun i => (q5 i → ℝ) → ℤ) q13 q20 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _
                                                                    (fun ρ => Type) q4 _ (Play I D) _ (fun i => q2 i × ((q5 i → ℝ) → ℤ)) q12 q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :);
                                                                    have q168 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 m q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q7
                                                                    (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                    Type) q4 _ (HFin m) _ (fun i => Fin (q7 i)) (@Transfer.Prog.models_empty q1) q10 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q26 _ (fun i =>
                                                                    ℕ → q2 i × ((q5 i → ℝ) → ℤ)) q11 q25 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :); have q167 := (fun (q29 : Reidx q1)
                                                                    (q30 : (i : ShelfModel.Sample) → Fin (q7 (q29.run i)) → ℕ → q2 (q29.run i) × ((q5 (q29.run i) → ℝ) → ℤ)) (q31 : Rep q29.stage M q30) => have q165 := (fun
                                                                    (q33 : ShelfModel.Sample → ℕ) (q34 : Rep q29.stage (Clock.N c) q33) => have q163 := (fun (q35 : Reidx q29.stage) (q36 : (i : ShelfModel.Sample) → Fin (q33 (q35.run i)))
                                                                    (q37 : Rep q35.stage z q36) => have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q7 (q29.run (q35.run i)))
                                                                    (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx q8 q29) q35) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q40 :); have q161 := (fun
                                                                    (q38 : ShelfModel.Sample → ℕ) (q39 : Rep q35.stage (Clock.M c) q38) => have q160 := (fun (q42 : Reidx q35.stage) (q43 : (i : ShelfModel.Sample) → Fin (q7 (q29.run (q35.run
                                                                    (q42.run i))))) (q44 : Rep q42.stage i q43) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D _ (fun i => q2 (q29.run (q35.run (q42.run i))))
                                                                    (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q29) q35) q42) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i =>
                                                                    q5 (q29.run (q35.run (q42.run i)))) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q29) q35) q42) :); have q50 := (Transfer.Prog.models_push _
                                                                    (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q49 (@Transfer.tr_std q42.stage Type ℝ) :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q50 :);
                                                                    have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i => q5 (q29.run (q35.run (q42.run i))) → ℝ) (@Transfer.Prog.models_empty q42.stage) q51 :);
                                                                    have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q52 (@Transfer.tr_std q42.stage Type ℤ) :); have q54 := (Transfer.Prog.rep_readType _
                                                                    (fun ρ => ρ.1.2 → ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _ (fun i => (q5 (q29.run (q35.run (q42.run i))) → ℝ) → ℤ) q48 q54 :);
                                                                    have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin m) _ (fun i => Fin (q7 (q29.run (q35.run (q42.run i))))) (@Transfer.Prog.models_empty q42.stage)
                                                                    (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ m _ _ (@Transfer.Prog.models_empty q42.stage) (@Rep.reidx _ _ _ m _ (Rep.reidx
                                                                    (Rep.reidx q8 q29) q35) q42))) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q26 _ (fun i => ℕ → q2 (q29.run (q35.run (q42.run i))) × ((q5 (q29.run
                                                                    (q35.run (q42.run i))) → ℝ) → ℤ)) q57 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _
                                                                    (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q42.stage) (@Transfer.tr_std q42.stage Type ℕ)) (@Transfer.Prog.rep_readType _ _ _ _ _ q55))) :);
                                                                    have q127 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q7 (q29.run (q35.run (q42.run i)))) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx
                                                                    (Rep.reidx (Rep.reidx q8 q29) q35) q42) :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D _ (fun i => q2 (q29.run (q35.run (q42.run i)))) q127 (Rep.reidx
                                                                    (Rep.reidx (Rep.reidx q3 q29) q35) q42) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q29.run (q35.run (q42.run i)))) q128 (Rep.reidx
                                                                    (Rep.reidx (Rep.reidx q6 q29) q35) q42) :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → ℕ → ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) q32 _ M _ (fun i => q30 (q35.run
                                                                    (q42.run i))) q129 (@Rep.reidx _ q32 _ M _ (@Rep.reidx _ q32 _ M q30 q31 q35) q42) :); have q131 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.N c) _
                                                                    (fun i => q33 (q35.run (q42.run i))) q130 (Rep.reidx (Rep.reidx q34 q35) q42) :); have q132 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (Clock.Time c) _ z _
                                                                    (fun i => q36 (q42.run i)) q131 (Rep.reidx q37 q42) :); have q133 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c) _ (fun i => q38 (q42.run i)) q132
                                                                    (Rep.reidx q39 q42) :); have q134 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q126) _ q133 :); have q135 := (@Transfer.Prog.models_push q42.stage
                                                                    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (HFin m) q26) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
                                                                    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (HFin m)) q26) (tremolo M z) (fun i => ⟨⟨PUnit.unit, Fin (q7 (q29.run (q35.run (q42.run i))))⟩, ℕ → q2
                                                                    (q29.run (q35.run (q42.run i))) × ((q5 (q29.run (q35.run (q42.run i))) → ℝ) → ℤ)⟩) (fun i i_1 j => ((q30 (q35.run (q42.run i)) i_1 j).1, fun y => (q30 (q35.run
                                                                    (q42.run i)) i_1 j).2 y + Nat.cast (q36 (q42.run i)).val * Nat.cast (q38 (q42.run i) - (j + 1)))) q58 q134 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2)
                                                                    (HFin m) _ i _ q43 q135 q44 :); have q137 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (HFin m) q26 (tremolo M z) i) _ q136 :);
                                                                    have q138 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q42.stage) (@Transfer.tr_std q42.stage Type ℕ) :);
                                                                    have q139 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Play I D) _ (fun i => q2 (q29.run (q35.run (q42.run i))) × ((q5 (q29.run (q35.run
                                                                    (q42.run i))) → ℝ) → ℤ)) q138 (@Transfer.Prog.rep_readType _ _ _ _ _ q55) :); have q140 := (@Transfer.Prog.models_push q42.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
                                                                    (fun ρ => ρ.1.2 → ρ.2) q26 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (fixed ℕ))
                                                                    (Play I D)) (ieval (tremolo M z) i) (fun i => ⟨⟨PUnit.unit, ℕ⟩, q2 (q29.run (q35.run (q42.run i))) × ((q5 (q29.run (q35.run (q42.run i))) → ℝ) → ℤ)⟩) (fun i j => ((q30
                                                                    (q35.run (q42.run i)) (q43 i) j).1, fun y => (q30 (q35.run (q42.run i)) (q43 i) j).2 y + Nat.cast (q36 (q42.run i)).val * Nat.cast (q38
                                                                    (q42.run i) - (j + 1)))) q139 q137 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (HFin m) q26) _ M _ (fun i => q30 (q35.run (q42.run i))) q58
                                                                    (@Rep.reidx _ q32 _ M _ (@Rep.reidx _ q32 _ M q30 q31 q35) q42) :); have q146 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (HFin m) _ i _ q43 q145 q44 :);
                                                                    have q147 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (HFin m) q26 M i) _ q146 :); have q148 := (@Transfer.Prog.models_push q42.stage
                                                                    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q26 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                    Type) q4 Transfer.Prog.empty (fixed ℕ)) (Play I D)) (ieval M i) (fun i => ⟨⟨PUnit.unit, ℕ⟩, q2 (q29.run (q35.run (q42.run i))) × ((q5 (q29.run (q35.run
                                                                    (q42.run i))) → ℝ) → ℤ)⟩) (fun i => q30 (q35.run (q42.run i)) (q43 i)) q139 q147 :); have q158 := (fun (q45 : ShelfModel.Sample → ℕ) (q46 : Rep q42.stage j q45) =>
                                                                    have q141 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ j _ q45 q140 q46 :); have q142 := (@Transfer.Prog.models_push q42.stage
                                                                    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (ProdObj D q21) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
                                                                    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D) q21) q47 (fun i => ⟨⟨PUnit.unit, q2 (q29.run (q35.run (q42.run i)))⟩, (q5 (q29.run (q35.run
                                                                    (q42.run i))) → ℝ) → ℤ⟩) (fun i => ((q30 (q35.run (q42.run i)) (q43 i) (q45 i)).1, fun y => (q30 (q35.run (q42.run i)) (q43 i) (q45 i)).2 y + Nat.cast (q36
                                                                    (q42.run i)).val * Nat.cast (q38 (q42.run i) - (q45 i + 1)))) q55 (Transfer.Prog.rep_read _ _ _ _ _ q56 _ q141) :); have q143 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                    (@ifst._proof_1 D q21 q47) _ q142 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ j _ q45 q148 q46 :);
                                                                    have q150 := (@Transfer.Prog.models_push q42.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (ProdObj D q21) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                                                    (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D) q21) (ieval (ieval M i) j) (fun i => ⟨⟨PUnit.unit, q2 (q29.run (q35.run
                                                                    (q42.run i)))⟩, (q5 (q29.run (q35.run (q42.run i))) → ℝ) → ℤ⟩) (fun i => q30 (q35.run (q42.run i)) (q43 i) (q45 i)) q55 (Transfer.Prog.rep_read _ _ _ _ _ q144 _ q149) :);
                                                                    have q151 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 D q21 (ieval (ieval M i) j)) _ q150 :); have q152 := (Transfer.tr_eq _ _ (ifst q47) (ifst (ieval
                                                                    (ieval M i) j)) _ _ q143 q151 :); have q156 : (∀ (q153 : ShelfModel.Sample), ((fun i j => ((q30 (q35.run (q42.run q153)) i j).1, fun y => (q30 (q35.run
                                                                                                        (q42.run q153)) i j).2 y + Nat.cast (q36 (q42.run q153)).val * Nat.cast (q38 (q42.run q153) - (j + 1)))) (q43 q153) (q45 q153)).1 = (q30
                                                                                                        (q35.run (q42.run q153)) (q43 q153) (q45 q153)).1) := (fun (q153 : ShelfModel.Sample) => let q154 := (q29.run (q35.run
                                                                    (q42.run q153)) :); (@q0 (q2 q154) (q5 q154) (q7 q154) (q30 (q35.run (q42.run q153))) (q33 (q35.run (q42.run q153))) (q36 (q42.run q153)) (q38 (q42.run q153)) (q43 q153)
                                                                    (q45 q153) :) :); (Transfer.doneBase q42.stage _ (Transfer.finish _ _ q152 q156) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42.stage Type ℕ) q158 :) :);
                                                                    (Transfer.discharge _ _ (HFin m) _ _ q41 q160 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35.stage Type ℕ) q161 :) :); (Transfer.discharge _ _
                                                                    (Clock.Time c) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ q33 (@Transfer.Prog.models_empty _) q34)) q163 :) :);
                                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29.stage Type ℕ) q165 :) :); (Transfer.discharge _ _ q32 _ _ q28 q167 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                    (@Transfer.tr_std q1 Type ℕ) q168 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q170 :) :);
                                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q172 :)
                                                                  exact Transfer.doneClose _ _ q174); clear I D m r M tremolo_eval z i j; intro D I m M capture z capture i j); rfl]
  apply r.phase; intro b _
  (suffices q0 : ∀ (capture : Type), ∀ {x18 : Type}, ∀ {x19 : Type}, ∀ {x20 : ℕ}, ∀ (x21 : Fin x20 → ℕ → x19 × ((x18 → ℝ) → ℤ)), ∀ (x22 : ℕ), ∀ (x23 : Fin x22), ∀ (x24 : ℕ), ∀ (x25 : Fin x20), ∀ (x26 : ℕ), ∀ (x27 : capture → x18 → ℝ), ∀ (x28 : capture), @Eq ℤ
     ((((fun i j => ((x21 i j).1, fun y => (x21 i j).2 y + Nat.cast x23.val * Nat.cast (x24 - (j + 1)))) x25 x26).2 ∘ x27) x28) (@HAdd.hAdd ℤ ℤ ℤ _ (((x21 x25 x26).2 ∘ x27) x28) (@HMul.hMul ℤ ℤ ℤ _ (Nat.cast x23.val) (@Nat.cast ℤ _
     (@HSub.hSub ℕ ℕ ℕ _ x24 (@HAdd.hAdd ℕ ℕ ℕ _ x26 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q16 := Arr I (fixed ℝ)
      let q23 := Arr q16 (fixed ℤ)
      let q28 := Arr (fixed ℕ) (Play I D)
      let q34 := Choir I D m
      let q62 := ieval (ieval (tremolo M z) i) j
      let q63 := isnd q62
      let q64 := icomp q63 r.y
      have q77 := @ieval._proof_1 (fixed ℕ) (Play I D) (ieval (tremolo M z) i) j
      have q152 := fun (q85 : ShelfModel.Stage) => have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q85) (@Transfer.tr_std q85 Type ℕ) :); have q150 := (fun
        (q86 : ShelfModel.Sample → ℕ) (q87 : Rep q85 (Clock.M c) q86) => have q148 := (fun (q88 : ShelfModel.Sample → ℕ) (q89 : Rep q85 m q88) => have q94 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q88
        (@Transfer.Prog.models_empty q85) q89 :); have q95 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin m) _ (fun i => Fin (q88 i))
        (@Transfer.Prog.models_empty q85) q95 :); have q146 := (fun (q90 : ShelfModel.Sample → Type) (q91 : Rep q85 D q90) => have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D _ q90 (@Transfer.Prog.models_empty q85) q91 :);
        have q144 := (fun (q92 : ShelfModel.Sample → Type) (q93 : Rep q85 I q92) => have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q92 (@Transfer.Prog.models_empty q85) q93 :); have q100 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q99 (@Transfer.tr_std q85 Type ℝ) :); have q101 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _
        (fun i => q92 i → ℝ) (@Transfer.Prog.models_empty q85) q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q102 (@Transfer.tr_std q85 Type ℤ) :);
        have q104 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q23 _ (fun i => (q92 i → ℝ) → ℤ) q98 q104 :); have q106 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 × ρ.2) _ _ q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Play I D) _ (fun i => q90 i × ((q92 i → ℝ) → ℤ)) q97 q106 :); have q108 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q28 _ (fun i => ℕ → q90 i × ((q92 i → ℝ) → ℤ)) q96 q108 :); have q110 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q109 :);
        have q143 := (fun (q111 : Reidx q85) (q112 : (i : ShelfModel.Sample) → Fin (q88 (q111.run i)) → ℕ → q90 (q111.run i) × ((q92 (q111.run i) → ℝ) → ℤ)) (q113 : Rep q111.stage M q112) => have q141 := (fun (q114 : ShelfModel.Sample → ℕ)
        (q115 : Rep q111.stage (Clock.N c) q114) => have q139 := (fun (q116 : Reidx q111.stage) (q117 : (i : ShelfModel.Sample) → Fin (q114 (q116.run i))) (q118 : Rep q116.stage z q117) => have q119 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ m _ (fun i => q88 (q111.run (q116.run i))) (@Transfer.Prog.models_empty q116.stage) (Rep.reidx (Rep.reidx q89 q111) q116) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D _ (fun i => q90 (q111.run
        (q116.run i))) q119 (Rep.reidx (Rep.reidx q91 q111) q116) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q92 (q111.run (q116.run i))) q120 (Rep.reidx (Rep.reidx q93 q111) q116) :);
        have q122 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → ℕ → ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) q34 _ M _ (fun i => q112 (q116.run i)) q121 (@Rep.reidx _ q34 _ M q112 q113 q116) :); have q123 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ (Clock.N c) _ (fun i => q114 (q116.run i)) q122 (Rep.reidx q115 q116) :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (Clock.Time c) _ z _ q117 q123 q118 :); have q125 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c) _ (fun i => q86 (q111.run (q116.run i))) q124 (Rep.reidx (Rep.reidx q87 q111) q116) :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin m) _ (fun i => Fin (q88 (q111.run
        (q116.run i)))) (@Transfer.Prog.models_empty q116.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q119) :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ)
        (@Transfer.Prog.models_empty q116.stage) (@Transfer.tr_std q116.stage Type ℕ) :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D _ (fun i => q90 (q111.run (q116.run i))) (@Transfer.Prog.models_empty q116.stage)
        (Rep.reidx (Rep.reidx q91 q111) q116) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => q92 (q111.run (q116.run i)) → ℝ) (@Transfer.Prog.models_empty q116.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _ (@Transfer.Prog.models_empty q116.stage) (Rep.reidx (Rep.reidx q93 q111) q116))
        (@Transfer.tr_std _ Type ℝ))) :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q129 (@Transfer.tr_std q116.stage Type ℤ) :); have q131 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q130 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q23 _ (fun i => (q92 (q111.run (q116.run i)) → ℝ) → ℤ) q128 q131 :); have q133 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q132 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Play I D) _ (fun i => q90 (q111.run (q116.run i)) × ((q92 (q111.run (q116.run i)) → ℝ) → ℤ)) q127 q133 :);
        have q135 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q134 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q28 _ (fun i => ℕ → q90 (q111.run (q116.run i)) × ((q92 (q111.run
        (q116.run i)) → ℝ) → ℤ)) q126 q135 :); have q137 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q136 :); have q138 := (@Transfer.Prog.fits q116.stage
        ((_ : (ρ : (_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin ρ.1.1.2 → ℕ → ρ.1.2 × ((ρ.2 → ℝ) → ℤ))) × ℕ) × Fin ρ.2) × ℕ) (fun ρ => Fin ρ.1.1.1.1.1.1.2 → ℕ → ρ.1.1.1.1.1.2 × ((ρ.1.1.1.1.2 → ℝ) → ℤ)) (fun ρ i j =>
        ((ρ.1.1.1.2 i j).1, fun y => (ρ.1.1.1.2 i j).2 y + Nat.cast ρ.1.2.val * Nat.cast (ρ.2 - (j + 1)))) (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin ρ.1.1.2 → ℕ → ρ.1.2 × ((ρ.2 → ℝ) → ℤ))) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin ρ.1.1.2 → ℕ → ρ.1.2 × ((ρ.2 → ℝ) → ℤ))) × ℕ) (fun ρ => Fin ρ.2) (Clock.Time c) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin ρ.1.1.2 → ℕ → ρ.1.2 × ((ρ.2 → ℝ) → ℤ))) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) (fun ρ =>
        Fin ρ.1.1.2 → ℕ → ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) q34 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
        (fixed ℕ) Transfer.Prog.empty m) D) I) M) (Clock.N c)) z) (Clock.M c)) q34 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q88 (q111.run (q116.run i))⟩, q90 (q111.run (q116.run i))⟩, q92 (q111.run (q116.run i))⟩, q112 (q116.run i)⟩, q114
        (q116.run i)⟩, q117 i⟩, q86 (q111.run (q116.run i))⟩) q125 q137 :); (Transfer.doneBase q116.stage _ q138 :) :); (Transfer.discharge _ _ (Clock.Time c) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ q114 (@Transfer.Prog.models_empty _) q115)) q139 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q111.stage Type ℕ) q141 :) :); (Transfer.discharge _ _ q34 _ _ q110 q143 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q85 (Type 1) Type) q144 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q85 (Type 1) Type) q146 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q85 Type ℕ) q148 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q85 Type ℕ) q150 :)
      let q178 := isnd (ieval (ieval M i) j)
      let q179 := icomp q178 r.y
      let q180 := ieval q179 b
      let q181 : (Hy ℤ) := hnatCast (delay c j)
      have q182 := @instAddHy._proof_1 ℤ Int.instAdd q180 (zval z * q181)
      have q183 := @ieval._proof_1 (fixed ℕ) (Play I D) (ieval M i) j
      have q203 := @instSubHy._proof_1 ℕ instSubNat (Clock.M c) (j + 1)
      have q241 := fun (q1 : ShelfModel.Stage) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℕ) :); have q239 := (fun
        (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 r.B q2) => have q237 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 I q5) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q5
        (@Transfer.Prog.models_empty q1) q6 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q17 (@Transfer.tr_std q1 Type ℝ) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => q5 i → ℝ) (@Transfer.Prog.models_empty q1) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _
        (fun i => ℤ) q20 (@Transfer.tr_std q1 Type ℤ) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q235 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 D q7) =>
        have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D _ q7 (@Transfer.Prog.models_empty q1) q8 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q23 _ (fun i => (q5 i → ℝ) → ℤ) q15 q22 :);
        have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Play I D) _ (fun i => q7 i × ((q5 i → ℝ) → ℤ)) q14 q25 :);
        have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q233 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q1 m q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q9
        (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin m) _ (fun i => Fin (q9 i))
        (@Transfer.Prog.models_empty q1) q12 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q28 _ (fun i => ℕ → q7 i × ((q5 i → ℝ) → ℤ)) q13 q27 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q29 :); have q232 := (fun (q31 : Reidx q1) (q32 : (i : ShelfModel.Sample) → Fin (q9 (q31.run i)) → ℕ → q7 (q31.run i) × ((q5 (q31.run i) → ℝ) → ℤ)) (q33 : Rep q31.stage M q32) => have q230 := (fun
        (q35 : ShelfModel.Sample → ℕ) (q36 : Rep q31.stage (Clock.N c) q35) => have q228 := (fun (q37 : Reidx q31.stage) (q38 : (i : ShelfModel.Sample) → Fin (q35 (q37.run i))) (q39 : Rep q37.stage z q38) =>
        have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q9 (q31.run (q37.run i))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx q10 q31) q37) :); have q43 := (Transfer.Prog.rep_readType _
        (fun ρ => Fin ρ.2) _ _ q42 :); have q226 := (fun (q40 : ShelfModel.Sample → ℕ) (q41 : Rep q37.stage (Clock.M c) q40) => have q225 := (fun (q44 : Reidx q37.stage) (q45 : (i : ShelfModel.Sample) → Fin (q9 (q31.run (q37.run
        (q44.run i))))) (q46 : Rep q44.stage i q45) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ r.B _ (fun i => q2 (q31.run (q37.run (q44.run i)))) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q31) q37) q44) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q31.run (q37.run (q44.run i)))) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q6 q31) q37) q44) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q50 (@Transfer.tr_std q44.stage Type ℝ) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => q5 (q31.run (q37.run (q44.run i))) → ℝ) q49 q52 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q53 :);
        have q223 := (fun (q47 : ShelfModel.Sample → ℕ) (q48 : Rep q44.stage j q47) => have q221 := (fun (q55 : Reidx q44.stage) (q56 : (i : ShelfModel.Sample) → q2 (q31.run (q37.run (q44.run (q55.run i)))) → q5 (q31.run (q37.run (q44.run
        (q55.run i)))) → ℝ) (q57 : Rep q55.stage r.y q56) => have q58 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q31) q37) q44) q55 :); have q71 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q8 q31) q37) q44) q55 :);
        have q155 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q31) q37) q44) q55 :); have q158 := (Rep.reidx (Rep.reidx (Rep.reidx q36 q37) q44) q55 :); have q220 := (fun (q59 : Reidx q55.stage) (q60 : (i : ShelfModel.Sample) → q2
        (q31.run (q37.run (q44.run (q55.run (q59.run i)))))) (q61 : Rep q59.stage b q60) => have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q31.run (q37.run (q44.run (q55.run (q59.run i))))))
        (@Transfer.Prog.models_empty q59.stage) (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (Rep.reidx (Rep.reidx (Rep.reidx q6 q31) q37) q44) q55) q59) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _
        (fun i => ℝ) q65 (@Transfer.tr_std q59.stage Type ℝ) :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ r.B _ (fun i => q2 (q31.run (q37.run
        (q44.run (q55.run (q59.run i)))))) (@Transfer.Prog.models_empty q59.stage) (@Rep.reidx _ q4 _ r.B _ q58 q59) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => q5 (q31.run (q37.run (q44.run (q55.run
        (q59.run i))))) → ℝ) q68 q67 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q69 (@Transfer.tr_std q59.stage Type ℤ) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D _
        (fun i => q7 (q31.run (q37.run (q44.run (q55.run (q59.run i)))))) (@Transfer.Prog.models_empty q59.stage) (Rep.reidx q71 q59) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => q5 (q31.run (q37.run
        (q44.run (q55.run (q59.run i))))) → ℝ) (@Transfer.Prog.models_empty q59.stage) q67 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q73 (@Transfer.tr_std q59.stage Type ℤ) :);
        have q75 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q23 _ (fun i => (q5 (q31.run (q37.run (q44.run (q55.run (q59.run i))))) → ℝ) → ℤ) q72 q75 :);
        have q78 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q9 (q31.run (q37.run (q44.run (q55.run (q59.run i)))))) (@Transfer.Prog.models_empty q59.stage) (@Rep.reidx _ _ _ m _ (@Rep.reidx _ _ _ m _
        (@Rep.reidx _ _ _ m _ (Rep.reidx (Rep.reidx q10 q31) q37) q44) q55) q59) :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin m) _ (fun i =>
        Fin (q9 (q31.run (q37.run (q44.run (q55.run (q59.run i))))))) (@Transfer.Prog.models_empty q59.stage) q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ)
        (@Transfer.Prog.models_empty q59.stage) (@Transfer.tr_std q59.stage Type ℕ) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Play I D) _ (fun i => q7 (q31.run (q37.run (q44.run (q55.run (q59.run i))))) × ((q5
        (q31.run (q37.run (q44.run (q55.run (q59.run i))))) → ℝ) → ℤ)) q81 (@Transfer.Prog.rep_readType _ _ _ _ _ q76) :); have q83 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q82 :); have q84 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q28 _ (fun i => ℕ → q7 (q31.run (q37.run (q44.run (q55.run (q59.run i))))) × ((q5 (q31.run (q37.run (q44.run (q55.run (q59.run i))))) → ℝ) → ℤ)) q80 q83 :); have q153 := (Rep.reidx (@Rep.reidx _ q34 _ M _
        (@Rep.reidx _ q34 _ M _ (@Rep.reidx _ q34 _ M q32 q33 q37) q44) q55) q59 :); have q154 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D _ (fun i => q7 (q31.run (q37.run (q44.run (q55.run (q59.run i)))))) q78
        (Rep.reidx q71 q59) :); have q156 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q31.run (q37.run (q44.run (q55.run (q59.run i)))))) q154 (Rep.reidx q155 q59) :); have q157 := (Transfer.Prog.models_push _
        (fun ρ => Fin ρ.1.1.2 → ℕ → ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) q34 _ M _ (fun i => q32 (q37.run (q44.run (q55.run (q59.run i))))) q156 q153 :); have q159 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.N c) _ (fun i => q35
        (q37.run (q44.run (q55.run (q59.run i))))) q157 (Rep.reidx q158 q59) :); have q160 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (Clock.Time c) _ z _ (fun i => q38 (q44.run (q55.run (q59.run i)))) q159 (@Rep.reidx _ _ _ z _
        (@Rep.reidx _ _ _ z _ (@Rep.reidx _ _ _ z q38 q39 q44) q55) q59) :); have q161 := (Rep.reidx (Rep.reidx (Rep.reidx q41 q44) q55) q59 :); have q162 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c) _ (fun i => q40
        (q44.run (q55.run (q59.run i)))) q160 q161 :); have q163 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q152) _ q162 :); have q164 := (@Transfer.Prog.models_push q59.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => ρ.1.2 → ρ.2) (Arr (HFin m) q28) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (HFin m)) q28) (tremolo M z) (fun i => ⟨⟨PUnit.unit, Fin
        (q9 (q31.run (q37.run (q44.run (q55.run (q59.run i))))))⟩, ℕ → q7 (q31.run (q37.run (q44.run (q55.run (q59.run i))))) × ((q5 (q31.run (q37.run (q44.run (q55.run (q59.run i))))) → ℝ) → ℤ)⟩) (fun i i_1 j => ((q32 (q37.run (q44.run
        (q55.run (q59.run i)))) i_1 j).1, fun y => (q32 (q37.run (q44.run (q55.run (q59.run i)))) i_1 j).2 y + Nat.cast (q38 (q44.run (q55.run (q59.run i)))).val * Nat.cast (q40 (q44.run (q55.run (q59.run i))) - (j + 1)))) q84 q163 :);
        have q165 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (HFin m) _ i _ (fun i => q45 (q55.run (q59.run i))) q164 (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q45 q46 q55) q59) :); have q166 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 (HFin m) q28 (tremolo M z) i) _ q165 :); have q167 := (@Transfer.Prog.models_push q59.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q28 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (fixed ℕ)) (Play I D)) (ieval (tremolo M z) i) (fun i => ⟨⟨PUnit.unit, ℕ⟩, q7 (q31.run (q37.run (q44.run (q55.run (q59.run i))))) × ((q5 (q31.run (q37.run
        (q44.run (q55.run (q59.run i))))) → ℝ) → ℤ)⟩) (fun i j => ((q32 (q37.run (q44.run (q55.run (q59.run i)))) (q45 (q55.run (q59.run i))) j).1, fun y => (q32 (q37.run (q44.run (q55.run (q59.run i)))) (q45 (q55.run
        (q59.run i))) j).2 y + Nat.cast (q38 (q44.run (q55.run (q59.run i)))).val * Nat.cast (q40 (q44.run (q55.run (q59.run i))) - (j + 1)))) q82 q166 :); have q168 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ j _
        (fun i => q47 (q55.run (q59.run i))) q167 (Rep.reidx (Rep.reidx q48 q55) q59) :); have q169 := (@Transfer.Prog.models_push q59.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (ProdObj D q23) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D) q23) q62 (fun i => ⟨⟨PUnit.unit, q7 (q31.run (q37.run (q44.run (q55.run (q59.run i)))))⟩, (q5 (q31.run (q37.run
        (q44.run (q55.run (q59.run i))))) → ℝ) → ℤ⟩) (fun i => ((q32 (q37.run (q44.run (q55.run (q59.run i)))) (q45 (q55.run (q59.run i))) (q47 (q55.run (q59.run i)))).1, fun y => (q32 (q37.run (q44.run (q55.run (q59.run i)))) (q45 (q55.run
        (q59.run i))) (q47 (q55.run (q59.run i)))).2 y + Nat.cast (q38 (q44.run (q55.run (q59.run i)))).val * Nat.cast (q40 (q44.run (q55.run (q59.run i))) - (q47 (q55.run (q59.run i)) + 1)))) q76
        (Transfer.Prog.rep_read _ _ _ _ _ q77 _ q168) :); have q170 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 D q23 q62) _ q169 :); have q171 := (@Transfer.Prog.models_push q59.stage
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q23 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty r.B) q16) (fixed ℤ)) q63 (fun i => ⟨⟨⟨PUnit.unit, q2 (q31.run (q37.run (q44.run (q55.run (q59.run i)))))⟩, q5 (q31.run (q37.run (q44.run (q55.run
        (q59.run i))))) → ℝ⟩, ℤ⟩) (fun i => ((q32 (q37.run (q44.run (q55.run (q59.run i)))) (q45 (q55.run (q59.run i))) (q47 (q55.run (q59.run i)))).1, fun y => (q32 (q37.run (q44.run (q55.run (q59.run i)))) (q45 (q55.run (q59.run i))) (q47
        (q55.run (q59.run i)))).2 y + Nat.cast (q38 (q44.run (q55.run (q59.run i)))).val * Nat.cast (q40 (q44.run (q55.run (q59.run i))) - (q47 (q55.run (q59.run i)) + 1))).2) q70 q170 :); have q172 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.1.2 → ρ.1.1.2) (Arr r.B q16) _ r.y _ (fun i => q56 (q59.run i)) q171 (@Rep.reidx _ _ _ r.y q56 q57 q59) :); have q173 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 r.B q16 (fixed ℤ) q63 r.y) _ q172 :);
        have q174 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q68 (@Transfer.tr_std q59.stage Type ℤ) :); have q175 := (@Transfer.Prog.models_push q59.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        ρ.1.2 → ρ.2) (Arr r.B (fixed ℤ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty r.B) (fixed ℤ)) q64 (fun i => ⟨⟨PUnit.unit, q2 (q31.run (q37.run
        (q44.run (q55.run (q59.run i)))))⟩, ℤ⟩) (fun i => ((q32 (q37.run (q44.run (q55.run (q59.run i)))) (q45 (q55.run (q59.run i))) (q47 (q55.run (q59.run i)))).1, fun y => (q32 (q37.run (q44.run (q55.run (q59.run i)))) (q45 (q55.run
        (q59.run i))) (q47 (q55.run (q59.run i)))).2 y + Nat.cast (q38 (q44.run (q55.run (q59.run i)))).val * Nat.cast (q40 (q44.run (q55.run (q59.run i))) - (q47 (q55.run (q59.run i)) + 1))).2 ∘ q56 (q59.run i)) q174 q173 :);
        have q176 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) r.B _ b _ q60 q175 q61 :); have q177 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 r.B (fixed ℤ) q64 b) _ q176 :); have q184 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 (HFin m) q28 M i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ (@Transfer.Prog.models_push _ _ _ _ _ M _ _ q84 q153) (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q45 q46 q55) q59)) :);
        have q185 := (@Transfer.Prog.models_push q59.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q28 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty (fixed ℕ)) (Play I D)) (ieval M i) (fun i => ⟨⟨PUnit.unit, ℕ⟩, q7 (q31.run (q37.run (q44.run (q55.run (q59.run i))))) × ((q5 (q31.run (q37.run (q44.run (q55.run (q59.run i))))) → ℝ) → ℤ)⟩) (fun i => q32
        (q37.run (q44.run (q55.run (q59.run i)))) (q45 (q55.run (q59.run i)))) q82 q184 :); have q186 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ j _ (fun i => q47 (q55.run (q59.run i))) q185 (Rep.reidx
        (Rep.reidx q48 q55) q59) :); have q187 := (@Transfer.Prog.models_push q59.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (ProdObj D q23) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D) q23) (ieval (ieval M i) j) (fun i => ⟨⟨PUnit.unit, q7 (q31.run (q37.run (q44.run (q55.run (q59.run i)))))⟩, (q5 (q31.run (q37.run (q44.run (q55.run
        (q59.run i))))) → ℝ) → ℤ⟩) (fun i => q32 (q37.run (q44.run (q55.run (q59.run i)))) (q45 (q55.run (q59.run i))) (q47 (q55.run (q59.run i)))) q76 (Transfer.Prog.rep_read _ _ _ _ _ q183 _ q186) :);
        have q188 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 D q23 (ieval (ieval M i) j)) _ q187 :); have q189 := (@Transfer.Prog.models_push q59.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q23
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty r.B) q16)
        (fixed ℤ)) q178 (fun i => ⟨⟨⟨PUnit.unit, q2 (q31.run (q37.run (q44.run (q55.run (q59.run i)))))⟩, q5 (q31.run (q37.run (q44.run (q55.run (q59.run i))))) → ℝ⟩, ℤ⟩) (fun i => (q32 (q37.run (q44.run (q55.run (q59.run i)))) (q45
        (q55.run (q59.run i))) (q47 (q55.run (q59.run i)))).2) q70 q188 :); have q190 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr r.B q16) _ r.y _ (fun i => q56 (q59.run i)) q189
        (@Rep.reidx _ _ _ r.y q56 q57 q59) :); have q191 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 r.B q16 (fixed ℤ) q178 r.y) _ q190 :); have q192 := (@Transfer.Prog.models_push q59.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => ρ.1.2 → ρ.2) (Arr r.B (fixed ℤ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty r.B) (fixed ℤ)) q179 (fun i => ⟨⟨PUnit.unit, q2 (q31.run
        (q37.run (q44.run (q55.run (q59.run i)))))⟩, ℤ⟩) (fun i => (q32 (q37.run (q44.run (q55.run (q59.run i)))) (q45 (q55.run (q59.run i))) (q47 (q55.run (q59.run i)))).2 ∘ q56 (q59.run i)) q174 q191 :);
        have q193 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) r.B _ b _ q60 q192 q61 :); have q194 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 r.B (fixed ℤ) q179 b) _ q193 :); have q195 := (Transfer.Prog.models_push _
        (fun ρ => ℤ) (fixed ℤ) _ q180 _ (fun i => ((q32 (q37.run (q44.run (q55.run (q59.run i)))) (q45 (q55.run (q59.run i))) (q47 (q55.run (q59.run i)))).2 ∘ q56 (q59.run i)) (q60 i)) (@Transfer.Prog.models_empty q59.stage) q194 :);
        have q196 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.N c) _ (fun i => q35 (q37.run (q44.run (q55.run (q59.run i))))) (@Transfer.Prog.models_empty q59.stage) (Rep.reidx q158 q59) :); have q197 := (Rep.reidx
        (Rep.reidx (Rep.reidx q39 q44) q55) q59 :); have q198 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin (Clock.N c)) _ z _ (fun i => q38 (q44.run (q55.run (q59.run i)))) q196 q197 :);
        have q199 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.N c) z) _ q198 :); have q200 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval z) _ (fun i => (q38 (q44.run (q55.run (q59.run i)))).val)
        (@Transfer.Prog.models_empty q59.stage) q199 :); have q201 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt (hval z)) _ q200 :); have q202 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (zval z) _
        (fun i => Nat.cast (q38 (q44.run (q55.run (q59.run i)))).val) (@Transfer.Prog.models_empty q59.stage) q201 :); have q204 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c) _ (fun i => q40 (q44.run (q55.run
        (q59.run i)))) (@Transfer.Prog.models_empty q59.stage) q161 :); have q205 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat j 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ j _ _ (@Transfer.Prog.models_empty q59.stage) (Rep.reidx (Rep.reidx q48 q55) q59)) (@Transfer.tr_std _ ℕ _)) :); have q206 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (j + 1) _ (fun i => q47 (q55.run
        (q59.run i)) + 1) q204 q205 :); have q207 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (delay c j) _ (fun i => q40 (q44.run (q55.run (q59.run i))) - (q47 (q55.run (q59.run i)) + 1))
        (@Transfer.Prog.models_empty q59.stage) (Transfer.Prog.rep_read _ _ _ _ _ q203 _ q206) :); have q208 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt (delay c j)) _ q207 :);
        have q209 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q181 _ (fun i => Nat.cast (q40 (q44.run (q55.run (q59.run i))) - (q47 (q55.run (q59.run i)) + 1))) q202 q208 :); have q210 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℤ Int.instMul (zval z) q181) _ q209 :); have q211 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (zval z * q181) _ (fun i => Nat.cast (q38 (q44.run (q55.run (q59.run i)))).val * Nat.cast (q40 (q44.run
        (q55.run (q59.run i))) - (q47 (q55.run (q59.run i)) + 1))) q195 q210 :); have q212 := (Transfer.tr_eq _ _ (ieval q64 b) _ _ _ q177 (Transfer.Prog.rep_read _ _ _ _ _ q182 _ q211) :);
        have q218 : (∀ (q213 : ShelfModel.Sample), (((fun i j => ((q32 (q37.run (q44.run (q55.run (q59.run q213)))) i j).1, fun y => (q32 (q37.run (q44.run (q55.run (q59.run q213)))) i j).2 y + Nat.cast (q38 (q44.run (q55.run
          (q59.run q213)))).val * Nat.cast (q40 (q44.run (q55.run (q59.run q213))) - (j + 1)))) (q45 (q55.run (q59.run q213))) (q47 (q55.run (q59.run q213)))).2 ∘ q56 (q59.run q213)) (q60 q213) = ((q32 (q37.run (q44.run (q55.run
          (q59.run q213)))) (q45 (q55.run (q59.run q213))) (q47 (q55.run (q59.run q213)))).2 ∘ q56 (q59.run q213)) (q60 q213) + Nat.cast (q38 (q44.run (q55.run (q59.run q213)))).val * Nat.cast (q40 (q44.run (q55.run (q59.run q213))) - (q47
          (q55.run (q59.run q213)) + 1))) := (fun (q213 : ShelfModel.Sample) => let q214 := (q44.run (q55.run (q59.run q213)) :); let q215 := (q37.run q214 :); let q216 := (q31.run q215 :); (@q0 (q2 q216) (q5 q216) (q7 q216) (q9 q216)
        (q32 q215) (q35 q215) (q38 q214) (q40 q214) (q45 (q55.run (q59.run q213))) (q47 (q55.run (q59.run q213))) (q56 (q59.run q213)) (q60 q213) :) :); (Transfer.doneBase q59.stage _ (Transfer.finish _ _ q212 q218) :) :);
        (Transfer.discharge _ _ _ _ _ q58 q220 :) :); (Transfer.discharge _ _ (Arr r.B q16) _ _ q54 q221 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q44.stage Type ℕ) q223 :) :); (Transfer.discharge _ _
        (HFin m) _ _ q43 q225 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q37.stage Type ℕ) q226 :) :); (Transfer.discharge _ _ (Clock.Time c) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ q35 (@Transfer.Prog.models_empty _) q36)) q228 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31.stage Type ℕ) q230 :) :); (Transfer.discharge _ _ q34 _ _ q30 q232 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q233 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q235 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
        (Type 1) Type) q237 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q239 :)
      exact Transfer.doneClose _ _ q241); rename_i qc0; clear I D m r M tremolo_eval z i j b qc0; intro capture I D m M capture z capture i j capture b); rfl

variable {k : ℕˢ} [G.Small (HFin m)] [G.Small (HFin k)]

def slot (j : HFin k) : Stage X k ⟶ₕ Stage Z m :=
  (r.run k M).comp ((key X j).comp (Hom.eval _ j))

theorem legal_slot : Legal (r.slot (k:=k) M) := by unfold slot; exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J) (legal_auto (Stage X k) J)) (legal_auto (Stage X k) J)) (legal_auto
                                                     (Stage Z m) J)) (legal_auto (run r k M) J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J) (legal_auto (Stage X k) J)) (legal_auto X J)) (legal_auto (Stage X k) J))
  (Plot.app (legal_key X J) ‹Plot x›)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_eval J) (legal_auto (HFin k) J)) (plot_proof fun i => ‹Scale.Small G (HFin k)›)) (plot_fun fun J_1 r x a => legal_auto X J_1)) ‹Plot x›))

theorem sum_slot : (∑ₕ j, r.slot M j) = r.run k M := by
  unfold slot key; rw [←comp_sum (hf := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J) (legal_auto (Stage X k) J)) (legal_auto X J)) (legal_auto (Stage X k) J)) (Plot.app (Plot.app
                                             (Plot.app (Plot.app (legal_single J) (legal_auto (HFin k) J)) (plot_proof fun i => ‹Scale.Small G (HFin k)›)) (plot_fun fun J_1 r x a => legal_auto X J_1)) ‹Plot x›)) (Plot.app (Plot.app
    (Plot.app (Plot.app (Hom.legal_eval J) (legal_auto (HFin k) J)) (plot_proof fun i => ‹Scale.Small G (HFin k)›)) (plot_fun fun J_1 r x a => legal_auto X J_1)) ‹Plot x›)), sum_single_eval
    (hA := by exact fun I => plot_fun fun J r x a => legal_auto X J) _,comp_id]

theorem tuned_slot (z) :
    tuned c (r.v.pack m) (fun j => note c j) (r.slot M) z = r.run k (tremolo M z) := by
  rw [←sum_slot]
  apply Hom.sum_congr; intro j
  rw [slot,slot, ←Hom.comp_assoc (r.run k M),←Hom.comp_assoc,
      ←Hom.comp_assoc (r.run k (tremolo M z))]
  congr 1
  refine pi_ext fun i => ?_
  rw [entry,←Hom.comp_assoc,r.v.eval_lock,Hom.comp_assoc,entry,tremolo_eval]; simp

theorem good_slot : Good c (fun j => note c j) (r.slot M) (r.u.pack k) (r.v.pack m) :=
  ⟨fun j => (note_bound c j).trans (by (set_option backward.isDefEq.respectTransparency false in
                                        have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                        let q5 := Tropic.Step.two q4
                                        have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                        let q7 := Tropic.Step.one q4
                                        have q9 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                                        have q10 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q9 rfl
                                        have q11 := Tropic.X.NF.scale q4 q7 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4)
                                          (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) 0 2 1 0 rfl (Tropic.Op.castRow q4 2) (Tropic.X.NF.one q4) q10
                                        have q14 := fun (q2 : ¬Tropic.Cmp q4 q5 2 q7) => have q8 := (Tropic.X.D.small _ false _ false q7 _ (Tropic.X.NF.one q4) q2 :); have q12 := (Tropic.X.D.donePos _ _ _ _
                                          (Tropic.X.D.scale _ _ _ _ _ _ _ _ q8 q10) q11 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q4 2) (Tropic.Step.of_zero _ _ true q12) :)
                                        have q17 := fun (q15 : Tropic.Good q4 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q4 2) (Tropic.Step.of_zero _ _ true q15)
                                        have q18 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q14) q17
                                        have q19 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (Clock.q c)) (hnatCast (Clock.S c)) q7) (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c))
                                        let q20 : (Hy ℝ) := hnatCast (Clock.M c)
                                        let q21 := q20 ^ 2
                                        have q22 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => hnatCast (Clock.S c)) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (hnatCast
                                          (Clock.S c))) (Tropic.fork q4 3 (fun h => q20) fun h => q21)) }) 1 (hnatCast (Clock.S c)) 9 rfl rfl
                                        have q23 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => hnatCast (Clock.S c)) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (hnatCast
                                          (Clock.S c))) (Tropic.fork q4 3 (fun h => q20) fun h => q21)) }) 2 (Tropic.Step.cost q4 (hnatCast (Clock.S c))) 9 rfl rfl
                                        have q24 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (hnatCast (Clock.q c)) (hnatCast (Clock.S c)))
                                        have q25 := Tropic.Mag.weak _ _ _ q5 _ _ q22 _ _ q23 (Tropic.Step.cost_lb q4 (hnatCast (Clock.S c))) (Tropic.Step.cmp_z _ _ _ _ q19) q24
                                        have q26 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 9 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ (@Tropic.Mag.rootMark q4 _))) _ q25
                                        have q27 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q7 9 rfl rfl))) _ q26
                                        have q28 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                          (@Clock.S_trigger G c))) q18 _ q27 (@Tropic.checked q4 _ _ 9 rfl rfl)
                                        have q29 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (Clock.S c)) q20 q7) (@Iff.refl _) (@And.right _ _ (@Clock.M_trigger G c))
                                        have q30 := Tropic.Step.prod_nz q4 q20 q20 q21 (Tropic.Op.powTwo q4 q20) (Tropic.Step.cmp_z _ _ _ _ q29) (Tropic.Step.cmp_z _ _ _ _ q29)
                                        have q31 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => hnatCast (Clock.S c)) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (hnatCast
                                          (Clock.S c))) (Tropic.fork q4 3 (fun h => q20) fun h => q21)) }) 3 q20 9 rfl rfl
                                        have q32 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => hnatCast (Clock.S c)) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (hnatCast
                                          (Clock.S c))) (Tropic.fork q4 3 (fun h => q20) fun h => q21)) }) 4 q21 9 rfl rfl
                                        have q33 := Tropic.Mag.ofMul _ _ _ _ q31 _ _ q31 _ _ q32 (Tropic.Op.powTwo q4 q20) q30
                                        have q34 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 (hnatCast (Clock.q c)) (hnatCast (Clock.S c))) _ (Tropic.Mag.negUnit _ _ _ q33)
                                        let q36 : (Hy ℝ) := hnatCast (Clock.M c ^ 2)
                                        have q37 := Tropic.Op.aliasEq q4 q36 q21 (Cash.NSARules.nat_pow (Clock.M c) 2)
                                        let q38 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q20 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                                        have q39 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) q38
                                        have q40 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 rfl
                                        let q41 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q38
                                        have q42 := @Cash.Proof.preB _ (Tropic.X.NF.setup q4) q20 _ _ _ 1 1 q9
                                        have q43 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 rfl
                                        have q44 := Tropic.X.NF.mul _ q20 q20 q21 _ _ _ (Tropic.Op.powTwo q4 q20) (Tropic.X.NF.atom q4 q20) (Tropic.X.NF.atom q4 q20) q43
                                        have q45 := Tropic.X.NF.scale q4 q21 q36 q41 q41 0 1 0 0 (@Eq.refl Bool true) q37 q44 q40
                                        have q46 := Tropic.X.D.good q4 true q21 false q36 q41 q45 (trop_hnatCast (Clock.M c ^ 2 :))
                                        have q50 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q51 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q20 (nat_lit 1) (@Cash.Proof.eps
                                          (Hy ℝ) (Tropic.X.NF.setup q4))))
                                        have q52 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q50 q51
                                        have q53 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q20 q36) (Tropic.X.NF.atom q4 q20) q45 q52
                                        have q55 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q57 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q58 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q38)
                                        have q59 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q57 q58
                                        have q68 := fun (q1 : (¬Clock.M c ≤ Clock.M c ^ 2 :)) => have q49 := (fun (q47 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 q20 q36)) => q1 (@Iff.mpr _ _ (@Tropic.X.Map.weak q4 _ _ _ _)
                                          (@Tropic.Step.sign_cover q4 _ q47)) :); have q54 := (Tropic.X.D.good _ _ q21 _ _ _ q53 (Classical.byContradiction q49) :); have q63 := (fun (q35 : ¬Tropic.Cmp q4 q5 q21 q20) =>
                                          have q56 := (Tropic.X.D.small q4 true q21 true q20 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                          (Tropic.X.NF.setup q4)))) (Tropic.X.NF.atom q4 q20) q35 :); have q60 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q56 q55) q54 q59 :); have q61 := (Tropic.Step.sign_zero _ _
                                          (Tropic.X.D.donePos _ _ _ _ q46 q44) (Tropic.X.D.doneNeg _ _ _ _ _ q60 q44 q50) :); (Tropic.Step.prod_nz q4 q20 q20 q21 (Tropic.Op.powTwo q4 q20) (Tropic.Step.cmp_z _ _ _ _ q29)
                                          (Tropic.Step.cmp_z _ _ _ _ q29) q61 :) :); have q64 := (Tropic.Mag.weak _ _ _ _ _ _ q32 _ _ q31 (Classical.byContradiction q63) q30 q24 :); have q65 := (Tropic.Mag.plus _ _ _ _
                                          (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q7 9 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q34 _ q64) :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                          (@Tropic.spot_intro q4 _ 0 q7 9 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 q20 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Clock.M_trigger G c))) q18 _ q65 (@Tropic.checked q4 _ _ 9 rfl
                                          (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q28 q66) :)
                                        exact Classical.byContradiction q68)),
    fun j => (r.run_lock M).comp ((r.u.key_lock j).comp (r.u.eval_lock j)),
    by exact fun I => plot_fun fun J r x a => Plot.app (legal_ieval_const (note c) J) ‹Plot x›,r.legal_slot M⟩

theorem sees_slot {P} {kappa : ℝˢ}
    (paint : (board X (k:=k)).Paint (fun j => kappa * note c j) P) :
    Sees (fun j => note c j) (r.slot M) P 0 kappa 0 := by
  intro j t
  rw [sub_zero, Flag.cut_zero]; split
  · exact le_top
  · next h =>
      obtain ⟨p,e,hp⟩ := paint.cut t
      have : j ∉ p := fun m => h (sub_nonpos.mpr ((hp j).mp m))
      rw [slot,image_comp,image_comp,e,image_eval,if_neg this]; simp

/-- Apply twist with column parts and trivial output axis. Mean fill
pays fill at strum return modulo negligible. -/
theorem tremolo_fill (vol : (Stage X k).dim ≼ₐ[c.d] 1) {F} (oak : (r.u.pack k).Oak F) :
    fill (r.run k M) (strum c F) ≤ₐ[c.d] ravg fun z : c.Time => fill (r.run k (tremolo M z)) F := by
  have t := (r.good_slot M).twist (axis c X) (Flag.zero_plus _) (by (set_option backward.isDefEq.respectTransparency false in
                                                                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                     let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                     have q6 := fun (q2 : Tropic.Good q4 false false (Tropic.Step.one q4)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                                     have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (Clock.q c)) (Scale.v G) (Tropic.Step.one q4)) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
                                                                     let q8 := Tropic.Step.two q4
                                                                     have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G) (Tropic.fork q4 2 (fun h =>
                                                                       Tropic.Step.cost q4 (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (Clock.S c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.S c)))) }) 1 (Scale.v G) 7 rfl rfl
                                                                     have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G) (Tropic.fork q4 2 (fun h =>
                                                                       Tropic.Step.cost q4 (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (Clock.S c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.S c)))) }) 2 (Tropic.Step.cost q4
                                                                       (Scale.v G)) 7 rfl rfl
                                                                     have q11 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (hnatCast (Clock.S c)) (Scale.v G))
                                                                     have q12 := Tropic.Mag.weak _ _ _ q8 _ _ q9 _ _ q10 (Tropic.Step.cost_lb q4 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q7) q11
                                                                     have q13 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _
                                                                       (@Tropic.Mag.rootMark q4 _))) _ q12
                                                                     have q14 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 _ 7 rfl rfl))) _ q13
                                                                     have q15 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G) (Tropic.fork q4 2 (fun h =>
                                                                       Tropic.Step.cost q4 (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (Clock.S c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.S c)))) }) 0
                                                                       (Tropic.Step.one q4) 7 rfl rfl
                                                                     have q16 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (Clock.S c)) (Scale.v G) (Tropic.Step.one q4)) (@Iff.refl _) (@And.left _ _ (@Clock.S_trigger G c))
                                                                     have q17 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G) (Tropic.fork q4 2 (fun h =>
                                                                       Tropic.Step.cost q4 (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (Clock.S c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.S c)))) }) (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 7 1))))))) 7 rfl rfl
                                                                     have q18 := Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ q9 q16 q6 _ q14 q17
                                                                     have q19 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (Clock.q c)) (hnatCast (Clock.S c)) (Tropic.Step.one q4)) (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c))
                                                                     have q20 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G) (Tropic.fork q4 2 (fun h =>
                                                                       Tropic.Step.cost q4 (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (Clock.S c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.S c)))) }) 3 (hnatCast
                                                                       (Clock.S c)) 7 rfl rfl
                                                                     have q21 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G) (Tropic.fork q4 2 (fun h =>
                                                                       Tropic.Step.cost q4 (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (Clock.S c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.S c)))) }) 4 (Tropic.Step.cost q4
                                                                       (hnatCast (Clock.S c))) 7 rfl rfl
                                                                     have q22 := Tropic.Mag.weak _ _ _ q8 _ _ q20 _ _ q21 (Tropic.Step.cost_lb q4 (hnatCast (Clock.S c))) (Tropic.Step.cmp_z _ _ _ _ q19) q11
                                                                     have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 4 _ 7 rfl rfl) (@Tropic.Mag.leftMark q4 _ _ _
                                                                       (@Tropic.Mag.rootMark q4 _))) _ q22
                                                                     have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q15)) _ q23
                                                                     have q27 := fun (q1 : ¬Scale.Mod G (hnatCast (Clock.S c))) => have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) q1 q6 _ q24
                                                                       (@Tropic.checked q4 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q18 q25) :)
                                                                     exact Classical.byContradiction q27)) le_rfl (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                       let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                                                       let q5 := Tropic.Step.one q4
                                                                                                                       have q9 := fun (q7 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
                                                                                                                       have q11 := fun (q1 : @Not (@Much (Hy ℝ) _ _ (hnatCast (Clock.q c)) 0 1)) => have q6 := (fun (q2 : ¬Tropic.Cmp q4
                                                                                                                         (hnatCast (Clock.q c)) q5 (Tropic.Step.zero q4)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q2) :);
                                                                                                                         (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q6) q9 rfl :)
                                                                                                                       exact Classical.byContradiction q11))
    (r.sees_slot M (pitch c X)) (r.sees_slot M (bass c X)) vol oak
  simpa only [tuned_slot,sum_slot,strum] using t

end Rig
end OAI.NumberTheory.EllipticRank.SAM
