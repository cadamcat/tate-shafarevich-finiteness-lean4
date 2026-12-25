-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Geo.Harness

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing
open scoped Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx}

section
variable {p : (fixed Stage)}

abbrev Choir (p : (fixed Stage)) := SAM.Choir (Axes p) (Tests p) (Rows p)

abbrev Verses (p : (fixed Stage)) : NSA.Obj := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Stanza (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)

/-- Choose phases from a SAM trial via fuel position
(rig ignores test index); zero for excess row indices. -/
def verse (c : Choir p) : Verses p :=
  Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × (Fin (Stage.rows (delta% ρ.2)) → ℕ → Fin (Stage.tests (delta% ρ.2)) × ((Fin (Stage.e (delta% ρ.2)).d → ℝ) → ℤ))) (fun ρ => ℕ → ℕ → Flash (delta% (delta% ρ.1).2) → ℤ) (fun ρ i j y =>
    if h : i < Stage.rows (delta% (delta% ρ.1).2) then (delta% ((delta% ρ.2) ⟨i, h⟩ j).2) (posY y) else 0) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Fin (Stage.rows (delta% ρ.2)) → ℕ → Fin (Stage.tests (delta% ρ.2)) × ((Fin
    (Stage.e (delta% ρ.2)).d → ℝ) → ℤ)) (Choir p) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) c) (Verses p) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q8 := GermKit.U.standard Type
       have q40 := fun (q1 : ShelfModel.Stage) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℕ) :); have q38 := (fun
         (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _
         (Rows._proof_1 p) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Rows p) _ (fun i => Stage.rows (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ =>
         Fin ρ.2) _ _ q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (HFin (Rows p)) _ (fun i => Fin (Stage.rows (q2 i))) (@Transfer.Prog.models_empty q1) q7 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
         (tests._proof_1 p) _ q4 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (tests p) _ (fun i => Stage.tests (q2 i)) (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ =>
         Fin ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Tests p) _ (fun i => Fin (Stage.tests (q2 i))) (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
         (bands._proof_1 p) _ q4 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (bands p) _ (fun i => (Stage.e (q2 i)).d) (@Transfer.Prog.models_empty q1) q15 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ =>
         Fin ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Axes p) _ (fun i => Fin (Stage.e (q2 i)).d) (@Transfer.Prog.models_empty q1) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _
         (fixed ℝ) _ (fun i => ℝ) q18 (@Transfer.tr_std q1 Type ℝ) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Arr (Axes p) (fixed ℝ)) _
         (fun i => Fin (Stage.e (q2 i)).d → ℝ) (@Transfer.Prog.models_empty q1) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed ℤ) _ (fun i => ℤ) q21 (@Transfer.tr_std q1 Type ℤ) :);
         have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Arr (Arr (Axes p) (fixed ℝ)) (fixed ℤ)) _ (fun i => (Fin (Stage.e
         (q2 i)).d → ℝ) → ℤ) q14 q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (SAM.Play (Axes p) (Tests p)) _ (fun i => Fin (Stage.tests
         (q2 i)) × ((Fin (Stage.e (q2 i)).d → ℝ) → ℤ)) q10 q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Arr (fixed ℕ) (SAM.Play (Axes p)
         (Tests p))) _ (fun i => ℕ → Fin (Stage.tests (q2 i)) × ((Fin (Stage.e (q2 i)).d → ℝ) → ℤ)) q9 q27 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q28 :); have q37 := (fun (q30 : Reidx q1)
         (q31 : (i : ShelfModel.Sample) → Fin (Stage.rows (q2 (q30.run i))) → ℕ → Fin (Stage.tests (q2 (q30.run i))) × ((Fin (Stage.e (q2 (q30.run i))).d → ℝ) → ℤ)) (q32 : Rep q30.stage c q31) => have q33 := (Transfer.Prog.models_push _
         (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q30.run i)) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx q3 q30) :); have q34 := (@Transfer.Prog.models_push q30.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Fin
         (Stage.rows ρ.2) → ℕ → Fin (Stage.tests ρ.2) × ((Fin (Stage.e ρ.2).d → ℝ) → ℤ)) (Choir p) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) c (fun i => ⟨PUnit.unit, q2 (q30.run i)⟩) q31 q33 q32 :);
         have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Stanza ρ.2) _ _ q33 :); have q36 := (Transfer.Prog.fits _ (fun ρ => ℕ → ℕ → Flash ρ.1.2 → ℤ) (fun ρ i j y => if h : i < Stage.rows ρ.1.2 then (ρ.2 ⟨i, h⟩ j).2 (posY y) else 0) _
         (Verses p) _ q34 q35 :); (Transfer.doneBase q30.stage _ q36 :) :); (Transfer.discharge _ _ (Choir p) _ _ q29 q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q38 :)
       exact Transfer.doneClose _ _ q40))

def verseStory (f : Steps p) (t : Verses p) : Stories p := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Step (delta% ρ.2)) × Stanza (delta% (delta% ρ.1).2)) (fun ρ => Recipe (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Step.amp
  (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Step (delta% ρ.2)) (fun ρ => Stanza (delta% (delta% ρ.1).2)) (Verses p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step (delta% ρ.2))
  (Steps p) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) f) t) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p)) (by
                                                               (set_option backward.isDefEq.respectTransparency false in
                                                                have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q17 := (fun (q4 : Reidx q1)
                                                                  (q5 : (i : ShelfModel.Sample) → Step (q2 (q4.run i))) (q6 : Rep q4.stage f q5) => have q14 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Stanza (q2 (q4.run
                                                                  (q7.run i)))) (q9 : Rep q7.stage t q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q7.run i)))
                                                                  (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ (fun i => q5
                                                                  (q7.run i)) q10 (Rep.reidx q6 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Stanza ρ.1.2) (Verses p) _ t _ q8 q11 q9 :); have q13 := (Transfer.Prog.fits _
                                                                  (fun ρ => Recipe ρ.1.1.2) (fun ρ => Step.amp ρ.1.2 ρ.2) _ (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                  Stage) (fixed Stage) Transfer.Prog.empty p)) _ q12 (@Transfer.Prog.rep_readType _ _ _ _ _ q10) :); (Transfer.doneBase q7.stage _ q13 :) :);
                                                                  have q15 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                                                  have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Stanza ρ.2) _ _ q15 :); (Transfer.discharge _ _ _ _ _ q16 q14 :) :); have q18 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q18 :);
                                                                  (Transfer.discharge _ _ _ _ _ q19 q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q20 :)
                                                                exact Transfer.doneClose _ _ q22))

end

namespace Console

variable {p : (fixed Stage)} {V : C.Obj} (a : Console p V)

variable [track : Track p G]
open scoped Track SAM.Clock

variable (f : Steps p) (c : Choir p)

/-- Amplified recipe operator from a stanza for just this step. -/
def sing (t : Verses p) := a.run (verseStory f t) f

omit track in
theorem legal_sing : Legal a.sing := by unfold sing; exact fun I => plot_fun fun J r x a_1 => plot_fun fun J_1 r x_1 a_2 => Plot.app (Plot.app (legal_run a J_1) (Transfer.Prog.plot_read
                                          ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) × Stanza ρ.1.2) (fun ρ => Recipe ρ.1.1.2) (fun ρ => Step.amp ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ =>
                                          Stanza ρ.1.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) J_1) (Plot.app
                                          (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›))) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))

open IPred

private theorem block (i : HFin (Rows p)) (j : HFin (cols f)) :
    ((a.Z f).inc).comp ((a.rig f).eval (c i (hval j))) =
      ((a.backS (sendZ f i)).comp ((a.sing f (verse c)).comp (a.liftS (sendX f j)))).comp (a.X f).inc := by
  let s : Notes p := icomp (isnd (c i (hval j))) (poseY p)
  have e : a.run (note f s fullP) f =
      (a.backS (sendZ f i)).comp ((a.sing f (verse c)).comp (a.liftS (sendX f j))) := by
    apply a.sandwich
    unfold s
    (suffices q0 : ∀ {x13 : Stage}, ∀ (x14 : Step x13), ∀ (x15 : Fin (Stage.rows x13) → ℕ → Fin (Stage.tests x13) × ((Fin (Stage.e x13).d → ℝ) → ℤ)), ∀ (x16 : Fin (Rise.cols (Step.r x14))), ∀ (x17 : Fin (Stage.rows x13)), @And (Gate
       (Stage.stock x13) (Recipe.table (Step.amp x14 fun i j y => if h : i < Stage.rows x13 then (x15 ⟨i, h⟩ j).2 (posY y) else 0) x14)) (@And (Scalar (Stage.stock x13) (Switch.op (Step.plugX x14 x16))) (@And (Scalar (Stage.stock x13)
       (Switch.op (Switch.rev (Step.plugZ x14 x17)))) (@Eq (Gates x13) (Recipe.table (Recipe.filter (Step.solo x14 ((x15 x17 x16.val).2 ∘ posY)) fun x => True) x14) (Stock.post (Stage.stock x13) (Switch.op (Switch.rev (Step.plugZ x14 x17)))
       (Stock.pre (Stage.stock x13) (Recipe.table (Step.amp x14 fun i j y => if h : i < Stage.rows x13 then (x15 ⟨i, h⟩ j).2 (posY y) else 0) x14) (Switch.op (Step.plugX x14 x16))))))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q11 := GermKit.U.standard Type
        let q12 := HFin (Rows p)
        let q25 := Arr (Axes p) (fixed ℝ)
        let q29 := Arr q25 (fixed ℤ)
        let q32 := SAM.Play (Axes p) (Tests p)
        let q35 := Arr (fixed ℕ) q32
        let q55 := verseStory f (verse c)
        let q68 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
        let q69 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q68
        have q79 := fun (q56 : ShelfModel.Stage) => have q77 := (fun (q57 : ShelfModel.Sample → Stage) (q58 : Rep q56 p q57) => have q74 := (fun (q59 : Reidx q56) (q60 : (i : ShelfModel.Sample) → Step (q57 (q59.run i)))
          (q61 : Rep q59.stage f q60) => have q71 := (fun (q62 : Reidx q59.stage) (q63 : (i : ShelfModel.Sample) → Stanza (q57 (q59.run (q62.run i)))) (q64 : Rep q62.stage (verse c) q63) => have q65 := (Transfer.Prog.models_push _ (fun ρ =>
          Stage) (fixed Stage) _ p _ (fun i => q57 (q59.run (q62.run i))) (@Transfer.Prog.models_empty q62.stage) (Rep.reidx (Rep.reidx q58 q59) q62) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ (fun i =>
          q60 (q62.run i)) q65 (Rep.reidx q61 q62) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Stanza ρ.1.2) (Verses p) _ (verse c) _ q63 q66 q64 :); have q70 := (Transfer.Prog.fits _ (fun ρ => Recipe ρ.1.1.2) (fun ρ =>
          Step.amp ρ.1.2 ρ.2) _ q69 _ q67 (@Transfer.Prog.rep_readType _ _ _ _ _ q65) :); (Transfer.doneBase q62.stage _ q70 :) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q57 (q59.run i))
          (@Transfer.Prog.models_empty q59.stage) (Rep.reidx q58 q59) :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ => Stanza ρ.2) _ _ q72 :); (Transfer.discharge _ _ _ _ _ q73 q71 :) :); have q75 := (Transfer.Prog.models_push _
          (fun ρ => Stage) (fixed Stage) _ p _ q57 (@Transfer.Prog.models_empty q56) q58 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q75 :); (Transfer.discharge _ _ _ _ _ q76 q74 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q56 Type Stage) q77 :)
        have q115 := fun (q83 : ShelfModel.Stage) => have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q83) (@Transfer.tr_std q83 Type ℕ) :); have q113 := (fun
          (q84 : ShelfModel.Sample → Stage) (q85 : Rep q83 p q84) => have q86 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q84 (@Transfer.Prog.models_empty q83) q85 :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _
          (Rows._proof_1 p) _ q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Rows p) _ (fun i => Stage.rows (q84 i)) (@Transfer.Prog.models_empty q83) q87 :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Fin ρ.2) _ _ q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q12 _ (fun i => Fin (Stage.rows (q84 i))) (@Transfer.Prog.models_empty q83) q89 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _
          (Tests p) _ (fun i => Fin (Stage.tests (q84 i))) (@Transfer.Prog.models_empty q83) (@Transfer.Prog.rep_readType q83 _ _ _ _ (@Transfer.Prog.models_push q83 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q83)
          (@Transfer.Prog.rep_read q83 _ _ _ q68 _ (tests._proof_1 p) _ q86))) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (Axes p) _ (fun i => Fin (Stage.e (q84 i)).d) (@Transfer.Prog.models_empty q83)
          (@Transfer.Prog.rep_readType q83 _ _ _ _ (@Transfer.Prog.models_push q83 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q83) (@Transfer.Prog.rep_read q83 _ _ _ q68 _ (bands._proof_1 p) _ q86))) :);
          have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (fixed ℝ) _ (fun i => ℝ) q93 (@Transfer.tr_std q83 Type ℝ) :); have q95 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q94 :);
          have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q25 _ (fun i => Fin (Stage.e (q84 i)).d → ℝ) (@Transfer.Prog.models_empty q83) q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (fixed ℤ) _
          (fun i => ℤ) q96 (@Transfer.tr_std q83 Type ℤ) :); have q98 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q29 _ (fun i => (Fin (Stage.e
          (q84 i)).d → ℝ) → ℤ) q92 q98 :); have q100 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q32 _ (fun i => Fin (Stage.tests (q84 i)) × ((Fin
          (Stage.e (q84 i)).d → ℝ) → ℤ)) q91 q100 :); have q102 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q35 _ (fun i => ℕ → Fin (Stage.tests
          (q84 i)) × ((Fin (Stage.e (q84 i)).d → ℝ) → ℤ)) q90 q102 :); have q104 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q103 :); have q112 := (fun (q105 : Reidx q83) (q106 : (i : ShelfModel.Sample) → Fin (Stage.rows
          (q84 (q105.run i))) → ℕ → Fin (Stage.tests (q84 (q105.run i))) × ((Fin (Stage.e (q84 (q105.run i))).d → ℝ) → ℤ)) (q107 : Rep q105.stage c q106) => have q108 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _
          (fun i => q84 (q105.run i)) (@Transfer.Prog.models_empty q105.stage) (Rep.reidx q85 q105) :); have q109 := (Transfer.Prog.rep_readType _ (fun ρ => Stanza ρ.2) _ _ q108 :); have q110 := (@Transfer.Prog.models_push q105.stage
          ((_ : PUnit.{1}) × Stage) (fun ρ => Fin (Stage.rows ρ.2) → ℕ → Fin (Stage.tests ρ.2) × ((Fin (Stage.e ρ.2).d → ℝ) → ℤ)) (Choir p) q68 c (fun i => ⟨PUnit.unit, q84 (q105.run i)⟩) q106 q108 q107 :);
          have q111 := (Transfer.Prog.fits _ (fun ρ => ℕ → ℕ → Flash ρ.1.2 → ℤ) (fun ρ i j y => if h : i < Stage.rows ρ.1.2 then (ρ.2 ⟨i, h⟩ j).2 (posY y) else 0) _ (Verses p) _ q110 q109 :); (Transfer.doneBase q105.stage _ q111 :) :);
          (Transfer.discharge _ _ (Choir p) _ _ q104 q112 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q83 Type Stage) q113 :)
        let q122 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q68
        have q123 := @run._proof_1 p q55 f
        let q124 := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Recipe.table ρ.1.2 ρ.2) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ => Step ρ.1.2) (Steps p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q69 q68 q55) f) q122 q123
        let q127 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) q68
        let q130 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q68
        let q131 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q122 q68 q124
        have q132 := @liftS._proof_1 p (sendX f j)
        let q133 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Switch ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => Switch.op ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) q127 q68 (sendX f j)) q130 q132
        let q139 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q130 q131 q133
        have q140 := @backS._proof_1 p (sendZ f i)
        let q141 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Switch ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => Switch.op (Switch.rev ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) q127 q68
          (sendZ f i)) q130 q140
        let q143 := ieval (ieval c i) (hval j)
        let q144 := isnd q143
        let q145 := icomp q144 (poseY p)
        let q146 := note f q145 fullP
        have q147 := @icomp._proof_1 (Fuels p) q25 (fixed ℤ) q144 (poseY p)
        have q159 := @ieval._proof_1 (fixed ℕ) q32 (ieval c i) (hval j)
        have q183 := @run._proof_1 p q146 f
        have q200 := fun (q1 : ShelfModel.Stage) => have q198 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q195 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Step (q2 (q4.run i))) (q6 : Rep q4.stage f q5) =>
          have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _
          (Rows._proof_1 p) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Rows p) _ (fun i => Stage.rows (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q8 :); have q10 := (Transfer.Prog.rep_readType _
          (fun ρ => Fin ρ.2) _ _ q9 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q12 _ (fun i => Fin (Stage.rows (q2 (q4.run i)))) (@Transfer.Prog.models_empty q4.stage) q10 :); have q14 := (Transfer.Prog.models_push _
          (fun ρ => Type) q11 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage Type ℕ) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (tests._proof_1 p) _ q7 :);
          have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (tests p) _ (fun i => Stage.tests (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q15 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Fin ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (Tests p) _ (fun i => Fin (Stage.tests (q2 (q4.run i)))) (@Transfer.Prog.models_empty q4.stage) q17 :);
          have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (bands._proof_1 p) _ q7 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (bands p) _ (fun i => (Stage.e (q2 (q4.run i))).d)
          (@Transfer.Prog.models_empty q4.stage) q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (Axes p) _ (fun i => Fin (Stage.e (q2
          (q4.run i))).d) (@Transfer.Prog.models_empty q4.stage) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (fixed ℝ) _ (fun i => ℝ) q22 (@Transfer.tr_std q4.stage Type ℝ) :);
          have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q25 _ (fun i => Fin (Stage.e (q2 (q4.run i))).d → ℝ)
          (@Transfer.Prog.models_empty q4.stage) q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (fixed ℤ) _ (fun i => ℤ) q26 (@Transfer.tr_std q4.stage Type ℤ) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q29 _ (fun i => (Fin (Stage.e (q2 (q4.run i))).d → ℝ) → ℤ) q18 q28 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q30 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q32 _ (fun i => Fin (Stage.tests (q2 (q4.run i))) × ((Fin (Stage.e (q2 (q4.run i))).d → ℝ) → ℤ)) q14 q31 :);
          have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q35 _ (fun i => ℕ → Fin (Stage.tests (q2 (q4.run i))) × ((Fin (Stage.e (q2
          (q4.run i))).d → ℝ) → ℤ)) q13 q34 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q194 := (fun (q38 : Reidx q4.stage) (q39 : (i : ShelfModel.Sample) → Fin (Stage.rows (q2 (q4.run
          (q38.run i)))) → ℕ → Fin (Stage.tests (q2 (q4.run (q38.run i)))) × ((Fin (Stage.e (q2 (q4.run (q38.run i)))).d → ℝ) → ℤ)) (q40 : Rep q38.stage c q39) => have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@cols._proof_1 p f) _
          (@Transfer.Prog.models_push _ _ _ _ _ f _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q38.stage) (@Rep.reidx _ _ _ p _ (Rep.reidx q3 q4) q38)) (@Rep.reidx _ _ _ f q5 q6 q38)) :);
          have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (cols f) _ (fun i => Rise.cols (Step.r (q5 (q38.run i)))) (@Transfer.Prog.models_empty q38.stage) q41 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Fin ρ.2) _ _ q42 :); have q192 := (fun (q44 : Reidx q38.stage) (q45 : (i : ShelfModel.Sample) → Fin (Rise.cols (Step.r (q5 (q38.run (q44.run i)))))) (q46 : Rep q44.stage j q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ =>
          Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q38.run (q44.run i)))) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q38) q44) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _
          (Rows._proof_1 p) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Rows p) _ (fun i => Stage.rows (q2 (q4.run (q38.run (q44.run i))))) (@Transfer.Prog.models_empty q44.stage) q48 :);
          have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q49 :); have q190 := (fun (q51 : Reidx q44.stage) (q52 : (i : ShelfModel.Sample) → Fin (Stage.rows (q2 (q4.run (q38.run (q44.run (q51.run i))))))) =>
          let q54 := (q51.stage :); fun (q53 : Rep q54 i q52) => have q80 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q38) q44) q51 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2
          (q4.run (q38.run (q44.run (q51.run i))))) (@Transfer.Prog.models_empty q54) q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ (fun i => q5 (q38.run (q44.run (q51.run i)))) q81 (Rep.reidx
          (Rep.reidx (Rep.reidx q6 q38) q44) q51) :); have q116 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q115) _ (@Transfer.Prog.models_push q54 _ _ _ q68 c _ _ q81 (@Rep.reidx _ _ _ c _
          (@Rep.reidx _ _ _ c q39 q40 q44) q51)) :); have q117 := (@Transfer.Prog.models_push q54 ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Stanza ρ.1.2) (Verses p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ =>
          Step ρ.2) (Steps p) q68 f) (verse c) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q38.run (q44.run (q51.run i))))⟩, q5 (q38.run (q44.run (q51.run i)))⟩) (fun i i_1 j y => if h : i_1 < Stage.rows (q2 (q4.run (q38.run (q44.run
          (q51.run i))))) then (q39 (q44.run (q51.run i)) ⟨i_1, h⟩ j).2 (posY y) else 0) q82 q116 :); have q118 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q79) _ q117 :); have q119 := (@Transfer.Prog.models_push q54
          ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q69 q68 q55 (fun i => ⟨PUnit.unit, q2 (q4.run (q38.run (q44.run (q51.run i))))⟩) (fun i => Step.amp (q5 (q38.run (q44.run (q51.run i)))) fun i_1 j y => if h : i_1 < Stage.rows (q2
          (q4.run (q38.run (q44.run (q51.run i))))) then (q39 (q44.run (q51.run i)) ⟨i_1, h⟩ j).2 (posY y) else 0) q81 q118 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.2) (Steps p) _ f _ (fun i => q5 (q38.run (q44.run
          (q51.run i)))) q119 (Rep.reidx (Rep.reidx (Rep.reidx q6 q38) q44) q51) :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _ (@run._proof_1 p q55 f) _ q120 :); have q125 := (@Transfer.Prog.models_push q54 ((_ : PUnit.{1}) × Stage)
          (fun ρ => Gates ρ.2) q122 q68 q124 (fun i => ⟨PUnit.unit, q2 (q4.run (q38.run (q44.run (q51.run i))))⟩) (fun i => Recipe.table (Step.amp (q5 (q38.run (q44.run (q51.run i)))) fun i_1 j y => if h : i_1 < Stage.rows (q2 (q4.run
          (q38.run (q44.run (q51.run i))))) then (q39 (q44.run (q51.run i)) ⟨i_1, h⟩ j).2 (posY y) else 0) (q5 (q38.run (q44.run (q51.run i))))) (@Transfer.Prog.models_push q54 (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q54)
          (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q38) q44) q51)) q121 :); have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (@sendX._proof_1 p f j) _ (@Transfer.Prog.models_push q54 _ _ _ _ j _ _ q82
          (@Rep.reidx _ _ _ j q45 q46 q51)) :); have q128 := (@Transfer.Prog.models_push q54 ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) q127 q68 (sendX f j) (fun i => ⟨PUnit.unit, q2 (q4.run (q38.run (q44.run (q51.run i))))⟩) (fun i =>
          Step.plugX (q5 (q38.run (q44.run (q51.run i)))) (q45 (q51.run i))) q81 q126 :); have q129 := (Transfer.Prog.rep_read _ _ _ _ _ (@liftS._proof_1 p (sendX f j)) _ q128 :); have q134 := (@Transfer.Prog.models_push q54
          ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q130 q131 q133 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q38.run (q44.run (q51.run i))))⟩, Recipe.table (Step.amp (q5 (q38.run (q44.run (q51.run i))))
          fun i_1 j y => if h : i_1 < Stage.rows (q2 (q4.run (q38.run (q44.run (q51.run i))))) then (q39 (q44.run (q51.run i)) ⟨i_1, h⟩ j).2 (posY y) else 0) (q5 (q38.run (q44.run (q51.run i))))⟩) (fun i => Switch.op (Step.plugX (q5
          (q38.run (q44.run (q51.run i)))) (q45 (q51.run i)))) q125 q129 :); have q135 := (@Transfer.Prog.models_push q54 ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Fin (Stage.rows ρ.1.2)) q12 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p) q68 f) i (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q38.run (q44.run (q51.run i))))⟩, q5 (q38.run (q44.run (q51.run i)))⟩) q52 q82 q53 :);
          have q136 := (Transfer.Prog.rep_read _ _ _ _ _ (@sendZ._proof_1 p f i) _ q135 :); have q137 := (@Transfer.Prog.models_push q54 ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) q127 q68 (sendZ f i) (fun i => ⟨PUnit.unit, q2 (q4.run
          (q38.run (q44.run (q51.run i))))⟩) (fun i => Step.plugZ (q5 (q38.run (q44.run (q51.run i)))) (q52 i)) q81 q136 :); have q138 := (Transfer.Prog.rep_read _ _ _ _ _ (@backS._proof_1 p (sendZ f i)) _ q137 :);
          have q142 := (@Transfer.Prog.models_push q54 ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ => ChipScalar ρ.1.1.2) q130 q139 q141 (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q38.run (q44.run
          (q51.run i))))⟩, Recipe.table (Step.amp (q5 (q38.run (q44.run (q51.run i)))) fun i_1 j y => if h : i_1 < Stage.rows (q2 (q4.run (q38.run (q44.run (q51.run i))))) then (q39 (q44.run (q51.run i)) ⟨i_1, h⟩ j).2 (posY y) else 0) (q5
          (q38.run (q44.run (q51.run i))))⟩, Switch.op (Step.plugX (q5 (q38.run (q44.run (q51.run i)))) (q45 (q51.run i)))⟩) (fun i => Switch.op (Switch.rev (Step.plugZ (q5 (q38.run (q44.run (q51.run i)))) (q52 i)))) q134 q138 :);
          have q148 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (Axes p) _ (fun i => Fin (Stage.e (q2 (q4.run (q38.run (q44.run (q51.run i)))))).d) (@Transfer.Prog.models_empty q54) (@Transfer.Prog.rep_readType q54 _ _ _ _
          (@Transfer.Prog.models_push q54 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q54) (@Transfer.Prog.rep_read q54 _ _ _ q68 _ (bands._proof_1 p) _ q81))) :); have q149 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _
          (fixed ℝ) _ (fun i => ℝ) q148 (@Transfer.tr_std q54 Type ℝ) :); have q150 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q149 :); have q151 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (Fuels p) _ (fun i =>
          Flash (q2 (q4.run (q38.run (q44.run (q51.run i)))))) (@Transfer.Prog.models_empty q54) (@Transfer.Prog.rep_readType q54 _ _ q68 _ q81) :); have q152 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q25 _ (fun i => Fin
          (Stage.e (q2 (q4.run (q38.run (q44.run (q51.run i)))))).d → ℝ) q151 q150 :); have q153 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (fixed ℤ) _ (fun i => ℤ) q152 (@Transfer.tr_std q54 Type ℤ) :);
          have q154 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (Tests p) _ (fun i => Fin (Stage.tests (q2 (q4.run (q38.run (q44.run (q51.run i))))))) (@Transfer.Prog.models_empty q54) (@Transfer.Prog.rep_readType q54 _ _ _ _
          (@Transfer.Prog.models_push q54 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q54) (@Transfer.Prog.rep_read q54 _ _ _ q68 _ (tests._proof_1 p) _ q81))) :); have q155 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q11 _ q25 _ (fun i => Fin (Stage.e (q2 (q4.run (q38.run (q44.run (q51.run i)))))).d → ℝ) (@Transfer.Prog.models_empty q54) q150 :); have q156 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (fixed ℤ) _ (fun i =>
          ℤ) q155 (@Transfer.tr_std q54 Type ℤ) :); have q157 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q156 :); have q158 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q29 _ (fun i => (Fin (Stage.e (q2 (q4.run
          (q38.run (q44.run (q51.run i)))))).d → ℝ) → ℤ) q154 q157 :); have q160 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q12 _ (fun i => Fin (Stage.rows (q2 (q4.run (q38.run (q44.run (q51.run i)))))))
          (@Transfer.Prog.models_empty q54) (@Transfer.Prog.rep_readType q54 _ _ _ _ (@Transfer.Prog.models_push q54 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q54) (@Transfer.Prog.rep_read q54 _ _ _ q68 _
          (Rows._proof_1 p) _ q81))) :); have q161 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q54) (@Transfer.tr_std q54 Type ℕ) :); have q162 := (Transfer.Prog.models_push _
          (fun ρ => Type) q11 _ q32 _ (fun i => Fin (Stage.tests (q2 (q4.run (q38.run (q44.run (q51.run i)))))) × ((Fin (Stage.e (q2 (q4.run (q38.run (q44.run (q51.run i)))))).d → ℝ) → ℤ)) q161
          (@Transfer.Prog.rep_readType q54 _ _ _ _ q158) :); have q163 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q162 :); have q164 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q35 _ (fun i => ℕ → Fin (Stage.tests
          (q2 (q4.run (q38.run (q44.run (q51.run i)))))) × ((Fin (Stage.e (q2 (q4.run (q38.run (q44.run (q51.run i)))))).d → ℝ) → ℤ)) q160 q163 :); have q165 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q12 q35) _ c _
          (fun i => q39 (q44.run (q51.run i))) q164 (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c q39 q40 q44) q51) :); have q166 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q12 _ i _ q52 q165 q53 :);
          have q167 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q12 q35 c i) _ q166 :); have q168 := (@Transfer.Prog.models_push q54 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q35 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q11 Transfer.Prog.empty (fixed ℕ)) q32) (ieval c i) (fun i => ⟨⟨PUnit.unit, ℕ⟩, Fin (Stage.tests (q2 (q4.run (q38.run (q44.run
          (q51.run i)))))) × ((Fin (Stage.e (q2 (q4.run (q38.run (q44.run (q51.run i)))))).d → ℝ) → ℤ)⟩) (fun i => q39 (q44.run (q51.run i)) (q52 i)) q162 q167 :); have q169 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (cols f) j) _
          (@Transfer.Prog.models_push q54 _ _ _ _ j _ _ (@Transfer.Prog.models_push q54 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q54) (@Transfer.Prog.rep_read q54 _ _ _ _ _ (@cols._proof_1 p f) _ q82))
          (@Rep.reidx _ _ _ j q45 q46 q51)) :); have q170 := (@Transfer.Prog.models_push q54 ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
          (fun ρ => ρ.1.2 → ρ.2) q35 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q11 Transfer.Prog.empty (fixed ℕ)) q32) (ieval c i)) (hval j) (fun i =>
          ⟨⟨⟨PUnit.unit, ℕ⟩, Fin (Stage.tests (q2 (q4.run (q38.run (q44.run (q51.run i)))))) × ((Fin (Stage.e (q2 (q4.run (q38.run (q44.run (q51.run i)))))).d → ℝ) → ℤ)⟩, q39 (q44.run (q51.run i)) (q52 i)⟩) (fun i => (q45
          (q51.run i)).val) q168 q169 :); have q171 := (@Transfer.Prog.models_push q54 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (ProdObj (Tests p) q29) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q11
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q11 Transfer.Prog.empty (Tests p)) q29) q143 (fun i => ⟨⟨PUnit.unit, Fin (Stage.tests (q2 (q4.run (q38.run (q44.run (q51.run i))))))⟩, (Fin (Stage.e (q2 (q4.run (q38.run (q44.run
          (q51.run i)))))).d → ℝ) → ℤ⟩) (fun i => q39 (q44.run (q51.run i)) (q52 i) (q45 (q51.run i)).val) q158 (Transfer.Prog.rep_read _ _ _ _ _ q159 _ q170) :); have q172 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1
          (Tests p) q29 q143) _ q171 :); have q173 := (@Transfer.Prog.models_push q54 ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q29 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
          Type) q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q11 Transfer.Prog.empty (Fuels p)) q25) (fixed ℤ)) q144 (fun i => ⟨⟨⟨PUnit.unit, Flash (q2 (q4.run (q38.run
          (q44.run (q51.run i)))))⟩, Fin (Stage.e (q2 (q4.run (q38.run (q44.run (q51.run i)))))).d → ℝ⟩, ℤ⟩) (fun i => (q39 (q44.run (q51.run i)) (q52 i) (q45 (q51.run i)).val).2) q153 q172 :); have q174 := (Transfer.Prog.rep_read _ _ _ _ _
          (poseY._proof_1 p) _ q81 :); have q175 := (@Transfer.Prog.models_push q54 ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr (Fuels p) q25) (Transfer.Prog.push
          ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q29 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q11
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q11 Transfer.Prog.empty (Fuels p)) q25) (fixed ℤ)) q144) (poseY p) (fun i => ⟨⟨⟨⟨PUnit.unit, Flash (q2 (q4.run (q38.run (q44.run (q51.run i)))))⟩, Fin (Stage.e (q2 (q4.run (q38.run
          (q44.run (q51.run i)))))).d → ℝ⟩, ℤ⟩, (q39 (q44.run (q51.run i)) (q52 i) (q45 (q51.run i)).val).2⟩) (fun i => posY) q173 q174 :); have q176 := (@Transfer.Prog.models_push q54 ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ =>
          Flash ρ.1.2 → ℤ) (Notes p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p) q68 f) q145 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q38.run (q44.run (q51.run i))))⟩, q5 (q38.run (q44.run (q51.run i)))⟩)
          (fun i => (q39 (q44.run (q51.run i)) (q52 i) (q45 (q51.run i)).val).2 ∘ posY) q82 (Transfer.Prog.rep_read _ _ _ _ _ q147 _ q175) :); have q177 := (Transfer.Prog.rep_read _ _ _ _ _ (@fullP._proof_1 (Fuels p)) _ q151 :);
          have q178 := (@Transfer.Prog.models_push q54 ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) × (Flash ρ.1.2 → ℤ)) (fun ρ => Flash ρ.1.1.2 → Prop) (IPred (Fuels p)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2)
          (fun ρ => Flash ρ.1.2 → ℤ) (Notes p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p) q68 f) q145) fullP (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q38.run (q44.run (q51.run i))))⟩, q5 (q38.run (q44.run
          (q51.run i)))⟩, (q39 (q44.run (q51.run i)) (q52 i) (q45 (q51.run i)).val).2 ∘ posY⟩) (fun i x => True) q176 q177 :); have q179 := (Transfer.Prog.rep_read _ _ _ _ _ (@note._proof_1 p f q145 fullP) _ q178 :);
          have q180 := (@Transfer.Prog.models_push q54 ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q69 q68 q146 (fun i => ⟨PUnit.unit, q2 (q4.run (q38.run (q44.run (q51.run i))))⟩) (fun i => Recipe.filter (Step.solo (q5 (q38.run
          (q44.run (q51.run i)))) ((q39 (q44.run (q51.run i)) (q52 i) (q45 (q51.run i)).val).2 ∘ posY)) fun x => True) q81 q179 :); have q181 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.2) (Steps p) _ f _ (fun i => q5 (q38.run
          (q44.run (q51.run i)))) q180 (Rep.reidx (Rep.reidx (Rep.reidx q6 q38) q44) q51) :); have q182 := (Transfer.Prog.rep_read _ _ _ _ _ (@run._proof_1 p q146 f) _ q181 :); have q184 := (@Transfer.Prog.models_push q54
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) × ChipScalar ρ.1.1.2) (fun ρ => Gates ρ.1.1.1.2) q122 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ =>
          ChipScalar ρ.1.1.2) q130 q139 q141) (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Recipe.table ρ.1.2 ρ.2) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ => Step ρ.1.2) (Steps p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q69 q68 q146) f) q122 q183) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q38.run (q44.run
          (q51.run i))))⟩, Recipe.table (Step.amp (q5 (q38.run (q44.run (q51.run i)))) fun i_1 j y => if h : i_1 < Stage.rows (q2 (q4.run (q38.run (q44.run (q51.run i))))) then (q39 (q44.run (q51.run i)) ⟨i_1, h⟩ j).2 (posY y) else 0) (q5
          (q38.run (q44.run (q51.run i))))⟩, Switch.op (Step.plugX (q5 (q38.run (q44.run (q51.run i)))) (q45 (q51.run i)))⟩, Switch.op (Switch.rev (Step.plugZ (q5 (q38.run (q44.run (q51.run i)))) (q52 i)))⟩) (fun i => Recipe.table
          (Recipe.filter (Step.solo (q5 (q38.run (q44.run (q51.run i)))) ((q39 (q44.run (q51.run i)) (q52 i) (q45 (q51.run i)).val).2 ∘ posY)) fun x => True) (q5 (q38.run (q44.run (q51.run i))))) q142 q182 :);
          have q185 := (@Transfer.Prog.tr_readProp q54 ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) × ChipScalar ρ.1.1.2) × Gates ρ.1.1.1.2) (fun ρ => Gate (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 ∧ Scalar
          (Stage.stock ρ.1.1.1.1.2) ρ.1.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.1.2) ρ.1.2 ∧ ρ.2 = Stock.post (Stage.stock ρ.1.1.1.1.2) ρ.1.2 (Stock.pre (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 ρ.1.1.2)) (Transfer.Prog.push
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) × ChipScalar ρ.1.1.2) (fun ρ => Gates ρ.1.1.1.2) q122 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ =>
          ChipScalar ρ.1.1.2) q130 q139 q141) (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Recipe.table ρ.1.2 ρ.2) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ => Step ρ.1.2) (Steps p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q69 q68 q146) f) q122 q183)) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q38.run (q44.run
          (q51.run i))))⟩, Recipe.table (Step.amp (q5 (q38.run (q44.run (q51.run i)))) fun i_1 j y => if h : i_1 < Stage.rows (q2 (q4.run (q38.run (q44.run (q51.run i))))) then (q39 (q44.run (q51.run i)) ⟨i_1, h⟩ j).2 (posY y) else 0) (q5
          (q38.run (q44.run (q51.run i))))⟩, Switch.op (Step.plugX (q5 (q38.run (q44.run (q51.run i)))) (q45 (q51.run i)))⟩, Switch.op (Switch.rev (Step.plugZ (q5 (q38.run (q44.run (q51.run i)))) (q52 i)))⟩, Recipe.table (Recipe.filter
          (Step.solo (q5 (q38.run (q44.run (q51.run i)))) ((q39 (q44.run (q51.run i)) (q52 i) (q45 (q51.run i)).val).2 ∘ posY)) fun x => True) (q5 (q38.run (q44.run (q51.run i))))⟩) q184 :); have q188 := (fun (q186 : ShelfModel.Sample) =>
          @q0 (q2 (q4.run (q38.run (q44.run (q51.run q186))))) (q5 (q38.run (q44.run (q51.run q186)))) (q39 (q44.run (q51.run q186))) (q45 (q51.run q186)) (q52 q186) :); (Transfer.doneBase q54 _ (Transfer.finish _ _ q185 q188) :) :);
          (@Transfer.discharge.{0} q44.stage ShelfModel.Stage.first (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) × ChipScalar ρ.1.1.2) × Gates ρ.1.1.1.2) (fun ρ => Gate
          (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.1.2) ρ.1.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.1.2) ρ.1.2 ∧ ρ.2 = Stock.post (Stage.stock ρ.1.1.1.1.2) ρ.1.2 (Stock.pre (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 ρ.1.1.2))
          (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) × ChipScalar ρ.1.1.2) (fun ρ => Gates ρ.1.1.1.2) q122 (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ => ChipScalar ρ.1.1.2) q130 q139 q141) (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2) (fun ρ => Stock.Table
          (Stage.stock ρ.1.1.2)) (fun ρ => Recipe.table ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ => Step ρ.1.2) (Steps p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ =>
          Recipe ρ.2) q69 q68 q146) f) q122 q183))) q12 i (fun i => Fin (Stage.rows (q2 (q4.run (q38.run (q44.run i)))))) q50 q190 :) :); (Transfer.discharge _ _ (HFin (cols f)) _ _ q43 q192 :) :); (Transfer.discharge _ _
          (Choir p) _ _ q37 q194 :) :); have q196 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q197 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q196 :);
          (Transfer.discharge _ _ _ _ _ q197 q195 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q198 :)
        exact Transfer.doneClose _ _ q200); clear p a track f c block i j s; intro p f c j i)
    refine ⟨Recipe.gate .., Switch.scalar .., Switch.scalar .., ?_⟩
    rw [f.block_note, Recipe.full]
    simp [Function.comp_def]
  rw [←e]
  ext x; rw [Hom.comp_apply,Hom.comp_apply]
  exact a.shift_inc f s fullP x

/-- Array action recovered componentwise: harness, sing and read back
by output band switch inverses. -/
theorem readout (i : HFin (Rows p)) :
    (a.Z f).inc.comp ((Hom.eval _ i).comp ((a.rig f).run (cols f) c)) =
      (a.backS (sendZ f i)).comp ((a.sing f (verse c)).comp (a.harness f)) := by
  refine Hom.pi_left_ext (hA := by exact fun I => plot_fun fun J r x a_1 => legal_auto (Sub.obj (X a f)) J) ?_
  intro j
  ext x
  simp only [Hom.comp_apply,Hom.eval_apply,SAM.Rig.run,a.harness_single]
  rw [Hom.eval_pi (hA := by exact fun I => plot_fun fun J r x a_1 => legal_auto (Sub.obj (Z a f)) J)
    (hf := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_copi J) (legal_auto (HFin (cols f)) J)) (plot_proof fun i => Track.instSmallHFinCols G f)) (legal_auto (Sub.obj (Z a f)) J))
                (plot_fun fun J_1 r x a_2 => legal_auto (Sub.obj (X a f)) J_1)) (plot_fun fun J_1 r x_1 a_2 => Plot.app (SAM.Rig.legal_eval (rig a f) J_1) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_1) (legal_auto (fixed ℕ) J_1))
    (legal_auto (SAM.Play (Axes p) (Tests p)) J_1)) (Plot.app (legal_ieval_const c J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Transfer.Prog.plot_read
    ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty
    (cols f)) J_1) ‹Plot x_1›))))),Hom.copi_single (hA := by exact fun I => plot_fun fun J r x a_1 => legal_auto (Sub.obj (X a f)) J) (hf := by exact fun I => plot_fun fun J r x a_1 => Plot.app (SAM.Rig.legal_eval (rig a f) J) (Plot.app
    (legal_ieval_const (ieval c i) J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (cols f)) J) ‹Plot x›))))]
  simpa using Hom.congr (a.block f c i j) x

/-- Loss on head at most kernel length of array. -/
theorem verse_bound :
    (a.head f ⊓ (a.sing f (verse c)).ker).dim ≤ ((a.rig f).run (cols f) c).ker.dim := by
  apply le_trans _ (Hom.dim_image_le (a.harness f) _)
  apply Sub.dim_mono
  rw [Sub.le_iff, ← a.harness_range]
  intro x hx
  rw [Sub.mem_inf,Hom.mem_range,Hom.mem_ker] at hx
  obtain ⟨⟨y,rfl⟩,hy⟩ := hx
  apply Hom.mem_image_of_mem
  rw [Hom.mem_ker]
  ext i
  apply (a.Z f).inc_injective
  simpa [hy] using Hom.congr (a.readout f c i) y

end Console
end OAI.NumberTheory.EllipticRank.Geo
