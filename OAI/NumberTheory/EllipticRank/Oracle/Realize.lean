-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Oracle.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth

namespace Oracle

/-!
## Realizing the oracle by internal forms

'Eventually' we can realize the evaluations for given readers and honor
given tickets (when full). Convenient when combining a few requests.
-/

/-! ### Realizations -/

def applyForm (σ : Hy Form) (f : Read) : ℝˢ := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Form) × (World → ℝ)) (fun ρ => ℝ) (fun ρ => DFunLike.coe (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Form) (fun ρ =>
  World → ℝ) Read (Transfer.Prog.push PUnit.{1} (fun ρ => Form) (fixed Form) Transfer.Prog.empty σ) f) (fixed ℝ) (by
                                                   (set_option backward.isDefEq.respectTransparency false in
                                                    have q15 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q1)
                                                      (@Transfer.tr_std q1 Type World) :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q4 (@Transfer.tr_std q1 Type ℝ) :);
                                                      have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q13 := (fun (q2 : ShelfModel.Sample → Form) (q3 : Rep q1 σ q2) => have q9 := (Transfer.Prog.models_push _
                                                      (fun ρ => Form) (fixed Form) _ σ _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q12 := (fun (q7 : ShelfModel.Sample → World → ℝ) (q8 : Rep q1 f q7) =>
                                                      have q10 := (Transfer.Prog.models_push _ (fun ρ => World → ℝ) Read _ f _ q7 q9 q8 :); have q11 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) _ (fixed ℝ) _ q10
                                                      (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q11 :) :); (Transfer.dischargeFixed _ _ Read _ _ q6 q12 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Form) q13 :)
                                                    exact Transfer.doneClose _ _ q15))

def Normal (σ : Hy Form) := Transfer.Prog.readProp ((_ : PUnit.{1}) × Form) (fun ρ => Supports (delta% ρ.2) fun x => True) (Transfer.Prog.push PUnit.{1} (fun ρ => Form) (fixed Form) Transfer.Prog.empty σ)

def Honors (σ : Hy Form) (t : Worlds) :=
  Transfer.Prog.readProp ((_ : (_ : (_ : PUnit.{1}) × Form) × ℝ) × World) (fun ρ => Supports (delta% (delta% (delta% ρ.1).1).2) fun w => Nat.cast (Finset.card w) ≤ (delta% (delta% ρ.1).2) ∧ (delta% ρ.2) ⊆ w) (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × Form) × ℝ) (fun ρ => World) Worlds (Transfer.Prog.push ((_ : PUnit.{1}) × Form) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Form) (fixed Form) Transfer.Prog.empty σ) width) t)

theorem Honors.mono {σ : Hy Form} {t t' : Worlds}
    (h : Honors σ t') (ss : (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × World) × World) (fun ρ => (delta% (delta% ρ.1).2) ⊆ (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × World) (fun ρ => World) Worlds
      (Transfer.Prog.push PUnit.{1} (fun ρ => World) Worlds Transfer.Prog.empty t) t'))) : Honors σ t := by
  unfold Honors at *
  (suffices q0 : ∀ {σ : Form} (capture : ℝ) {t' : World}, (Supports σ fun w => Nat.cast (Finset.card w) ≤ capture ∧ t' ⊆ w) → ∀ {t : World}, t ⊆ t' → Supports σ fun w => Nat.cast (Finset.card w) ≤ capture ∧ t ⊆ w from (by
      set_option backward.isDefEq.respectTransparency false in
      have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → Form) (q3 : Rep q1 σ q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Form) (fixed Form) _ σ _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q34 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 width q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ width _ q4 q8 q5 :); have q32 := (fun (q6 : ShelfModel.Sample → World) (q7 : Rep q1 t' q6) =>
        have q10 := (Transfer.Prog.models_push _ (fun ρ => World) Worlds _ t' _ q6 q9 q7 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => Supports ρ.1.1.2 fun w => Nat.cast (Finset.card w) ≤ ρ.1.2 ∧ ρ.2 ⊆ w) _ _ q10 :);
        have q31 := (fun (q12 : Reidx q1) (q13 : ∀ (i : ShelfModel.Sample), Supports (q2 (q12.run i)) fun w => Nat.cast (Finset.card w) ≤ q4 (q12.run i) ∧ q6 (q12.run i) ⊆ w) => have q29 := (fun (q14 : ShelfModel.Sample → World)
        (q15 : Rep q12.stage t q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => World) Worlds _ t _ q14 (@Transfer.Prog.models_empty q12.stage) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => World) Worlds _ t' _
        (fun i => q6 (q12.run i)) q16 (Rep.reidx q7 q12) :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ⊆ ρ.2) _ _ q17 :); have q28 := (fun (q19 : Reidx q12.stage) (q20 : ∀ (i : ShelfModel.Sample), q14 (q19.run i) ⊆ q6
        (q12.run (q19.run i))) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Form) (fixed Form) _ σ _ (fun i => q2 (q12.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q3 q12) q19) :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ width _ (fun i => q4 (q12.run (q19.run i))) q21 (Rep.reidx (Rep.reidx q5 q12) q19) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => World) Worlds _ t _
        (fun i => q14 (q19.run i)) q22 (Rep.reidx q15 q19) :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => Supports ρ.1.1.2 fun w => Nat.cast (Finset.card w) ≤ ρ.1.2 ∧ ρ.2 ⊆ w) _ _ q23 :); have q26 := (fun
        (q25 : ShelfModel.Sample) => q0 _ (q13 (q19.run q25)) (q20 q25) :); (Transfer.doneBase q19.stage _ (Transfer.finish _ _ q24 q26) :) :); (Transfer.dischargeProof _ _ _ ss _ q18 q28 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q12.stage Type World) q29 :) :); (Transfer.dischargeProof _ _ _ h _ q11 q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type World) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℝ) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Form) q36 :)
      exact Transfer.doneClose _ _ q38); clear σ t t' h ss; intro σ capture t' h t ss)
  exact h.mono (fun _ p => ⟨p.1,ss.trans p.2⟩)

namespace Observer
variable {full : Prop} (ω : Observer full) {I : Obj}

def Realizes (σ : Hy Form) (s : Hy (Finset Reader)) (t : Worlds) :=
  Normal σ ∧ (full → Honors σ t) ∧
  ∀ f : Read, (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Finset Reader) × (World → ℝ)) (fun ρ => (delta% ρ.2) ∈ (delta% (delta% ρ.1).2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Finset Reader) (fun ρ => World → ℝ) Read
    (Transfer.Prog.push PUnit.{1} (fun ρ => Finset Reader) (fixed (Finset Reader)) Transfer.Prog.empty s) f)) → ω.eval f = applyForm σ f

theorem Realizes.mono {σ : Hy Form} {s s' : Hy (Finset Reader)} {t t' : Worlds}
    (h : ω.Realizes σ s' t') (ss : (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Finset Reader) × Finset Reader) (fun ρ => (delta% (delta% ρ.1).2) ⊆ (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Finset Reader) (fun ρ =>
      Finset Reader) (fixed (Finset Reader)) (Transfer.Prog.push PUnit.{1} (fun ρ => Finset Reader) (fixed (Finset Reader)) Transfer.Prog.empty s) s'))) (
                                               st : (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × World) × World) (fun ρ => (delta% (delta% ρ.1).2) ⊆ (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × World) (fun ρ => World) Worlds
                                                 (Transfer.Prog.push PUnit.{1} (fun ρ => World) Worlds Transfer.Prog.empty t) t'))) : ω.Realizes σ s t := by
  refine ⟨h.1,fun g => (h.2.1 g).mono st,fun f hf => h.2.2 f ?_⟩
  (suffices q0 : ∀ {x13 : Finset Reader}, ∀ {x14 : Finset Reader}, (x13 ⊆ x14) → ∀ (x16 : World → ℝ), x16 ∈ x13 → x16 ∈ x14 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q34 := fun (q1 : ShelfModel.Stage) => have q32 := (fun (q2 : ShelfModel.Sample → Finset Reader) (q3 : Rep q1 s q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) (fixed (Finset Reader)) _ s _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q30 := (fun (q4 : ShelfModel.Sample → Finset Reader) (q5 : Rep q1 s' q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) (fixed (Finset Reader)) _ s' _ q4 q6 q5 :);
        have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ⊆ ρ.2) _ _ q7 :); have q29 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) ⊆ q4 (q9.run i)) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std q9.stage Type World) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _
        (fun i => ℝ) q11 (@Transfer.tr_std q9.stage Type ℝ) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) (fixed (Finset Reader)) _ s _
        (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q28 := (fun (q14 : ShelfModel.Sample → World → ℝ) (q15 : Rep q9.stage f q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ =>
        World → ℝ) Read _ f _ q14 q16 q15 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q17 :); have q27 := (fun (q19 : Reidx q9.stage) (q20 : ∀ (i : ShelfModel.Sample), q14 (q19.run i) ∈ q2 (q9.run
        (q19.run i))) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) (fixed (Finset Reader)) _ s' _ (fun i => q4 (q9.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q5 q9) q19) :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => World → ℝ) Read _ f _ (fun i => q14 (q19.run i)) q21 (Rep.reidx q15 q19) :); have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q22 :); have q25 := (fun
        (q24 : ShelfModel.Sample) => q0 (q10 (q19.run q24)) _ (q20 q24) :); (Transfer.doneBase q19.stage _ (Transfer.finish _ _ q23 q25) :) :); (Transfer.dischargeProof _ _ _ hf _ q18 q27 :) :);
        (Transfer.dischargeFixed _ _ Read _ _ q13 q28 :) :); (Transfer.dischargeProof _ _ _ ss _ q8 q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Finset Reader)) q30 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Finset Reader)) q32 :)
      exact Transfer.doneClose _ _ q34); clear s s' h ss f hf; intro s s' ss f hf)
  exact ss hf

def realizations : Filter (Hy Form) where
  sets := {p | ∃ s t, Fits s ∧ Fits t ∧ ∀ σ, ω.Realizes σ s t → p σ}
  univ_sets := ⟨_,_,fits_empty,fits_empty,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨s,t,hs,ht,h⟩ ss
    exact ⟨s,t,hs,ht,fun σ r => ss (h σ r)⟩
  inter_sets := by
    classical
    rintro _ _ ⟨s,t,hs,ht,h⟩ ⟨s',t',hs',ht',h'⟩
    refine ⟨_,_,hs.union hs', ht.union ht', fun σ r =>
      ⟨h σ (r.mono ω ?_ ?_), h' σ (r.mono ω ?_ ?_)⟩⟩
    all_goals (first
               | (suffices q0 : ∀ (s s' : Finset Reader), s ⊆ s ∪ s' from (by
                     set_option backward.isDefEq.respectTransparency false in
                     let q4 := fixed (Finset Reader)
                     have q20 := fun (q8 : ShelfModel.Stage) => have q18 := (fun (q9 : ShelfModel.Sample → Finset Reader) (q10 : Rep q8 s q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) q4 _ s _ q9
                       (@Transfer.Prog.models_empty q8) q10 :); have q16 := (fun (q11 : ShelfModel.Sample → Finset Reader) (q12 : Rep q8 s' q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) q4 _ s' _ q11 q13 q12 :);
                       have q15 := (Transfer.Prog.fits _ (fun ρ => Finset Reader) (fun ρ => ρ.1.2 ∪ ρ.2) _ q4 _ q14 (@Transfer.tr_std q8 Type (Finset Reader)) :); (Transfer.doneBase q8 _ q15 :) :); (Transfer.dischargeFixed _ _ _ _ _
                       (@Transfer.tr_std q8 Type (Finset Reader)) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type (Finset Reader)) q18 :)
                     let q23 := Transfer.Prog.push ((_ : PUnit.{1}) × Finset Reader) (fun ρ => Finset Reader) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Finset Reader) q4 Transfer.Prog.empty s) s'
                     have q24 := Transfer.doneClose _ _ q20
                     have q34 := fun (q1 : ShelfModel.Stage) => have q32 := (fun (q2 : ShelfModel.Sample → Finset Reader) (q3 : Rep q1 s q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) q4 _ s _ q2
                       (@Transfer.Prog.models_empty q1) q3 :); have q30 := (fun (q5 : ShelfModel.Sample → Finset Reader) (q6 : Rep q1 s' q5) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) q4 _ s' _ q5 q7 q6 :);
                       have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q20) _ q21 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) q4 _ (Transfer.Prog.read
                       ((_ : (_ : PUnit.{1}) × Finset Reader) × Finset Reader) (fun ρ => Finset Reader) (fun ρ => ρ.1.2 ∪ ρ.2) q23 q4 q24) _ (fun i => q2 i ∪ q5 i) q7 q22 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                       ρ.1.2 ⊆ ρ.2) _ _ q25 :); have q28 := (fun (q27 : ShelfModel.Sample) => q0 (q2 q27) (q5 q27) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q26 q28) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type
                       (Finset Reader)) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Finset Reader)) q32 :)
                     exact Transfer.doneClose _ _ q34); clear s hs h s' hs' h' r; intro s s')
               | (suffices q0 : ∀ (t t' : Finset Ticket), t ⊆ t ∪ t' from (by
                     set_option backward.isDefEq.respectTransparency false in
                     let q4 := fixed (Finset Ticket)
                     have q20 := fun (q8 : ShelfModel.Stage) => have q18 := (fun (q9 : ShelfModel.Sample → Finset Ticket) (q10 : Rep q8 t q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Finset Ticket) q4 _ t _ q9
                       (@Transfer.Prog.models_empty q8) q10 :); have q16 := (fun (q11 : ShelfModel.Sample → Finset Ticket) (q12 : Rep q8 t' q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Finset Ticket) q4 _ t' _ q11 q13 q12 :);
                       have q15 := (Transfer.Prog.fits _ (fun ρ => Finset Ticket) (fun ρ => ρ.1.2 ∪ ρ.2) _ q4 _ q14 (@Transfer.tr_std q8 Type (Finset Ticket)) :); (Transfer.doneBase q8 _ q15 :) :); (Transfer.dischargeFixed _ _ _ _ _
                       (@Transfer.tr_std q8 Type (Finset Ticket)) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type (Finset Ticket)) q18 :)
                     let q24 := Transfer.Prog.push ((_ : PUnit.{1}) × Finset Ticket) (fun ρ => Finset Ticket) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Finset Ticket) q4 Transfer.Prog.empty t) t'
                     have q25 := Transfer.doneClose _ _ q20
                     have q35 := fun (q1 : ShelfModel.Stage) => have q33 := (fun (q2 : ShelfModel.Sample → Finset Ticket) (q3 : Rep q1 t q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => World) Worlds _ t _ q2
                       (@Transfer.Prog.models_empty q1) q3 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Finset Ticket) q4 _ t _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q31 := (fun (q5 : ShelfModel.Sample → Finset Ticket)
                       (q6 : Rep q1 t' q5) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Finset Ticket) q4 _ t' _ q5 q21 q6 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q20) _ q22 :);
                       have q26 := (Transfer.Prog.models_push _ (fun ρ => World) Worlds _ (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Finset Ticket) × Finset Ticket) (fun ρ => Finset Ticket) (fun ρ => ρ.1.2 ∪ ρ.2) q24 q4 q25) _ (fun i =>
                       q2 i ∪ q5 i) q7 q23 :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ⊆ ρ.2) _ _ q26 :); have q29 := (fun (q28 : ShelfModel.Sample) => q0 (q2 q28) (q5 q28) :); (Transfer.doneBase q1 _
                       (Transfer.finish _ _ q27 q29) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Finset Ticket)) q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Finset Ticket)) q33 :)
                     exact Transfer.doneClose _ _ q35); clear t ht h t' ht' h' r; intro t t')
               | (suffices q0 : ∀ (s' s : Finset Reader), s' ⊆ s ∪ s' from (by
                     set_option backward.isDefEq.respectTransparency false in
                     let q4 := fixed (Finset Reader)
                     have q20 := fun (q8 : ShelfModel.Stage) => have q18 := (fun (q9 : ShelfModel.Sample → Finset Reader) (q10 : Rep q8 s q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) q4 _ s _ q9
                       (@Transfer.Prog.models_empty q8) q10 :); have q16 := (fun (q11 : ShelfModel.Sample → Finset Reader) (q12 : Rep q8 s' q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) q4 _ s' _ q11 q13 q12 :);
                       have q15 := (Transfer.Prog.fits _ (fun ρ => Finset Reader) (fun ρ => ρ.1.2 ∪ ρ.2) _ q4 _ q14 (@Transfer.tr_std q8 Type (Finset Reader)) :); (Transfer.doneBase q8 _ q15 :) :); (Transfer.dischargeFixed _ _ _ _ _
                       (@Transfer.tr_std q8 Type (Finset Reader)) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type (Finset Reader)) q18 :)
                     let q24 := Transfer.Prog.push ((_ : PUnit.{1}) × Finset Reader) (fun ρ => Finset Reader) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Finset Reader) q4 Transfer.Prog.empty s) s'
                     have q25 := Transfer.doneClose _ _ q20
                     have q35 := fun (q1 : ShelfModel.Stage) => have q33 := (fun (q2 : ShelfModel.Sample → Finset Reader) (q3 : Rep q1 s' q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) q4 _ s' _ q2
                       (@Transfer.Prog.models_empty q1) q3 :); have q31 := (fun (q5 : ShelfModel.Sample → Finset Reader) (q6 : Rep q1 s q5) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) q4 _ s _ q5
                       (@Transfer.Prog.models_empty q1) q6 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) q4 _ s' _ q2 q21 q3 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q20) _ q22 :);
                       have q26 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) q4 _ (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Finset Reader) × Finset Reader) (fun ρ => Finset Reader) (fun ρ => ρ.1.2 ∪ ρ.2) q24 q4 q25) _
                       (fun i => q5 i ∪ q2 i) q7 q23 :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ⊆ ρ.2) _ _ q26 :); have q29 := (fun (q28 : ShelfModel.Sample) => q0 (q2 q28) (q5 q28) :); (Transfer.doneBase q1 _
                       (Transfer.finish _ _ q27 q29) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Finset Reader)) q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Finset Reader)) q33 :)
                     exact Transfer.doneClose _ _ q35); clear s hs h s' hs' h' r; intro s' s)
               | (suffices q0 : ∀ (t' t : Finset Ticket), t' ⊆ t ∪ t' from (by
                     set_option backward.isDefEq.respectTransparency false in
                     let q4 := fixed (Finset Ticket)
                     have q20 := fun (q8 : ShelfModel.Stage) => have q18 := (fun (q9 : ShelfModel.Sample → Finset Ticket) (q10 : Rep q8 t q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Finset Ticket) q4 _ t _ q9
                       (@Transfer.Prog.models_empty q8) q10 :); have q16 := (fun (q11 : ShelfModel.Sample → Finset Ticket) (q12 : Rep q8 t' q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Finset Ticket) q4 _ t' _ q11 q13 q12 :);
                       have q15 := (Transfer.Prog.fits _ (fun ρ => Finset Ticket) (fun ρ => ρ.1.2 ∪ ρ.2) _ q4 _ q14 (@Transfer.tr_std q8 Type (Finset Ticket)) :); (Transfer.doneBase q8 _ q15 :) :); (Transfer.dischargeFixed _ _ _ _ _
                       (@Transfer.tr_std q8 Type (Finset Ticket)) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type (Finset Ticket)) q18 :)
                     let q24 := Transfer.Prog.push ((_ : PUnit.{1}) × Finset Ticket) (fun ρ => Finset Ticket) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Finset Ticket) q4 Transfer.Prog.empty t) t'
                     have q25 := Transfer.doneClose _ _ q20
                     have q35 := fun (q1 : ShelfModel.Stage) => have q33 := (fun (q2 : ShelfModel.Sample → Finset Ticket) (q3 : Rep q1 t' q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => World) Worlds _ t' _ q2
                       (@Transfer.Prog.models_empty q1) q3 :); have q31 := (fun (q5 : ShelfModel.Sample → Finset Ticket) (q6 : Rep q1 t q5) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Finset Ticket) q4 _ t _ q5
                       (@Transfer.Prog.models_empty q1) q6 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Finset Ticket) q4 _ t' _ q2 q21 q3 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q20) _ q22 :);
                       have q26 := (Transfer.Prog.models_push _ (fun ρ => World) Worlds _ (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Finset Ticket) × Finset Ticket) (fun ρ => Finset Ticket) (fun ρ => ρ.1.2 ∪ ρ.2) q24 q4 q25) _ (fun i =>
                       q5 i ∪ q2 i) q7 q23 :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ⊆ ρ.2) _ _ q26 :); have q29 := (fun (q28 : ShelfModel.Sample) => q0 (q2 q28) (q5 q28) :); (Transfer.doneBase q1 _
                       (Transfer.finish _ _ q27 q29) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Finset Ticket)) q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Finset Ticket)) q33 :)
                     exact Transfer.doneClose _ _ q35); clear t ht h t' ht' h' r; intro t' t)); simp

instance : ω.realizations.NeBot := by
  constructor
  intro g
  have : (∅ : Set _) ∈ ω.realizations := by rw [g]; simp
  obtain ⟨s,t,hs,ht,h⟩ := this
  obtain ⟨σ,r⟩ := ω.realize s t hs ht
  exact h σ r

open Filter

theorem normal : ∀ᶠ σ in ω.realizations, Normal σ :=
  ⟨_,_,fits_empty,fits_empty,fun _ r => r.1⟩

theorem honors (h : full) {t : Worlds} (ht : Fits t) : ∀ᶠ σ in ω.realizations, Honors σ t :=
  ⟨_,t,fits_empty,ht,fun _ r => r.2.1 h⟩

/-- Eventual realization for a reader. -/
theorem see (f : Read) : ∀ᶠ σ in ω.realizations, ω.eval f = applyForm σ f :=
  ⟨_,_,fits_singleton ((Transfer.Prog.read ((_ : PUnit.{1}) × (World → ℝ)) (fun ρ => World → ℝ) (fun ρ => (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => World → ℝ) Read Transfer.Prog.empty f) (fixed Reader) (by
                           (set_option backward.isDefEq.respectTransparency false in
                            have q10 := fun (q1 : ShelfModel.Stage) => have q2 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q1)
                              (@Transfer.tr_std q1 Type World) :); have q3 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q2 (@Transfer.tr_std q1 Type ℝ) :);
                              have q4 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q3 :); have q9 := (fun (q5 : ShelfModel.Sample → World → ℝ) (q6 : Rep q1 f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ =>
                              World → ℝ) Read _ f _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => World → ℝ) (fun ρ => ρ.2) _ (fixed Reader) _ q7 (@Transfer.tr_std q1 Type Reader) :);
                              (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ Read _ _ q4 q9 :)
                            exact Transfer.doneClose _ _ q10))) : Hy Reader),fits_empty,fun _ r => r.2.2 f (by (suffices q0 : ∀ (f : World → ℝ), Membership.mem (γ := Finset Reader) {f} f from (by
                                                                                                                   set_option backward.isDefEq.respectTransparency false in
                                                                                                                   let q10 := Transfer.Prog.push PUnit.{1} (fun ρ => World → ℝ) Read Transfer.Prog.empty f
                                                                                                                   have q20 := fun (q11 : ShelfModel.Stage) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                                                     (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q11)
                                                                                                                     (@Transfer.tr_std q11 Type World) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                                                                                                     (fixed ℝ) _ (fun i => ℝ) q12 (@Transfer.tr_std q11 Type ℝ) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                                                     ρ.1.2 → ρ.2) _ _ q13 :); have q19 := (fun (q15 : ShelfModel.Sample → World → ℝ) (q16 : Rep q11 f q15) =>
                                                                                                                     have q17 := (Transfer.Prog.models_push _ (fun ρ => World → ℝ) Read _ f _ q15 (@Transfer.Prog.models_empty q11) q16 :);
                                                                                                                     have q18 := (Transfer.Prog.fits _ (fun ρ => World → ℝ) (fun ρ => ρ.2) _ (fixed Reader) _ q17
                                                                                                                     (@Transfer.tr_std q11 Type Reader) :); (Transfer.doneBase q11 _ q18 :) :); (Transfer.dischargeFixed _ _ Read _ _ q14 q19 :)
                                                                                                                   have q21 := Transfer.doneClose _ _ q20
                                                                                                                   let q22 := Transfer.Prog.read ((_ : PUnit.{1}) × (World → ℝ)) (fun ρ => World → ℝ) (fun ρ => ρ.2) q10 (fixed Reader) q21
                                                                                                                   have q27 := fun (q7 : ShelfModel.Stage) => have q25 := (fun (q8 : ShelfModel.Sample → Reader) (q9 : Rep q7 q22 q8) =>
                                                                                                                     have q23 := (Transfer.Prog.models_push _ (fun ρ => Reader) (fixed Reader) _ q22 _ q8
                                                                                                                     (@Transfer.Prog.models_empty q7) q9 :); have q24 := (Transfer.Prog.fits _ (fun ρ => Finset Reader) (fun ρ => {ρ.2}) _
                                                                                                                     (fixed (Finset Reader)) _ q23 (@Transfer.tr_std q7 Type (Finset Reader)) :); (Transfer.doneBase q7 _ q24 :) :);
                                                                                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type Reader) q25 :)
                                                                                                                   let q31 := Transfer.Prog.push PUnit.{1} (fun ρ => Reader) (fixed Reader) Transfer.Prog.empty q22
                                                                                                                   have q32 := Transfer.doneClose _ _ q27
                                                                                                                   have q39 := fun (q1 : ShelfModel.Stage) => have q2 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                                                     (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type World) :);
                                                                                                                     have q3 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q2
                                                                                                                     (@Transfer.tr_std q1 Type ℝ) :); have q4 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q3 :);
                                                                                                                     have q38 := (fun (q5 : ShelfModel.Sample → World → ℝ) (q6 : Rep q1 f q5) => have q28 := (Transfer.Prog.models_push _
                                                                                                                     (fun ρ => World → ℝ) Read _ f _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q29 := (Transfer.Prog.models_push _
                                                                                                                     (fun ρ => Reader) (fixed Reader) _ q22 _ (fun i => q5 i) (@Transfer.Prog.models_empty q1)
                                                                                                                     (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q28) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                                                     (Transfer.doneClose _ _ q27) _ q29 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) (fixed
                                                                                                                     (Finset Reader)) _ (Transfer.Prog.read ((_ : PUnit.{1}) × Reader) (fun ρ => Finset Reader) (fun ρ => {ρ.2}) q31 (fixed
                                                                                                                     (Finset Reader)) q32) _ (fun i => {q5 i}) (@Transfer.Prog.models_empty q1) q30 :); have q34 := (Transfer.Prog.models_push _
                                                                                                                     (fun ρ => World → ℝ) Read _ f _ q5 q33 q6 :); have q35 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q34 :);
                                                                                                                     have q37 := (Transfer.finish _ _ q35 (fun (q36 : ShelfModel.Sample) => q0 (q5 q36)) :); (Transfer.doneBase q1 _ q37 :) :);
                                                                                                                     (Transfer.dischargeFixed _ _ Read _ _ q4 q38 :)
                                                                                                                   exact Transfer.doneClose _ _ q39); clear f r; intro f); simp)⟩

/-- Eventual realization for a Testable list of readers. -/
theorem seeAll [Testable I] (f : I ⟶ᵢ Read) :
    ∀ᶠ σ in ω.realizations, ∀ i, ω.eval (f i) = applyForm σ (f i) := by
  obtain ⟨s,hs,h⟩ := fits_range ((Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type _) × ((delta% ρ.2) → World → ℝ)) (fun ρ => (delta% (delta% ρ.1).2) → World → ℝ) (fun ρ => (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _)
    (fun ρ => (delta% ρ.2) → World → ℝ) (Arr I Read) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) f) (Arr I (fixed Reader)) (by
                                     (set_option backward.isDefEq.respectTransparency false in
                                      have q21 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q1)
                                        (@Transfer.tr_std q1 Type World) :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q5 (@Transfer.tr_std q1 Type ℝ) :);
                                        have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q19 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ =>
                                        Type _) (GermKit.U.standard (Type _)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i =>
                                        World → ℝ) q4 q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q18 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → q2 (q10.run i) → World → ℝ)
                                        (q12 : Rep q10.stage f q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q10.run i)) (@Transfer.Prog.models_empty q10.stage)
                                        (Rep.reidx q3 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Reader) _ (fun i => Reader) q13 (@Transfer.tr_std q10.stage Type Reader) :);
                                        have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → World → ℝ) (Arr I Read) _ f _ q11 q13 q12 :);
                                        have q17 := (@Transfer.Prog.fits q10.stage ((ρ : (_ : PUnit.{1}) × Type _) × (ρ.2 → World → ℝ)) (fun ρ => ρ.1.2 → World → ℝ) (fun ρ => ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ =>
                                        ρ.2 → World → ℝ) (Arr I Read) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) f) (Arr I (fixed Reader)) (fun i => ⟨⟨PUnit.unit, q2
                                        (q10.run i)⟩, q11 i⟩) q16 q15 :); (Transfer.doneBase q10.stage _ q17 :) :); (Transfer.discharge _ _ (Arr I Read) _ _ q9 q18 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q19 :)
                                      exact Transfer.doneClose _ _ q21))) : I ⟶ᵢ fixed Reader)
  refine ⟨s,_,hs,fits_empty,fun _ r i => r.2.2 _ ?_⟩
  (suffices q0 : ∀ (x12 : Finset Reader), ∀ {x13 : Type u_1}, ∀ (x14 : x13 → World → ℝ), (∀ (x : Reader), @Iff (x ∈ x12) (@Exists x13 (fun (x16 : x13) => @Eq Reader (x14 x16) x))) → ∀ (i : x13), x14 i ∈ x12 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q26 := Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → World → ℝ) (Arr I Read) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) f
      let q27 := Arr I (fixed Reader)
      have q48 := fun (q28 : ShelfModel.Stage) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q28) (@Transfer.tr_std q28 Type World) :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q32 (@Transfer.tr_std q28 Type ℝ) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :);
        have q46 := (fun (q29 : ShelfModel.Sample → Type u_1) (q30 : Rep q28 I q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q29 (@Transfer.Prog.models_empty q28) q30 :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i => World → ℝ) q31 q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q45 := (fun
        (q37 : Reidx q28) (q38 : (i : ShelfModel.Sample) → q29 (q37.run i) → World → ℝ) (q39 : Rep q37.stage f q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q29
        (q37.run i)) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx q30 q37) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Reader) _ (fun i => Reader) q40
        (@Transfer.tr_std q37.stage Type Reader) :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → World → ℝ) (Arr I Read) _ f _ q38 q40 q39 :);
        have q44 := (@Transfer.Prog.fits q37.stage ((ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → World → ℝ)) (fun ρ => ρ.1.2 → World → ℝ) (fun ρ => ρ.2) q26 q27 (fun i => ⟨⟨PUnit.unit, q29 (q37.run i)⟩, q38 i⟩) q43 q42 :);
        (Transfer.doneBase q37.stage _ q44 :) :); (Transfer.discharge _ _ (Arr I Read) _ _ q36 q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 (Type (u_1 + 1)) (Type u_1)) q46 :)
      have q49 := Transfer.doneClose _ _ q48
      let q50 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → World → ℝ)) (fun ρ => ρ.1.2 → World → ℝ) (fun ρ => ρ.2) q26 q27 q49
      have q89 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type World) :);
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q7 (@Transfer.tr_std q1 Type ℝ) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :);
        have q87 := (fun (q2 : ShelfModel.Sample → Finset Reader) (q3 : Rep q1 s q2) => have q85 := (fun (q4 : ShelfModel.Sample → Type u_1) (q5 : Rep q1 I q4) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
        (GermKit.U.standard (Type u_1)) _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i => World → ℝ) q6 q9 :);
        have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q84 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → q4 (q12.run i) → World → ℝ) (q14 : Rep q12.stage f q13) => have q60 := (fun
        (q15 : Hy Reader) (q16 : Reidx q12.stage) (q17 : ShelfModel.Sample → Reader) (q18 : Rep q16.stage q15 q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) (fixed (Finset Reader)) _ s _ (fun i => q2 (q12.run
        (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q12) q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Reader) (fixed Reader) _ q15 _ q17 q19 q18 :); have q21 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q20 :); have q58 := (fun (q22 : Obj.El I) (q23 : Reidx q16.stage) (q24 : (i : ShelfModel.Sample) → q4 (q12.run (q16.run (q23.run i)))) (q25 : Rep q23.stage q22 q24) =>
        have q51 := (Transfer.Prog.rep_read _ _ _ _ _ q49 _ (@Transfer.Prog.models_push _ _ _ _ _ f _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ I _ (Rep.reidx
        (Rep.reidx q5 q12) q16) q23)) (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q13 q14 q16) q23)) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q4 (q12.run (q16.run
        (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q12) q16) q23) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Reader) _ (fun i =>
        Reader) q52 (@Transfer.tr_std q23.stage Type Reader) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q27 _ q50 _ (fun i => q13 (q16.run (q23.run i))) q53 q51 :); have q55 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) I _ q22 _ q24 q54 q25 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed Reader) q50 q22) _ q55 :); (Transfer.tr_eq _ _ (ieval q50 q22) _ _ _ q56 (Rep.reidx q18 q23) :) :);
        have q59 := (Transfer.tr_ex _ _ (fun i => ieval q50 i = q15) (fun i i_1 => q13 (q16.run i) i_1 = q17 i) (Rep.reidx (Rep.reidx q5 q12) q16) q58 :); (Transfer.tr_iff _ _ _ _ q21 q59 :) :); have q61 := (Transfer.tr_all _ _ (fun x =>
        Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Finset Reader) × Reader) (fun ρ => ρ.2 ∈ ρ.1.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Finset Reader) (fun ρ => Reader) (fixed Reader) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Finset Reader) (fixed (Finset Reader)) Transfer.Prog.empty s) x) ↔ ∃ i, ieval q50 i = x) (fun i x => x ∈ q2 (q12.run i) ↔ ∃ i_1, q13 i i_1 = x) (@Transfer.tr_std q12.stage Type Reader) q60 :); have q83 := (fun
        (q62 : Reidx q12.stage) (q63 : ∀ (i : ShelfModel.Sample) (x : Reader), x ∈ q2 (q12.run (q62.run i)) ↔ ∃ i_1, q13 (q62.run i) i_1 = x) => have q81 := (fun (q64 : Reidx q62.stage) (q65 : (i : ShelfModel.Sample) → q4 (q12.run (q62.run
        (q64.run i)))) (q66 : Rep q64.stage i q65) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) (fixed (Finset Reader)) _ s _ (fun i => q2 (q12.run (q62.run (q64.run i)))) (@Transfer.Prog.models_empty q64.stage)
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q62) q64) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q4 (q12.run (q62.run (q64.run i))))
        (@Transfer.Prog.models_empty q64.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q12) q62) q64) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World)
        (@Transfer.Prog.models_empty q64.stage) (@Transfer.tr_std q64.stage Type World) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q69
        (@Transfer.tr_std q64.stage Type ℝ) :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i =>
        World → ℝ) q68 q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I Read) _ f _ (fun i => q13 (q62.run (q64.run i))) q72 (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q13 q14 q62) q64) :);
        have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q65 q73 q66 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Read f i) _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ =>
        World → ℝ) Read _ (ieval f i) _ (fun i => q13 (q62.run (q64.run i)) (q65 i)) q67 q75 :); have q77 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q76 :); have q79 := (fun (q78 : ShelfModel.Sample) => q0 _ _ (q63
        (q64.run q78)) (q65 q78) :); (Transfer.doneBase q64.stage _ (Transfer.finish _ _ q77 q79) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q5 q12) q62) q81 :) :); (Transfer.dischargeProof _ _ _ h _ q61 q83 :) :);
        (Transfer.discharge _ _ (Arr I Read) _ _ q11 q84 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q85 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Finset Reader)) q87 :)
      exact Transfer.doneClose _ _ q89); rename_i qc1 _; clear I seeAll qc1 f s hs h r i; intro s I f h i)
  exact (h _).mpr ⟨i,rfl⟩

theorem legal_eval : Legal ω.eval := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → Obj.El Read), Plot x → Plot fun i => ω.eval (x i) from fun I => plot_fun fun J r x a => h J x ‹Plot x›
  refine fun I f hf => (?_ : Plot fun i => ω.eval (f i))
  obtain ⟨f,rfl⟩ := hf.internal
  obtain ⟨σ,hσ⟩ := (ω.seeAll f).exists
  rw [funext hσ]
  exact Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × Form) × (World → ℝ)) (fun ρ => ℝ)
          (fun ρ => ρ.1.2 ρ.2)
          (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Form) (fun ρ => World → ℝ)
            (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Form) (fixed Form) Transfer.Prog.empty σ) I)
            hf)

end Observer
end Oracle
end OAI.NumberTheory.RankCircuits.NSA
